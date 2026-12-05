module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2509_14451.QuasiMonteCarlo

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LCU-CPP Gaussian-Filter Applications and 1D Heisenberg Model

This module formalizes the spectral matrix-exponential foundations and the first two LCU-CPP
applications from Section II.A (`main.tex:141-162`) and Section IV.A (`main.tex:440-463`) of
Kawamata, Mitarai, and Fujii (`arXiv:2509.14451`): the microcanonical ensemble ($d = 1$),
ground-state property estimation via Gaussian filtering ($d = 2$), asymptotic ground-state
projection as $\tau \to \infty$, and the 1D periodic Heisenberg Hamiltonian and two-site
correlator $Z_0 Z_1$ built on `Cslib.Quantum.{pauliX, pauliY, pauliZ}`.

## Main definitions

* `Papers.arxiv_2509_14451.maximallyMixedState`: the maximally mixed state
  $\rho = (1/|\iota|) I$ (`main.tex:142, 458`).
* `Papers.arxiv_2509_14451.microcanonicalPdf`, `Papers.arxiv_2509_14451.groundStatePdf`:
  the 1D and 2D normalized Gaussian LCU-CPP probability densities (`main.tex:146, 158, 451`).
* `Papers.arxiv_2509_14451.singleSiteOp`, `Papers.arxiv_2509_14451.heisenbergHamiltonian`,
  `Papers.arxiv_2509_14451.twoSiteZCorrelator`: the 1D periodic Heisenberg spin-chain model
  and observable $O = Z_0 Z_1$ (`main.tex:457-460`).

## Main results

* `Papers.arxiv_2509_14451.exp_smul_hermitian_eq_conj_diagonal`,
  `Papers.arxiv_2509_14451.exp_smul_sq_hermitian_eq_conj_diagonal`,
  `Papers.arxiv_2509_14451.inv_hermitian_eq_conj_diagonal`: spectral functional calculus for
  Hermitian matrices.
* `Papers.arxiv_2509_14451.exp_neg_I_smul_hermitian_mem_unitaryGroup`: $e^{-itA}$ is unitary
  for Hermitian $A$ and real $t$.
* `Papers.arxiv_2509_14451.gaussian_filter_fourier_rep`,
  `Papers.arxiv_2509_14451.microcanonical_lcu_representation`: exact 1D Gaussian-filter and
  microcanonical LCU representations (Example 1, `main.tex:145-147, 447`).
* `Papers.arxiv_2509_14451.groundState_lcu_representation` and
  `Papers.arxiv_2509_14451.groundStateFilter_ratio_tendsto`: exact 2D LCU representation and
  $\tau \to \infty$ convergence of the Gaussian-filtered expectation ratio to the ground state
  (Example 2 & Sec. IV.A, `main.tex:157-159, 446`).
* `Papers.arxiv_2509_14451.heisenbergHamiltonian_isHermitian`,
  `Papers.arxiv_2509_14451.twoSiteZCorrelator_isHermitian`,
  `Papers.arxiv_2509_14451.twoSiteZCorrelator_mem_unitaryGroup`.
-/

public section

namespace Papers.arxiv_2509_14451

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Spectral matrix exponential and Bochner integral helpers -/

private lemma exp_pi_complex {ι : Type*} (v : ι → ℂ) :
    NormedSpace.exp v = fun i ↦ Complex.exp (v i) := by
  rw [congrFun (NormedSpace.exp_eq_tsum_rat (𝔸 := ι → ℂ)) v]
  refine HasSum.tsum_eq ?_
  rw [Pi.hasSum]
  intro i
  rw [Complex.exp_eq_exp_ℂ]
  have hs := NormedSpace.expSeries_div_hasSum_exp (v i)
  refine hs.congr_fun fun n ↦ ?_
  simp only [Pi.smul_apply, Pi.pow_apply, Rat.smul_def, div_eq_inv_mul, Rat.cast_inv,
    Rat.cast_natCast]

private lemma smul_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    c • (U * Matrix.diagonal v * star U) =
      U * Matrix.diagonal (fun i ↦ c * v i) * star U := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  rfl

private lemma eigenvectorUnitary_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsUnit (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  refine ⟨⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ), star (hA.eigenvectorUnitary : Matrix ι ι ℂ),
    ?_, ?_⟩, rfl⟩
  · exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · exact Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigenvectorUnitary_inv_eq_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ = star (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
  Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hA.eigenvectorUnitary)

/-- Spectral diagonalization of `NormedSpace.exp (c • A)` for Hermitian `A`. -/
theorem exp_smul_hermitian_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • A) =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ Complex.exp (c * (hA.eigenvalues i : ℂ))) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_inv : U⁻¹ = star U := eigenvectorUnitary_inv_eq_star hA
  have hspec : A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hcA : c • A = U * Matrix.diagonal (fun i ↦ c * (hA.eigenvalues i : ℂ)) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hspec]
    exact smul_conj_diagonal c U _
  rw [hcA, Matrix.exp_conj U _ (eigenvectorUnitary_isUnit hA), Matrix.exp_diagonal, hU_inv,
    exp_pi_complex]

/-- Spectral diagonalization of `NormedSpace.exp (c • (A * A))` for Hermitian `A`. -/
theorem exp_smul_sq_hermitian_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℂ) :
    NormedSpace.exp (c • (A * A)) =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ Complex.exp (c * (hA.eigenvalues i : ℂ) ^ 2)) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_inv : U⁻¹ = star U := eigenvectorUnitary_inv_eq_star hA
  have hspec : A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hsq : A * A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ 2) * star U := by
    conv_lhs => rw [hspec]
    calc
      U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U *
          (U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * star U)
          = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
              ((star U * U) * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ))) * star U := by
            rw [Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ 2) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [sq]
  have hcA : c • (A * A) =
      U * Matrix.diagonal (fun i ↦ c * (hA.eigenvalues i : ℂ) ^ 2) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hsq]
    exact smul_conj_diagonal c U _
  rw [hcA, Matrix.exp_conj U _ (eigenvectorUnitary_isUnit hA), Matrix.exp_diagonal, hU_inv,
    exp_pi_complex]

/-- For any Hermitian matrix $A$ and real $t$, the time-evolution operator $e^{-itA}$ is
unitary. -/
theorem exp_neg_I_smul_hermitian_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp (-(Complex.I * (t : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [exp_smul_hermitian_eq_conj_diagonal hA, Matrix.mem_unitaryGroup_iff]
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ :=
    Matrix.diagonal (fun i ↦ Complex.exp (-(Complex.I * (t : ℂ)) * (hA.eigenvalues i : ℂ)))
  have hDstar : star D =
      Matrix.diagonal (fun i ↦ Complex.exp ((Complex.I * (t : ℂ)) * (hA.eigenvalues i : ℂ))) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [D, Matrix.star_apply, Matrix.diagonal_apply_eq, Complex.star_def,
        ← Complex.exp_conj]
      congr 1; simp
    · simp [D, Matrix.star_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hDD : D * star D = 1 := by
    rw [hDstar, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    rw [← Complex.exp_add]
    simp
  have hstar_prod : star (U * D * star U) = U * star D * star U := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  rw [hstar_prod]
  calc
    U * D * star U * (U * star D * star U)
        = U * D * ((star U * U) * star D) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D * star D) * star U := by
        rw [Unitary.coe_star_mul_self hA.eigenvectorUnitary, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [hDD, Matrix.mul_one]
        exact Unitary.coe_mul_star_self hA.eigenvectorUnitary

/-- Spectral diagonalization of the matrix inverse $H^{-1}$ for a Hermitian matrix with all
nonzero eigenvalues. -/
theorem inv_hermitian_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hne : ∀ i, hH.eigenvalues i ≠ 0) :
    H⁻¹ =
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hspec : H = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
  refine Matrix.inv_eq_right_inv ?_
  conv_lhs => arg 1; rw [hspec]
  calc
    U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star U *
        (U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹) * star U)
        = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            ((star U * U) * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹)) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℂ))⁻¹)) * star U := by
          rw [Unitary.coe_star_mul_self hH.eigenvectorUnitary, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = U * 1 * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1; ext i
          exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hne i))
    _ = 1 := by
          rw [Matrix.mul_one]
          exact Unitary.coe_mul_star_self hH.eigenvectorUnitary

/-- The $L^2$ operator norm of a unitary matrix is at most $1$. -/
theorem l2_opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have hmul : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U‖ * ‖U‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul]
  have hone : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg U]

/-- Unitary conjugation does not increase the $L^2$ operator norm. -/
theorem l2_opNorm_conj_unitary_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ‖U * M * star U‖ ≤ ‖M‖ := by
  have h1 : ‖U‖ ≤ 1 := l2_opNorm_unitary_le_one hU
  have h2 : ‖star U‖ ≤ 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose] using h1
  calc
    ‖U * M * star U‖ ≤ ‖U * M‖ * ‖star U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖M‖) * ‖star U‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖M‖) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
          (norm_nonneg _) (by positivity)
    _ = ‖M‖ := by ring

private lemma conj_diagonal_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (v : ι → ℂ) :
    U * Matrix.diagonal v * star U =
      ∑ i : ι, v i • (U * Matrix.single i i (1 : ℂ) * star U) := by
  have hdiag : Matrix.diagonal v = ∑ i : ι, v i • Matrix.single i i (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single a]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      by_cases hi : i = a
      · subst hi; simp [hab]
      · simp [hi]
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma integrable_sum_aux {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset β) {f : β → α → E}
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun t ↦ ∑ b ∈ s, f b t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_aux {α β E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset β) {f : β → α → E}
    (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ t, ∑ b ∈ s, f b t ∂μ = ∑ b ∈ s, ∫ t, f b t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private noncomputable def smulMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c : ℂ ↦ c • M
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ M
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply, Complex.real_smul]
        ext i j; simp [Complex.real_smul, mul_assoc] }
    ‖M‖ (fun c ↦ by change ‖c • M‖ ≤ ‖M‖ * ‖c‖; rw [norm_smul, mul_comm])

/-- Integrability of a conjugated diagonal matrix family. -/
theorem integrable_conj_diagonal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) {d : α → ι → ℂ}
    (hd : ∀ i, Integrable (fun t ↦ d t i) μ) :
    Integrable (fun t ↦ U * Matrix.diagonal (d t) * star U) μ := by
  have hrew : (fun t ↦ U * Matrix.diagonal (d t) * star U) =
      fun t ↦ ∑ i : ι, d t i • (U * Matrix.single i i (1 : ℂ) * star U) :=
    funext fun t ↦ conj_diagonal_eq_sum U (d t)
  rw [hrew]
  exact integrable_sum_aux Finset.univ fun i _ ↦ (hd i).smul_const _

/-- Bochner integration commutes with unitary conjugation of diagonal matrices. -/
theorem integral_conj_diagonal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) {d : α → ι → ℂ}
    (hd : ∀ i, Integrable (fun t ↦ d t i) μ) :
    ∫ t, U * Matrix.diagonal (d t) * star U ∂μ =
      U * Matrix.diagonal (fun i ↦ ∫ t, d t i ∂μ) * star U := by
  simp_rw [conj_diagonal_eq_sum]
  rw [integral_sum_aux Finset.univ fun i _ ↦ (hd i).smul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (smulMatrixCLM (U * Matrix.single i i (1 : ℂ) * star U)).integral_comp_comm (hd i)

/-- Continuous $\mathbb{R}$-linear left multiplication by a fixed matrix. -/
noncomputable def mulLeftCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ A * M
      map_add' := fun M N ↦ Matrix.mul_add A M N
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
    ‖A‖ (fun M ↦ Matrix.l2_opNorm_mul A M)

/-- Continuous $\mathbb{R}$-linear right multiplication by a fixed matrix. -/
noncomputable def mulRightCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M * B
      map_add' := fun M N ↦ Matrix.add_mul M N B
      map_smul' := fun c M ↦ by
        simp only [RingHom.id_apply]
        ext i j; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }
    ‖B‖ (fun M ↦ (Matrix.l2_opNorm_mul M B).trans_eq (mul_comm _ _))

/-- The maximally mixed quantum state $\rho = \frac{1}{|\iota|} I$ (`main.tex:142, 458`). -/
noncomputable def maximallyMixedState (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ))⁻¹ • (1 : Matrix ι ι ℂ)

/-- On any nonempty finite Hilbert space, the maximally mixed state is a valid density matrix. -/
theorem isDensityMatrix_maximallyMixedState (ι : Type*) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    Cslib.Quantum.IsDensityMatrix (maximallyMixedState ι) := by
  refine ⟨?_, ?_⟩
  · unfold maximallyMixedState
    have hpos : (0 : ℂ) ≤ ((Fintype.card ι : ℂ))⁻¹ := by
      have hc : (0 : ℝ) ≤ ((Fintype.card ι : ℝ))⁻¹ := by positivity
      have := Complex.zero_le_real.mpr hc
      rw [Complex.ofReal_inv, Complex.ofReal_natCast] at this
      exact this
    exact Matrix.PosSemidef.one.smul hpos
  · unfold maximallyMixedState
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact inv_mul_cancel₀ hne

/-! ### Application 1: Microcanonical ensemble ($d = 1$, Section II.A `main.tex:141-150`) -/

/-- The 1D Gaussian probability density $f(t) = \frac{1}{2\tau\sqrt{\pi}} e^{-t^2 / (4\tau^2)}$
for the microcanonical ensemble and Gaussian filter (`main.tex:146, 447`). -/
noncomputable def microcanonicalPdf (τ t : ℝ) : ℝ :=
  (1 / (2 * τ * Real.sqrt Real.pi)) * Real.exp (-(t ^ 2 / (4 * τ ^ 2)))

/-- `microcanonicalPdf τ t` is nonnegative for `τ > 0`. -/
theorem microcanonicalPdf_nonneg {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    0 ≤ microcanonicalPdf τ t := by
  unfold microcanonicalPdf
  positivity

/-- The microcanonical Gaussian density integrates to $1$ on $\mathbb{R}$ (`main.tex:146`). -/
theorem microcanonicalPdf_integral_eq_one {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : ℝ, microcanonicalPdf τ t = 1 := by
  unfold microcanonicalPdf
  rw [MeasureTheory.integral_const_mul]
  have hrew : (fun t : ℝ ↦ Real.exp (-(t ^ 2 / (4 * τ ^ 2)))) =
      fun t : ℝ ↦ Real.exp (-(1 / (4 * τ ^ 2)) * t ^ 2) := by
    ext t; congr 1; ring
  rw [hrew, integral_gaussian]
  have hdiv : Real.pi / (1 / (4 * τ ^ 2)) = Real.pi * (4 * τ ^ 2) := by field_simp
  have hsqrt : Real.sqrt (Real.pi / (1 / (4 * τ ^ 2))) = 2 * τ * Real.sqrt Real.pi := by
    rw [hdiv, Real.sqrt_mul Real.pi_pos.le,
      show (4 : ℝ) * τ ^ 2 = (2 * τ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  rw [hsqrt]
  have hne : 2 * τ * Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hne]

/-- Exact 1D scalar Fourier identity for the Gaussian filter (`main.tex:447`):
$$\int_{-\infty}^\infty \frac{1}{2\tau\sqrt{\pi}} e^{-t^2/(4\tau^2)} e^{-i\lambda t}\, dt
  = e^{-\tau^2 \lambda^2}.$$ -/
theorem scalar_gaussian_filter_fourier {τ : ℝ} (hτ : 0 < τ) (lam : ℝ) :
    ∫ t : ℝ, (microcanonicalPdf τ t : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ))) =
      Complex.exp (-((τ : ℂ) ^ 2 * (lam : ℂ) ^ 2)) := by
  unfold microcanonicalPdf
  have hpull : (fun t : ℝ ↦
      (((1 / (2 * τ * Real.sqrt Real.pi)) * Real.exp (-(t ^ 2 / (4 * τ ^ 2))) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))) =
      fun t : ℝ ↦ ((1 / (2 * τ * Real.sqrt Real.pi) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (-(lam : ℂ)) * (t : ℂ)) *
          Complex.exp (-((1 / (4 * τ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
    ext t
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have h1 : Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ))) =
        Complex.exp (Complex.I * (-(lam : ℂ)) * (t : ℂ)) := by congr 1; ring
    have h2 : Complex.exp (((-(t ^ 2 / (4 * τ ^ 2)) : ℝ) : ℂ)) =
        Complex.exp (-((1 / (4 * τ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    rw [h1, h2]; ring
  rw [hpull, MeasureTheory.integral_const_mul]
  have hb : 0 < (((1 / (4 * τ ^ 2) : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]; positivity
  rw [fourierIntegral_gaussian hb (-(lam : ℂ))]
  have hcpow : ((Real.pi : ℂ) / ((1 / (4 * τ ^ 2) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((2 * τ * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hnonneg : 0 ≤ Real.pi / (1 / (4 * τ ^ 2)) := by positivity
    rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hnonneg, ← Real.sqrt_eq_rpow]
    congr 1
    have hdiv : Real.pi / (1 / (4 * τ ^ 2)) = Real.pi * (4 * τ ^ 2) := by field_simp
    rw [hdiv, Real.sqrt_mul Real.pi_pos.le,
      show (4 : ℝ) * τ ^ 2 = (2 * τ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    ring
  rw [hcpow]
  have hfac : ((1 / (2 * τ * Real.sqrt Real.pi) : ℝ) : ℂ) *
      ((2 * τ * Real.sqrt Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    have hne : 2 * τ * Real.sqrt Real.pi ≠ 0 := by positivity
    norm_cast
    field_simp [hne]
  rw [← mul_assoc, hfac, one_mul]
  congr 1
  have hτne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  push_cast
  field_simp [hτne]

private lemma integrable_scalar_gaussian_filter {τ : ℝ} (hτ : 0 < τ) (lam : ℝ) :
    Integrable fun t : ℝ ↦
      (microcanonicalPdf τ t : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ))) := by
  unfold microcanonicalPdf
  have hrew : (fun t : ℝ ↦
      (((1 / (2 * τ * Real.sqrt Real.pi)) * Real.exp (-(t ^ 2 / (4 * τ ^ 2))) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))) =
      fun t : ℝ ↦ ((1 / (2 * τ * Real.sqrt Real.pi) : ℝ) : ℂ) *
        Complex.exp (-((1 / (4 * τ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2 +
          (-(Complex.I * (lam : ℂ))) * (t : ℂ) + 0) := by
    ext t
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew]
  refine (integrable_cexp_quadratic (b := ((1 / (4 * τ ^ 2) : ℝ) : ℂ)) ?_ _ _).const_mul _
  rw [Complex.ofReal_re]; positivity

/-- **Fourier LCU representation of the Gaussian filter** (Sec. IV.A `main.tex:447`):
for any Hermitian matrix $A$ and $\tau > 0$,
$$e^{-\tau^2 A^2} = \int_{-\infty}^\infty \frac{1}{2\tau\sqrt{\pi}} e^{-t^2/(4\tau^2)}\,
  e^{-iAt}\, dt.$$ -/
theorem gaussian_filter_fourier_rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {τ : ℝ} (hτ : 0 < τ) :
    NormedSpace.exp (-((τ : ℂ) ^ 2) • (A * A)) =
      ∫ t : ℝ, (microcanonicalPdf τ t : ℂ) • NormedSpace.exp (-(Complex.I * (t : ℂ)) • A) := by
  have hstep : ∀ t : ℝ,
      (microcanonicalPdf τ t : ℂ) • NormedSpace.exp (-(Complex.I * (t : ℂ)) • A) =
        (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
          Matrix.diagonal (fun i ↦
            (microcanonicalPdf τ t : ℂ) *
              Complex.exp (-(Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ)))) *
          star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := fun t ↦ by
    rw [exp_smul_hermitian_eq_conj_diagonal hA, smul_conj_diagonal]
    congr 2; ext i; simp [mul_assoc]
  simp_rw [hstep]
  rw [integral_conj_diagonal (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    (fun i ↦ integrable_scalar_gaussian_filter hτ (hA.eigenvalues i))]
  rw [exp_smul_sq_hermitian_eq_conj_diagonal hA]
  have hdiag : (fun i ↦ Complex.exp (-((τ : ℂ) ^ 2) * (hA.eigenvalues i : ℂ) ^ 2)) =
      (fun i ↦ ∫ t : ℝ, (microcanonicalPdf τ t : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ)))) := by
    ext i
    rw [scalar_gaussian_filter_fourier hτ (hA.eigenvalues i)]
    congr 1; ring
  rw [hdiag]

private lemma integrable_gaussian_filter_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {τ : ℝ} (hτ : 0 < τ) :
    Integrable fun t : ℝ ↦
      (microcanonicalPdf τ t : ℂ) • NormedSpace.exp (-(Complex.I * (t : ℂ)) • A) := by
  have hstep : (fun t : ℝ ↦
      (microcanonicalPdf τ t : ℂ) • NormedSpace.exp (-(Complex.I * (t : ℂ)) • A)) =
      fun t : ℝ ↦ (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦
          (microcanonicalPdf τ t : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ)))) *
        star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    funext t
    rw [exp_smul_hermitian_eq_conj_diagonal hA, smul_conj_diagonal]
    congr 2; ext i; simp [mul_assoc]
  rw [hstep]
  exact integrable_conj_diagonal _ fun i ↦ integrable_scalar_gaussian_filter hτ (hA.eigenvalues i)

/-- **Application 1 — Microcanonical ensemble ($d = 1$)** (Sec. II.A Eqs. (145)–(147),
`main.tex:141-150`): for Hermitian $A$, energy $E \in \mathbb{R}$, $\tau > 0$, and unitary $O$,
$$O e^{-\tau^2 (A - E I)^2} = \int_{-\infty}^\infty f(t)\, \bigl(O e^{-i(A - E I)t}\bigr)\, dt$$
and every $O e^{-i(A - E I)t}$ is unitary. -/
theorem microcanonical_lcu_representation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A O : Matrix ι ι ℂ} (hA : A.IsHermitian) (hO : O ∈ Matrix.unitaryGroup ι ℂ)
    (E : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let B : Matrix ι ι ℂ := A - (E : ℂ) • 1
    O * NormedSpace.exp (-((τ : ℂ) ^ 2) • (B * B)) =
      ∫ t : ℝ, (microcanonicalPdf τ t : ℂ) •
        (O * NormedSpace.exp (-(Complex.I * (t : ℂ)) • B)) ∧
    (∀ t : ℝ, O * NormedSpace.exp (-(Complex.I * (t : ℂ)) • B) ∈ Matrix.unitaryGroup ι ℂ) := by
  intro B
  have hB : B.IsHermitian := by
    have hE : ((E : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    exact hA.sub hE
  constructor
  · rw [gaussian_filter_fourier_rep hB hτ]
    have hcomm := (mulLeftCLM O).integral_comp_comm (integrable_gaussian_filter_fourier hB hτ)
    have hcomm' : O * (∫ t : ℝ, (microcanonicalPdf τ t : ℂ) •
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • B)) =
        ∫ t : ℝ, O * ((microcanonicalPdf τ t : ℂ) •
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • B)) := hcomm.symm
    rw [hcomm']
    congr 1; funext t
    rw [Matrix.mul_smul]
  · intro t
    exact Submonoid.mul_mem _ hO (exp_neg_I_smul_hermitian_mem_unitaryGroup hB t)

/-! ### Application 2: Ground state property estimation and 1D Heisenberg model
(Section II.A `main.tex:152-162`, Section IV.A `main.tex:440-463`) -/

/-- The 2D isotropic Gaussian density
$f(t_1, t_2) = \frac{1}{4\pi\tau^2} e^{-(t_1^2 + t_2^2)/(4\tau^2)}$
for ground-state property estimation (`main.tex:158, 451`). -/
noncomputable def groundStatePdf (τ : ℝ) (t : Fin 2 → ℝ) : ℝ :=
  (1 / (4 * Real.pi * τ ^ 2)) * Real.exp (-((t 0 ^ 2 + t 1 ^ 2) / (4 * τ ^ 2)))

/-- `groundStatePdf τ` factors as the product of two 1D `microcanonicalPdf τ` densities. -/
theorem groundStatePdf_eq_prod {τ : ℝ} (t : Fin 2 → ℝ) :
    groundStatePdf τ t = microcanonicalPdf τ (t 0) * microcanonicalPdf τ (t 1) := by
  unfold groundStatePdf microcanonicalPdf
  rw [show (1 / (2 * τ * Real.sqrt Real.pi)) * Real.exp (-(t 0 ^ 2 / (4 * τ ^ 2))) *
        ((1 / (2 * τ * Real.sqrt Real.pi)) * Real.exp (-(t 1 ^ 2 / (4 * τ ^ 2)))) =
      ((1 / (2 * τ * Real.sqrt Real.pi)) * (1 / (2 * τ * Real.sqrt Real.pi))) *
        (Real.exp (-(t 0 ^ 2 / (4 * τ ^ 2))) * Real.exp (-(t 1 ^ 2 / (4 * τ ^ 2)))) by ring,
    ← Real.exp_add]
  congr 1
  · have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have h1 : (2 * τ * Real.sqrt Real.pi) * (2 * τ * Real.sqrt Real.pi) = 4 * Real.pi * τ ^ 2 := by
      calc
        (2 * τ * Real.sqrt Real.pi) * (2 * τ * Real.sqrt Real.pi)
            = 4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * τ ^ 2 := by ring
        _ = 4 * Real.pi * τ ^ 2 := by rw [hpi]
    rw [one_div_mul_one_div, h1]
  · congr 1; ring

/-- The 2D ground-state Gaussian density integrates to $1$ on $\mathbb{R}^2$ (`main.tex:158`). -/
theorem groundStatePdf_integral_eq_one {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : Fin 2 → ℝ, groundStatePdf τ t = 1 := by
  have hmeas := (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmeas.integral_comp' (g := groundStatePdf τ)]
  have hrew : (fun p : ℝ × ℝ ↦ groundStatePdf τ (MeasurableEquiv.finTwoArrow.symm p)) =
      fun p : ℝ × ℝ ↦ microcanonicalPdf τ p.1 * microcanonicalPdf τ p.2 := by
    funext ⟨x, y⟩
    rw [groundStatePdf_eq_prod]
    rfl
  rw [hrew, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul,
    microcanonicalPdf_integral_eq_one hτ, mul_one]

/-- **Application 2 — Ground state property estimation ($d = 2$)** (Sec. II.A Eqs. (157)–(159),
Sec. IV.A Eqs. (450)–(452)): for Hermitian $A$, $\tau > 0$, and unitary $O$,
$$e^{-\tau^2 A^2} O e^{-\tau^2 A^2} =
  \int_{\mathbb{R}^2} f(t_1, t_2)\, \bigl(e^{-iAt_1} O e^{-iAt_2}\bigr)\, dt_1 dt_2$$
and every $e^{-iAt_1} O e^{-iAt_2}$ is unitary. -/
theorem groundState_lcu_representation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A O : Matrix ι ι ℂ} (hA : A.IsHermitian) (hO : O ∈ Matrix.unitaryGroup ι ℂ)
    {τ : ℝ} (hτ : 0 < τ) :
    NormedSpace.exp (-((τ : ℂ) ^ 2) • (A * A)) * O *
        NormedSpace.exp (-((τ : ℂ) ^ 2) • (A * A)) =
      ∫ t : Fin 2 → ℝ, (groundStatePdf τ t : ℂ) •
        (NormedSpace.exp (-(Complex.I * (t 0 : ℂ)) • A) * O *
          NormedSpace.exp (-(Complex.I * (t 1 : ℂ)) • A)) ∧
    (∀ t : Fin 2 → ℝ,
      NormedSpace.exp (-(Complex.I * (t 0 : ℂ)) • A) * O *
        NormedSpace.exp (-(Complex.I * (t 1 : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ) := by
  constructor
  · have hmeas := (volume_preserving_finTwoArrow ℝ).symm
    rw [← hmeas.integral_comp'
      (g := fun t : Fin 2 → ℝ ↦ (groundStatePdf τ t : ℂ) •
        (NormedSpace.exp (-(Complex.I * (t 0 : ℂ)) • A) * O *
          NormedSpace.exp (-(Complex.I * (t 1 : ℂ)) • A)))]
    let φ : ℝ → Matrix ι ι ℂ := fun s ↦
      (microcanonicalPdf τ s : ℂ) • NormedSpace.exp (-(Complex.I * (s : ℂ)) • A)
    have hφ_int : Integrable φ := integrable_gaussian_filter_fourier hA hτ
    have hrew : (fun p : ℝ × ℝ ↦
        (groundStatePdf τ (MeasurableEquiv.finTwoArrow.symm p) : ℂ) •
          (NormedSpace.exp (-(Complex.I * ((MeasurableEquiv.finTwoArrow.symm p 0 : ℝ) : ℂ)) • A) *
            O * NormedSpace.exp
              (-(Complex.I * ((MeasurableEquiv.finTwoArrow.symm p 1 : ℝ) : ℂ)) • A))) =
        fun p : ℝ × ℝ ↦ φ p.1 * O * φ p.2 := by
      funext ⟨x, y⟩
      rw [groundStatePdf_eq_prod]
      change (((microcanonicalPdf τ x * microcanonicalPdf τ y : ℝ) : ℂ) •
        (NormedSpace.exp (-(Complex.I * (x : ℂ)) • A) * O *
          NormedSpace.exp (-(Complex.I * (y : ℂ)) • A))) =
        φ x * O * φ y
      simp only [φ, Matrix.smul_mul, Matrix.mul_smul, Complex.ofReal_mul, smul_smul]
      rw [mul_comm (microcanonicalPdf τ x : ℂ)]
    rw [hrew, Measure.volume_eq_prod]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * O * φ p.2) (volume.prod volume) := by
      have hφ_cont : Continuous φ := by
        have hstep : φ = fun s : ℝ ↦
            ∑ i : ι, ((microcanonicalPdf τ s : ℂ) *
              Complex.exp (-(Complex.I * (s : ℂ) * (hA.eigenvalues i : ℂ)))) •
              ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single i i (1 : ℂ) *
                star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) := by
          funext s
          dsimp only [φ]
          rw [exp_smul_hermitian_eq_conj_diagonal hA, smul_conj_diagonal, conj_diagonal_eq_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2; simp [mul_assoc]
        rw [hstep]
        have hsum_cont : ∀ (s : Finset ι), Continuous (fun t : ℝ ↦
            ∑ i ∈ s, ((microcanonicalPdf τ t : ℂ) *
              Complex.exp (-(Complex.I * (t : ℂ) * (hA.eigenvalues i : ℂ)))) •
              ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single i i (1 : ℂ) *
                star (hA.eigenvectorUnitary : Matrix ι ι ℂ))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert i s hi ih =>
            simp_rw [Finset.sum_insert hi]
            refine Continuous.add
              ((smulMatrixCLM ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.single i i (1 : ℂ) *
                star (hA.eigenvectorUnitary : Matrix ι ι ℂ))).continuous.comp ?_) ih
            unfold microcanonicalPdf; fun_prop
        exact hsum_cont Finset.univ
      have hprod_cont : Continuous (fun p : ℝ × ℝ ↦ φ p.1 * O * φ p.2) :=
        ((hφ_cont.comp continuous_fst).mul continuous_const).mul (hφ_cont.comp continuous_snd)
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (‖O‖ * ‖φ p.1‖) * ‖φ p.2‖) (volume.prod volume) :=
        (hφ_int.norm.const_mul ‖O‖).mul_prod hφ_int.norm
      refine hdom.mono' hprod_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      calc
        ‖φ p.1 * O * φ p.2‖ ≤ ‖φ p.1 * O‖ * ‖φ p.2‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖φ p.1‖ * ‖O‖) * ‖φ p.2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = (‖O‖ * ‖φ p.1‖) * ‖φ p.2‖ := by ring
    rw [MeasureTheory.integral_prod _ hprod_int]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, φ x * O * φ y = φ x * O * (∫ y : ℝ, φ y) := fun x ↦
      (mulLeftCLM (φ x * O)).integral_comp_comm hφ_int
    simp_rw [hinner]
    have houter := (mulRightCLM (O * ∫ y : ℝ, φ y)).integral_comp_comm hφ_int
    have houter' : ∫ x : ℝ, φ x * O * (∫ y : ℝ, φ y) = (∫ x : ℝ, φ x) * O * (∫ y : ℝ, φ y) := by
      simpa only [mulRightCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_assoc] using houter
    rw [houter', ← gaussian_filter_fourier_rep hA hτ]
  · intro t
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (exp_neg_I_smul_hermitian_mem_unitaryGroup hA (t 0)) hO)
      (exp_neg_I_smul_hermitian_mem_unitaryGroup hA (t 1))

private lemma tendsto_sum_complex {α : Type*} (s : Finset α) {f : α → ℝ → ℂ} {l : α → ℂ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun x : ℝ ↦ ∑ a ∈ s, f a x) atTop (𝓝 (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Asymptotic convergence of the Gaussian-filtered ground-state expectation ratio**
(Sec. IV.A `main.tex:446`): for a positive semidefinite Hermitian Hamiltonian $H$ with unique
ground-state eigenvalue $\lambda_{i_0} < \lambda_j$ ($\forall j \ne i_0$) and an initial state
$\rho_0$ having nonzero overlap with the ground state $|v_{i_0}\rangle$,
$$\lim_{\tau \to \infty}
  \frac{\mathrm{Tr}\bigl(e^{-\tau^2 H^2} O e^{-\tau^2 H^2} \rho_0\bigr)}
       {\mathrm{Tr}\bigl(e^{-2\tau^2 H^2} \rho_0\bigr)}
  = \mathrm{Tr}\bigl(O\, |v_{i_0}\rangle\langle v_{i_0}|\bigr).$$ -/
theorem groundStateFilter_ratio_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H O ρ₀ : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hnn : ∀ j, 0 ≤ hH.eigenvalues j)
    (i₀ : ι) (hgap : ∀ j, j ≠ i₀ → hH.eigenvalues i₀ < hH.eigenvalues j)
    (hov : (star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * ρ₀ *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ)) i₀ i₀ ≠ 0) :
    Tendsto
      (fun τ : ℝ ↦
        (NormedSpace.exp (-((τ : ℂ) ^ 2) • (H * H)) * O *
          NormedSpace.exp (-((τ : ℂ) ^ 2) • (H * H)) * ρ₀).trace /
        (NormedSpace.exp (-((2 * τ ^ 2 : ℝ) : ℂ) • (H * H)) * ρ₀).trace)
      atTop
      (𝓝 ((O * Cslib.Quantum.pureState (hH.eigenvectorBasis i₀)).trace)) := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set O' : Matrix ι ι ℂ := star U * O * U
  set ρ' : Matrix ι ι ℂ := star U * ρ₀ * U
  have htarget : (O * Cslib.Quantum.pureState (hH.eigenvectorBasis i₀)).trace = O' i₀ i₀ := by
    have hv : ∀ a, U a i₀ = (hH.eigenvectorBasis i₀).ofLp a := fun a ↦
      hH.eigenvectorUnitary_apply a i₀
    simp only [O', Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Cslib.Quantum.pureState_apply, Matrix.star_apply, hv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [htarget]
  have hnum_eq : ∀ τ : ℝ,
      (NormedSpace.exp (-((τ : ℂ) ^ 2) • (H * H)) * O *
        NormedSpace.exp (-((τ : ℂ) ^ 2) • (H * H)) * ρ₀).trace =
      ∑ j : ι, ∑ k : ι,
        Complex.exp (-((τ : ℂ) ^ 2) * ((hH.eigenvalues j : ℂ) ^ 2 + (hH.eigenvalues k : ℂ) ^ 2)) *
          O' j k * ρ' k j := fun τ ↦ by
    set D : Matrix ι ι ℂ :=
      Matrix.diagonal (fun i ↦ Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues i : ℂ) ^ 2))
    rw [exp_smul_sq_hermitian_eq_conj_diagonal hH]
    have hcyc : (U * D * star U * O * (U * D * star U) * ρ₀).trace =
        (D * O' * D * ρ').trace := by
      have hrw : U * D * star U * O * (U * D * star U) * ρ₀ =
          U * (D * O' * D * (star U * ρ₀)) := by
        simp only [O', Matrix.mul_assoc]
      rw [hrw, Matrix.trace_mul_comm, show (D * O' * D * (star U * ρ₀)) * U =
          D * O' * D * ρ' by simp only [ρ', Matrix.mul_assoc]]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues j : ℂ) ^ 2) *
        Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues k : ℂ) ^ 2) =
        Complex.exp (-((τ : ℂ) ^ 2) *
          ((hH.eigenvalues j : ℂ) ^ 2 + (hH.eigenvalues k : ℂ) ^ 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc
      Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues j : ℂ) ^ 2) * O' j k *
          Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues k : ℂ) ^ 2) * ρ' k j
          = (Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues j : ℂ) ^ 2) *
              Complex.exp (-((τ : ℂ) ^ 2) * (hH.eigenvalues k : ℂ) ^ 2)) * O' j k * ρ' k j := by
            ring
      _ = _ := by rw [hexp]
  have hden_eq : ∀ τ : ℝ,
      (NormedSpace.exp (-((2 * τ ^ 2 : ℝ) : ℂ) • (H * H)) * ρ₀).trace =
      ∑ j : ι,
        Complex.exp (-((2 * τ ^ 2 : ℝ) : ℂ) * (hH.eigenvalues j : ℂ) ^ 2) * ρ' j j := fun τ ↦ by
    set D2 : Matrix ι ι ℂ :=
      Matrix.diagonal (fun i ↦ Complex.exp (-((2 * τ ^ 2 : ℝ) : ℂ) * (hH.eigenvalues i : ℂ) ^ 2))
    rw [exp_smul_sq_hermitian_eq_conj_diagonal hH]
    have hcyc : (U * D2 * star U * ρ₀).trace = (D2 * ρ').trace := by
      rw [show U * D2 * star U * ρ₀ = U * (D2 * (star U * ρ₀)) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show D2 * (star U * ρ₀) * U = D2 * ρ' by simp only [ρ', Matrix.mul_assoc]]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D2, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let c0 : ℝ := hH.eigenvalues i₀ ^ 2
  have hscale : ∀ τ : ℝ,
      (NormedSpace.exp (-((τ : ℂ) ^ 2) • (H * H)) * O *
        NormedSpace.exp (-((τ : ℂ) ^ 2) • (H * H)) * ρ₀).trace /
      (NormedSpace.exp (-((2 * τ ^ 2 : ℝ) : ℂ) • (H * H)) * ρ₀).trace =
      (∑ j : ι, ∑ k : ι,
        Complex.exp (-(((τ ^ 2 * ((hH.eigenvalues j ^ 2 - c0) +
          (hH.eigenvalues k ^ 2 - c0)) : ℝ) : ℂ))) * O' j k * ρ' k j) /
      (∑ j : ι,
        Complex.exp (-(((2 * τ ^ 2 * (hH.eigenvalues j ^ 2 - c0) : ℝ) : ℂ))) * ρ' j j) := by
    intro τ
    rw [hnum_eq, hden_eq]
    set s : ℂ := Complex.exp (((2 * τ ^ 2 * c0 : ℝ) : ℂ))
    have hs_ne : s ≠ 0 := Complex.exp_ne_zero _
    rw [← mul_div_mul_left _ _ hs_ne, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]
      congr 3; dsimp only [c0]; push_cast; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; dsimp only [c0]; push_cast; ring
  simp_rw [hscale]
  have hdecay : ∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun τ : ℝ ↦ Complex.exp (-(((τ ^ 2 * δ : ℝ) : ℂ)))) atTop (𝓝 0) := by
    intro δ hδ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ τ : ℝ, ‖Complex.exp (-(((τ ^ 2 * δ : ℝ) : ℂ)))‖ =
        Real.exp (-(τ ^ 2 * δ)) := fun τ ↦ by
      rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    simp_rw [hnorm]
    exact Real.tendsto_exp_atBot.comp
      ((Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hδ)
        (tendsto_pow_atTop two_ne_zero)).congr fun τ ↦ by ring)
  have hdiff_pos : ∀ j, j ≠ i₀ → 0 < hH.eigenvalues j ^ 2 - c0 := fun j hj ↦ by
    dsimp only [c0]
    have hlt := hgap j hj
    have hnn0 := hnn i₀
    nlinarith
  have hnum_lim : Tendsto
      (fun τ : ℝ ↦ ∑ j : ι, ∑ k : ι,
        Complex.exp (-(((τ ^ 2 * ((hH.eigenvalues j ^ 2 - c0) +
          (hH.eigenvalues k ^ 2 - c0)) : ℝ) : ℂ))) * O' j k * ρ' k j)
      atTop (𝓝 (O' i₀ i₀ * ρ' i₀ i₀)) := by
    have hterm : ∀ j k : ι,
        Tendsto (fun τ : ℝ ↦
          Complex.exp (-(((τ ^ 2 * ((hH.eigenvalues j ^ 2 - c0) +
            (hH.eigenvalues k ^ 2 - c0)) : ℝ) : ℂ))) * O' j k * ρ' k j)
          atTop (𝓝 (if j = i₀ ∧ k = i₀ then O' i₀ i₀ * ρ' i₀ i₀ else 0)) := by
      intro j k
      by_cases hjk : j = i₀ ∧ k = i₀
      · rcases hjk with ⟨rfl, rfl⟩
        simp only [and_self, ite_true, c0, sub_self, add_zero, mul_zero, Complex.ofReal_zero,
          neg_zero, Complex.exp_zero, one_mul]
        exact tendsto_const_nhds
      · rw [ite_eq_right hjk]
        have hpos : 0 < (hH.eigenvalues j ^ 2 - c0) + (hH.eigenvalues k ^ 2 - c0) := by
          have hj_nn : 0 ≤ hH.eigenvalues j ^ 2 - c0 := by
            by_cases hj : j = i₀
            · subst hj; simp [c0]
            · exact (hdiff_pos j hj).le
          have hk_nn : 0 ≤ hH.eigenvalues k ^ 2 - c0 := by
            by_cases hk : k = i₀
            · subst hk; simp [c0]
            · exact (hdiff_pos k hk).le
          by_cases hj : j = i₀
          · have hk : k ≠ i₀ := fun hk ↦ hjk ⟨hj, hk⟩
            linarith [hdiff_pos k hk]
          · linarith [hdiff_pos j hj]
        simpa using ((hdecay hpos).mul_const (O' j k)).mul_const (ρ' k j)
    have hsum := tendsto_sum_complex Finset.univ fun j _ ↦
      tendsto_sum_complex Finset.univ fun k _ ↦ hterm j k
    convert hsum using 2
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hj]
    · simp
  have hden_lim : Tendsto
      (fun τ : ℝ ↦ ∑ j : ι,
        Complex.exp (-(((2 * τ ^ 2 * (hH.eigenvalues j ^ 2 - c0) : ℝ) : ℂ))) * ρ' j j)
      atTop (𝓝 (ρ' i₀ i₀)) := by
    have hterm : ∀ j : ι,
        Tendsto (fun τ : ℝ ↦
          Complex.exp (-(((2 * τ ^ 2 * (hH.eigenvalues j ^ 2 - c0) : ℝ) : ℂ))) * ρ' j j)
          atTop (𝓝 (if j = i₀ then ρ' i₀ i₀ else 0)) := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        simp only [ite_true, c0, sub_self, mul_zero, Complex.ofReal_zero, neg_zero,
          Complex.exp_zero, one_mul]
        exact tendsto_const_nhds
      · rw [ite_eq_right hj]
        have hpos : 0 < 2 * (hH.eigenvalues j ^ 2 - c0) := by linarith [hdiff_pos j hj]
        have hrew : (fun τ : ℝ ↦
            Complex.exp (-(((2 * τ ^ 2 * (hH.eigenvalues j ^ 2 - c0) : ℝ) : ℂ))) * ρ' j j) =
            fun τ : ℝ ↦
              Complex.exp (-(((τ ^ 2 * (2 * (hH.eigenvalues j ^ 2 - c0)) : ℝ) : ℂ))) * ρ' j j := by
          funext τ; congr 4; ring
        rw [hrew]
        simpa using (hdecay hpos).mul_const (ρ' j j)
    have hsum := tendsto_sum_complex Finset.univ fun j _ ↦ hterm j
    convert hsum using 2
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hdiv := hnum_lim.div hden_lim hov
  rwa [mul_div_cancel_right₀ _ hov] at hdiv

/-- Single-site operator placing a 1-qubit matrix `M : Matrix Bool Bool ℂ` on site `j` of an
`N`-qubit spin chain (`Fin N → Bool`), acting as identity on all other sites. -/
def singleSiteOp {N : ℕ} (j : Fin N) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun y x ↦ if ∀ i, i ≠ j → y i = x i then M (y j) (x j) else 0

/-- `singleSiteOp` preserves Hermiticity. -/
theorem singleSiteOp_isHermitian {N : ℕ} (j : Fin N) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) : (singleSiteOp j M).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, singleSiteOp]
  have hiff : (∀ i, i ≠ j → x i = y i) ↔ (∀ i, i ≠ j → y i = x i) :=
    ⟨fun h i hi ↦ (h i hi).symm, fun h i hi ↦ (h i hi).symm⟩
  by_cases h : ∀ i, i ≠ j → y i = x i
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq (y j)) (x j)
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, star_zero]

/-- `singleSiteOp` preserves unitarity. -/
theorem singleSiteOp_mem_unitaryGroup {N : ℕ} (j : Fin N) {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    singleSiteOp j M ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hM' : M * Mᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM
  ext y x
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    singleSiteOp, Matrix.one_apply]
  by_cases hoff : ∀ i, i ≠ j → y i = x i
  · have hsum : ∑ z : Fin N → Bool,
        (if ∀ i, i ≠ j → y i = z i then M (y j) (z j) else 0) *
          star (if ∀ i, i ≠ j → x i = z i then M (x j) (z j) else 0) =
        ∑ b : Bool, M (y j) b * star (M (x j) b) := by
      have hsub : ∀ z : Fin N → Bool,
          (if ∀ i, i ≠ j → y i = z i then M (y j) (z j) else 0) *
            star (if ∀ i, i ≠ j → x i = z i then M (x j) (z j) else 0) =
          if z = Function.update y j (z j) then M (y j) (z j) * star (M (x j) (z j)) else 0 := by
        intro z
        have heq : (∀ i, i ≠ j → y i = z i) ↔ z = Function.update y j (z j) := by
          constructor
          · intro h; ext i; by_cases hi : i = j
            · subst hi; simp
            · rw [Function.update_of_ne hi]; exact (h i hi).symm
          · intro h i hi; rw [h, Function.update_of_ne hi]
        by_cases h1 : ∀ i, i ≠ j → y i = z i
        · have h2 : ∀ i, i ≠ j → x i = z i := fun i hi ↦ (hoff i hi).symm.trans (h1 i hi)
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (heq.mp h1)]
        · rw [ite_eq_right h1, zero_mul, ite_eq_right (mt heq.mpr h1)]
      simp_rw [hsub]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun z _ ↦ z j) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro z1 hz1 z2 hz2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        rw [hz1, hz2, heq]
      · intro b _
        refine ⟨Function.update y j b, ?_, by simp⟩
        simp
      · intro z _; rfl
    rw [hsum]
    have hmul : ∑ b : Bool, M (y j) b * star (M (x j) b) = (if y j = x j then 1 else 0) := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hM' (y j)) (x j)
    rw [hmul]
    have hfull : y = x ↔ y j = x j :=
      ⟨fun h ↦ congrFun h j, fun h ↦ funext fun i ↦ by
        by_cases hi : i = j
        · subst hi; exact h
        · exact hoff i hi⟩
    by_cases hyx : y = x
    · rw [ite_eq_left hyx, ite_eq_left (hfull.mp hyx)]
    · rw [ite_eq_right hyx, ite_eq_right (mt hfull.mpr hyx)]
  · have hne : y ≠ x := fun h ↦ hoff fun i _ ↦ congrFun h i
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ i, i ≠ j → y i = z i
    · have h2 : ¬ ∀ i, i ≠ j → x i = z i := fun h2 ↦
        hoff fun i hi ↦ (h1 i hi).trans (h2 i hi).symm
      rw [ite_eq_right h2, star_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Single-site operators on distinct sites commute. -/
theorem singleSiteOp_mul_comm {N : ℕ} {j k : Fin N} (hjk : j ≠ k)
    (M M' : Matrix Bool Bool ℂ) :
    singleSiteOp j M * singleSiteOp k M' = singleSiteOp k M' * singleSiteOp j M := by
  ext y x
  simp only [Matrix.mul_apply, singleSiteOp]
  by_cases hoff : ∀ i, i ≠ j → i ≠ k → y i = x i
  · have h1 : ∑ z : Fin N → Bool,
        (if ∀ i, i ≠ j → y i = z i then M (y j) (z j) else 0) *
          (if ∀ i, i ≠ k → z i = x i then M' (z k) (x k) else 0) =
        M (y j) (x j) * M' (y k) (x k) := by
      let z₀ : Fin N → Bool := Function.update y j (x j)
      rw [Finset.sum_eq_single z₀]
      · have ha : ∀ i, i ≠ j → y i = z₀ i := fun i hi ↦ by
          simp [z₀, Function.update_of_ne hi]
        have hb : ∀ i, i ≠ k → z₀ i = x i := fun i hi ↦ by
          by_cases hij : i = j
          · subst hij; simp [z₀]
          · simp [z₀, Function.update_of_ne hij, hoff i hij hi]
        rw [ite_eq_left ha, ite_eq_left hb]
        simp [z₀, Function.update_of_ne hjk.symm]
      · intro z _ hz
        by_cases ha : ∀ i, i ≠ j → y i = z i
        · by_cases hb : ∀ i, i ≠ k → z i = x i
          · exfalso; apply hz; ext i
            by_cases hij : i = j
            · subst hij; simp [z₀, hb i hjk]
            · simp [z₀, Function.update_of_ne hij, (ha i hij).symm]
          · rw [ite_eq_right hb, mul_zero]
        · rw [ite_eq_right ha, zero_mul]
      · simp
    have h2 : ∑ z : Fin N → Bool,
        (if ∀ i, i ≠ k → y i = z i then M' (y k) (z k) else 0) *
          (if ∀ i, i ≠ j → z i = x i then M (z j) (x j) else 0) =
        M' (y k) (x k) * M (y j) (x j) := by
      let z₁ : Fin N → Bool := Function.update y k (x k)
      rw [Finset.sum_eq_single z₁]
      · have ha : ∀ i, i ≠ k → y i = z₁ i := fun i hi ↦ by
          simp [z₁, Function.update_of_ne hi]
        have hb : ∀ i, i ≠ j → z₁ i = x i := fun i hi ↦ by
          by_cases hik : i = k
          · subst hik; simp [z₁]
          · simp [z₁, Function.update_of_ne hik, hoff i hi hik]
        rw [ite_eq_left ha, ite_eq_left hb]
        simp [z₁, Function.update_of_ne hjk]
      · intro z _ hz
        by_cases ha : ∀ i, i ≠ k → y i = z i
        · by_cases hb : ∀ i, i ≠ j → z i = x i
          · exfalso; apply hz; ext i
            by_cases hik : i = k
            · subst hik; simp [z₁, hb i hjk.symm]
            · simp [z₁, Function.update_of_ne hik, (ha i hik).symm]
          · rw [ite_eq_right hb, mul_zero]
        · rw [ite_eq_right ha, zero_mul]
      · simp
    rw [h1, h2, mul_comm]
  · push Not at hoff
    rcases hoff with ⟨i₀, hi₀j, hi₀k, hne⟩
    have hlhs : ∑ z : Fin N → Bool,
        (if ∀ i, i ≠ j → y i = z i then M (y j) (z j) else 0) *
          (if ∀ i, i ≠ k → z i = x i then M' (z k) (x k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases ha : ∀ i, i ≠ j → y i = z i
      · have hb : ¬ ∀ i, i ≠ k → z i = x i := fun hb ↦
          hne ((ha i₀ hi₀j).trans (hb i₀ hi₀k))
        rw [ite_eq_right hb, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
    have hrhs : ∑ z : Fin N → Bool,
        (if ∀ i, i ≠ k → y i = z i then M' (y k) (z k) else 0) *
          (if ∀ i, i ≠ j → z i = x i then M (z j) (x j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases ha : ∀ i, i ≠ k → y i = z i
      · have hb : ¬ ∀ i, i ≠ j → z i = x i := fun hb ↦
          hne ((ha i₀ hi₀k).trans (hb i₀ hi₀j))
        rw [ite_eq_right hb, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
    rw [hlhs, hrhs]

private lemma singleSiteOp_mul_isHermitian {N : ℕ} (j k : Fin N) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) :
    (singleSiteOp j M * singleSiteOp k M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (singleSiteOp_isHermitian j hM).eq,
    (singleSiteOp_isHermitian k hM).eq]
  by_cases hjk : j = k
  · subst hjk; rfl
  · exact singleSiteOp_mul_comm (Ne.symm hjk) M M

/-- The 1D periodic Heisenberg Hamiltonian (Sec. IV.A Eq. (457), `main.tex:457`):
$$H = J \sum_{j=0}^{N-1} \bigl(X_j X_{j+1} + Y_j Y_{j+1} + Z_j Z_{j+1}\bigr) + E_0 I,$$
with periodic boundary condition $N \equiv 0$, built on `Cslib.Quantum.{pauliX, pauliY, pauliZ}`. -/
noncomputable def heisenbergHamiltonian (N : ℕ) (hN : 0 < N) (J E₀ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (J : ℂ) • (∑ j : Fin N,
    let k : Fin N := ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
    singleSiteOp j Cslib.Quantum.pauliX * singleSiteOp k Cslib.Quantum.pauliX +
    singleSiteOp j Cslib.Quantum.pauliY * singleSiteOp k Cslib.Quantum.pauliY +
    singleSiteOp j Cslib.Quantum.pauliZ * singleSiteOp k Cslib.Quantum.pauliZ) +
  (E₀ : ℂ) • (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)

/-- The 1D periodic Heisenberg Hamiltonian is Hermitian for all real $J, E_0$ and $N \ge 1$. -/
theorem heisenbergHamiltonian_isHermitian (N : ℕ) (hN : 0 < N) (J E₀ : ℝ) :
    (heisenbergHamiltonian N hN J E₀).IsHermitian := by
  unfold heisenbergHamiltonian
  have hsum : (∑ j : Fin N,
      let k : Fin N := ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
      singleSiteOp j Cslib.Quantum.pauliX * singleSiteOp k Cslib.Quantum.pauliX +
      singleSiteOp j Cslib.Quantum.pauliY * singleSiteOp k Cslib.Quantum.pauliY +
      singleSiteOp j Cslib.Quantum.pauliZ * singleSiteOp k Cslib.Quantum.pauliZ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    have hx := singleSiteOp_mul_isHermitian j ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
      Cslib.Quantum.pauliX_isHermitian
    have hy := singleSiteOp_mul_isHermitian j ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
      Cslib.Quantum.pauliY_isHermitian
    have hz := singleSiteOp_mul_isHermitian j ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
      Cslib.Quantum.pauliZ_isHermitian
    exact ((hx.add hy).add hz).eq
  have h1 : ((J : ℂ) • (∑ j : Fin N,
      let k : Fin N := ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩
      singleSiteOp j Cslib.Quantum.pauliX * singleSiteOp k Cslib.Quantum.pauliX +
      singleSiteOp j Cslib.Quantum.pauliY * singleSiteOp k Cslib.Quantum.pauliY +
      singleSiteOp j Cslib.Quantum.pauliZ * singleSiteOp k Cslib.Quantum.pauliZ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsum.eq, Complex.star_def,
      Complex.conj_ofReal]
  have h2 : ((E₀ : ℂ) • (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  exact h1.add h2

/-- The two-site correlator observable $O = Z_0 Z_1$ (Sec. IV.A Eq. (459), `main.tex:459`). -/
noncomputable def twoSiteZCorrelator (N : ℕ) (hN : 2 ≤ N) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  singleSiteOp ⟨0, by omega⟩ Cslib.Quantum.pauliZ *
    singleSiteOp ⟨1, by omega⟩ Cslib.Quantum.pauliZ

/-- $O = Z_0 Z_1$ is Hermitian. -/
theorem twoSiteZCorrelator_isHermitian (N : ℕ) (hN : 2 ≤ N) :
    (twoSiteZCorrelator N hN).IsHermitian :=
  singleSiteOp_mul_isHermitian _ _ Cslib.Quantum.pauliZ_isHermitian

/-- $O = Z_0 Z_1$ is unitary. -/
theorem twoSiteZCorrelator_mem_unitaryGroup (N : ℕ) (hN : 2 ≤ N) :
    twoSiteZCorrelator N hN ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ :=
  Submonoid.mul_mem _
    (singleSiteOp_mem_unitaryGroup _ Cslib.Quantum.pauliZ_mem_unitaryGroup)
    (singleSiteOp_mem_unitaryGroup _ Cslib.Quantum.pauliZ_mem_unitaryGroup)

end Papers.arxiv_2509_14451
