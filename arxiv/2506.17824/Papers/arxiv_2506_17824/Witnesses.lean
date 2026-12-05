module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Cultice, Md. Saif Hassan Onim,
   Annarita Giani, Himanshu Thapliyal, "Quantum-Hybrid Support Vector Machines for Anomaly
   Detection in Industrial Control Systems", arXiv:2506.17824, https://arxiv.org/abs/2506.17824.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17824.KernelAlignment
public import Papers.arxiv_2506_17824.OCSVM
public import Papers.arxiv_2506_17824.Preprocessing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

Provides unconditional, non-degenerate intended-domain witnesses verifying that the hypotheses of
the main theorems across `QuantumKernel`, `KernelAlignment`, `Preprocessing`, and `OCSVM` are
jointly satisfiable on concrete non-trivial quantum circuits, datasets, and OCSVM instances.

## Main results

- `witness_hadamard_fidelity_kernel`: concrete 1-qubit unitary feature map (`I` and Hadamard `H`)
  on `Fin 2` yielding a non-diagonal quantum fidelity kernel matrix with `k(0, 1) = 1 / 2`,
  satisfying all Mercer, alignment, KTA, and Quantum-Hybrid OCSVM strong-duality theorems.
- `witness_zScore_and_movingAverage`: concrete non-constant dataset witness for moving average
  and Z-score standardization (`sampleStd > 0`, `sampleMean (zScore x) = 0`,
  `sampleStd (zScore x) = 1`).
- `witness_ocsvm_primal_dual_explicit`: explicit non-symmetric `Fin 2` OCSVM primal-dual optimal
  solution in `EuclideanSpace ℝ (Fin 2)` with `ν = 1 / 2`, verifying zero duality gap directly.
-/

namespace Papers.arxiv_2506_17824

public section

/-- Concrete 1-qubit unitary feature map sending input `0 ↦ I` and `1 ↦ H` (the Hadamard gate
`Cslib.Quantum.Gate.hadamard`), yielding states `|0⟩` and `|+⟩` with non-trivial fidelity
`k(0, 1) = 1 / 2`. -/
noncomputable def hadamardFeatureMap : Fin 2 → Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  Fin.cases (1 : Matrix.unitaryGroup (Fin 1 → Bool) ℂ) (fun _ ↦ Cslib.Quantum.Gate.hadamard)

/-- The computational basis state `|0⟩` on one qubit (`fun _ ↦ false`). -/
def zeroQubit : Fin 1 → Bool := fun _ ↦ false

/-- Joint non-vacuity witness for the quantum fidelity kernel, exponentiated post-processed
kernel, kernel alignment, KTA, dissimilarity, and Quantum-Hybrid OCSVM strong-duality theorems on
a concrete non-diagonal 1-qubit Hadamard feature map. -/
theorem witness_hadamard_fidelity_kernel :
    let K := fidelityKernelMatrix hadamardFeatureMap zeroQubit id
    let Kp := expPostKernelMatrix K
    let y : Fin 2 → ℝ := ![1, -1]
    K 0 0 = 1 ∧
    K 1 1 = 1 ∧
    K 0 1 = 1 / 2 ∧
    K.PosSemidef ∧
    Kp.PosSemidef ∧
    kernelTargetAlignment K y = kernelTargetAlignmentSimplified K y ∧
    kernelTargetAlignment K y ∈ Set.Icc (0 : ℝ) 1 ∧
    kernelDissimilarity K Kp ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
      (ζ α : Fin 2 → ℝ),
      gramMatrix φ = K ∧
      OcsvmPrimalFeasible φ w ρ ζ ∧
      OcsvmDualFeasible (1 / 2 : ℝ) α ∧
      ocsvmPrimalObjective (1 / 2 : ℝ) w ρ ζ = ocsvmDualObjective K α := by
  have hk01 : fidelityKernel hadamardFeatureMap zeroQubit 0 1 = 1 / 2 := by
    have h0 : hadamardFeatureMap 0 = 1 := rfl
    rw [fidelityKernel_eq_norm_entry_sq_of_one_left hadamardFeatureMap zeroQubit h0]
    have hentry :
        (hadamardFeatureMap 1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) zeroQubit zeroQubit =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      have h1 : hadamardFeatureMap 1 = Cslib.Quantum.Gate.hadamard := rfl
      rw [h1, Cslib.Quantum.Gate.hadamard_apply]
      simp [zeroQubit]
    rw [hentry, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hK_psd : (fidelityKernelMatrix hadamardFeatureMap zeroQubit id).PosSemidef :=
    fidelityKernelMatrix_posSemidef hadamardFeatureMap zeroQubit id
  have hKp_psd :
      (expPostKernelMatrix (fidelityKernelMatrix hadamardFeatureMap zeroQubit id)).PosSemidef :=
    expPostKernelMatrix_fidelity_posSemidef hadamardFeatureMap zeroQubit id
  have hpm : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 1 ∨ (![1, -1] : Fin 2 → ℝ) i = -1 := by
    intro i
    fin_cases i <;> simp
  obtain ⟨φ, w, ρ, ζ, α, hgram, hp, hd, _, heq, _, _⟩ :=
    qsvm_fidelity_strong_duality hadamardFeatureMap zeroQubit id (ν := 1 / 2)
      (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, hK_psd, hKp_psd, ?_, ?_, ?_, φ, w, ρ, ζ, α, hgram, hp, hd, heq⟩
  · simp [fidelityKernelMatrix_apply, fidelityKernel_self]
  · simp [fidelityKernelMatrix_apply, fidelityKernel_self]
  · simpa [fidelityKernelMatrix_apply] using hk01
  · exact kernelTargetAlignment_eq_simplified_of_pm_one
      (fidelityKernelMatrix_isSymm hadamardFeatureMap zeroQubit id) hpm
  · exact kernelTargetAlignment_fidelity_mem_Icc hadamardFeatureMap zeroQubit id ![1, -1]
  · exact kernelDissimilarity_mem_Icc_of_posSemidef hK_psd hKp_psd

/-- Concrete non-constant intended-domain witness for Z-score standardization and moving average
(`main.tex:590-596`). -/
theorem witness_zScore_and_movingAverage :
    let x : Fin 2 → ℝ := ![1, 3]
    0 < sampleStd x ∧
    sampleMean (zScore x) = 0 ∧
    sampleStd (zScore x) = 1 ∧
    movingAverage (fun t : ℤ ↦ (t : ℝ)) 2 5 = 9 / 2 := by
  have hstd : 0 < sampleStd (![1, 3] : Fin 2 → ℝ) := by
    rw [sampleStd_pos_iff]
    refine ⟨0, 1, ?_⟩
    norm_num
  refine ⟨hstd, sampleMean_zScore _, sampleStd_zScore hstd, ?_⟩
  rw [movingAverage_two]
  norm_num

/-- Explicit non-degenerate primal-dual optimal OCSVM witness on `EuclideanSpace ℝ (Fin 2)` with
asymmetric feature vectors `φ 0 = (2, 0)`, `φ 1 = (0, 1)`, and `ν = 1 / 2`, exhibiting exact zero
duality gap `Primal = Dual = -2 / 5`. -/
theorem witness_ocsvm_primal_dual_explicit :
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 4 / 5]
    let ρ : ℝ := 4 / 5
    let ζ : Fin 2 → ℝ := 0
    let α : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    OcsvmPrimalFeasible φ w ρ ζ ∧
    OcsvmDualFeasible (1 / 2 : ℝ) α ∧
    w = ∑ i : Fin 2, α i • φ i ∧
    ocsvmPrimalObjective (1 / 2 : ℝ) w ρ ζ = -(2 / 5 : ℝ) ∧
    ocsvmDualObjective (gramMatrix φ) α = -(2 / 5 : ℝ) := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 0], WithLp.toLp 2 ![0, 1]]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 4 / 5]
  let ρ : ℝ := 4 / 5
  let ζ : Fin 2 → ℝ := 0
  let α : Fin 2 → ℝ := ![1 / 5, 4 / 5]
  have hw_eq : w = ∑ i : Fin 2, α i • φ i := by
    ext k
    simp only [w, α, φ, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    fin_cases k <;> norm_num
  have hinner0 : inner ℝ w (φ 0) = 4 / 5 := by
    rw [PiLp.inner_apply]
    simp [w, φ, Fin.sum_univ_two]
    norm_num
  have hinner1 : inner ℝ w (φ 1) = 4 / 5 := by
    rw [PiLp.inner_apply]
    simp [w, φ, Fin.sum_univ_two]
  have hp : OcsvmPrimalFeasible φ w ρ ζ := by
    refine ⟨fun i ↦ ?_, fun _ ↦ le_rfl⟩
    fin_cases i
    · change ρ - ζ 0 ≤ inner ℝ w (φ 0)
      rw [hinner0]
      simp [ρ, ζ]
    · change ρ - ζ 1 ≤ inner ℝ w (φ 1)
      rw [hinner1]
      simp [ρ, ζ]
  have hd : OcsvmDualFeasible (1 / 2 : ℝ) α := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [α]
    · fin_cases i <;> norm_num [α]
    · simp [α, Fin.sum_univ_two]
      norm_num
  have hnorm_w : ‖w‖ ^ 2 = 4 / 5 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [w, Fin.sum_univ_two]
    norm_num
  have hprimal : ocsvmPrimalObjective (1 / 2 : ℝ) w ρ ζ = -(2 / 5 : ℝ) := by
    rw [ocsvmPrimalObjective_zero_slack, hnorm_w]
    norm_num [ρ]
  have hdual : ocsvmDualObjective (gramMatrix φ) α = -(2 / 5 : ℝ) := by
    rw [ocsvmDualObjective_gramMatrix_eq, ← hw_eq, hnorm_w]
    norm_num
  exact ⟨hp, hd, hw_eq, hprimal, hdual⟩

end

end Papers.arxiv_2506_17824
