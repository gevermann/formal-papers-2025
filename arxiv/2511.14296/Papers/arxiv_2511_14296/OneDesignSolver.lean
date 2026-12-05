module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Papers.arxiv_2511_14296.Kernel

import Mathlib.Data.Nat.Choose.Sum

/-!
# Encoded 1-Design Permutation Twirling, Classical Baselines, and the PHQC Hybrid Solver

This module formalizes the blockwise permutation twirling identities, existence lower bounds,
heavy-output shot-complexity reductions, structured vs. raw-bitstring classical baselines, and the
Polytime Hybrid Quantum-Classical (PHQC) post-processing solver and sample-complexity guarantees
from Sections 3.1, 3.3, 3.4, and 4.3 of `arXiv:2511.14296v1` under standard Lean axioms.

## Main declarations

- **Section 3.1**: `blockwisePermAction`, `singlePermMatrix`,
  `blockwisePermMatrix`, `coarseAngleGrid`, `meanOperator`,
  `exists_le_re_trace_mul_of_isDensityMatrix`, `blockwisePermMatrix_twirl_conj_single`,
  `blockwisePermMatrix_twirl_diagonal_eq_haarTwirl`, `isUnitaryOneDesign_signedPermMatrix`,
  `blockwisePermMatrix_twirl_overlap_eq`, `twirledCEQAOAOverlap`, `exists_le_twirledCEQAOAOverlap`,
  `exists_le_twirledCEQAOADepthOverlap`, `CEQAOAKernel.IsFeasibleOptimum`,
  `exists_feasibleOptimum_grid_twirledCEQAOAOverlap`, `nativeCEQAOAOverlap_le_one`,
  `heavy_output_shot_reduction`, `nativeCEQAOA_shot_bound_of_log_div_le`,
  `nativeCEQAOA_shot_bound_of_inv_pow_le`.
- **Section 3.3**: `uniformBlockHitProb`,
  `iidExpectedTrials`, `twirledFeasibleHitProb`, `modelA_uniform_and_twirled_baseline`,
  `firstHitQueries`, `mean_firstHitQueries_powersetCard`, `modelB_raw_bitstring_expected_queries`,
  `modelB_to_quantum_trial_ratio`.
- **Sections 3.4 & 4.3**: `chernoff_shot_bound`,
  `phqcChecker`, `phqcChecker_of_exists_isFeasibleOptimum`, `CEQAOAKernel.optimalSet`,
  `phqc_sample_complexity`, `phqc_sample_complexity_of_cascade_bound`,
  `block_locking_shot_advantage_ratio`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixGroups

/-! ### 1. Blockwise permutation twirling and existence lower bounds -/

section OneDesignTwirl

/-- Independent blockwise permutation action $\sigma \cdot z = (b \mapsto \sigma_b(z_b))$. -/
def blockwisePermAction {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (z : Fin m → Fin n) : Fin m → Fin n := fun b ↦ σ b (z b)

lemma blockwisePermAction_def {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) (z : Fin m → Fin n) :
    blockwisePermAction σ z = fun b ↦ σ b (z b) := rfl
@[simp] lemma blockwisePermAction_apply {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (z : Fin m → Fin n) (b : Fin m) : blockwisePermAction σ z b = σ b (z b) := rfl
@[simp] lemma blockwisePermAction_one {m n : ℕ} (z : Fin m → Fin n) :
    blockwisePermAction 1 z = z := rfl
lemma blockwisePermAction_mul {m n : ℕ} (σ₁ σ₂ : Fin m → Equiv.Perm (Fin n)) (z : Fin m → Fin n) :
    blockwisePermAction (σ₁ * σ₂) z = blockwisePermAction σ₁ (blockwisePermAction σ₂ z) := rfl
@[simp] lemma blockwisePermAction_inv_apply_self {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (z : Fin m → Fin n) : blockwisePermAction σ⁻¹ (blockwisePermAction σ z) = z := by ext b; simp
@[simp] lemma blockwisePermAction_apply_inv_self {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (z : Fin m → Fin n) : blockwisePermAction σ (blockwisePermAction σ⁻¹ z) = z := by ext b; simp

/-- Single-block complex permutation matrix sending $|j\rangle$ to $|\tau(j)\rangle$. -/
def singlePermMatrix {n : ℕ} (τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ if i = τ j then 1 else 0

lemma singlePermMatrix_def {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    singlePermMatrix τ = Matrix.of fun i j ↦ if i = τ j then 1 else 0 := rfl
@[simp] lemma singlePermMatrix_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    singlePermMatrix τ i j = if i = τ j then 1 else 0 := rfl
@[simp] lemma singlePermMatrix_one (n : ℕ) : singlePermMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
lemma singlePermMatrix_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    singlePermMatrix (τ₁ * τ₂) = singlePermMatrix τ₁ * singlePermMatrix τ₂ := by
  ext i k; simp only [singlePermMatrix_apply, Matrix.mul_apply, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single (τ₂ k)]
  · by_cases hik : i = τ₁ (τ₂ k) <;> simp [hik]
  · intro j _ hj; simp [hj]
  · intro hk; exact (hk (Finset.mem_univ _)).elim
@[simp] lemma singlePermMatrix_conjTranspose {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (singlePermMatrix τ)ᴴ = singlePermMatrix τ⁻¹ := by
  ext i j; simp only [Matrix.conjTranspose_apply, singlePermMatrix_apply, Equiv.Perm.inv_def]
  have heq : (j = τ i) ↔ (i = τ.symm j) :=
    ⟨fun h ↦ by rw [h, Equiv.symm_apply_apply], fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  by_cases h : i = τ.symm j <;> simp [heq, h]

/-- Every `singlePermMatrix τ` is unitary in `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem singlePermMatrix_mem_unitaryGroup {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    singlePermMatrix τ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, singlePermMatrix_conjTranspose,
    ← singlePermMatrix_mul, mul_inv_cancel, singlePermMatrix_one]

/-- Blockwise tensor-product permutation matrix $\bigotimes_{b=0}^{m-1} P_{\sigma_b}$. -/
def blockwisePermMatrix {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ := Matrix.piKronecker fun b ↦ singlePermMatrix (σ b)

lemma blockwisePermMatrix_def {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    blockwisePermMatrix σ = Matrix.piKronecker fun b ↦ singlePermMatrix (σ b) := rfl
@[simp] lemma blockwisePermMatrix_apply {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (z w : Fin m → Fin n) :
    blockwisePermMatrix σ z w = if z = blockwisePermAction σ w then 1 else 0 := by
  rw [blockwisePermMatrix_def, Matrix.piKronecker_apply]; split_ifs with h
  · exact Finset.prod_eq_one fun b _ ↦ by simp [congrFun h b]
  · obtain ⟨b₀, hb₀⟩ : ∃ b : Fin m, z b ≠ σ b (w b) := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])
@[simp] lemma blockwisePermMatrix_one (m n : ℕ) :
    blockwisePermMatrix (1 : Fin m → Equiv.Perm (Fin n)) = 1 := by simp [blockwisePermMatrix_def]
lemma blockwisePermMatrix_mul {m n : ℕ} (σ₁ σ₂ : Fin m → Equiv.Perm (Fin n)) :
    blockwisePermMatrix (σ₁ * σ₂) = blockwisePermMatrix σ₁ * blockwisePermMatrix σ₂ := by
  simp [blockwisePermMatrix_def, Matrix.piKronecker_mul, singlePermMatrix_mul]
@[simp] lemma blockwisePermMatrix_conjTranspose {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    (blockwisePermMatrix σ)ᴴ = blockwisePermMatrix σ⁻¹ := by
  simp [blockwisePermMatrix_def, Matrix.piKronecker_conjTranspose]

/-- Every `blockwisePermMatrix σ` belongs to `Matrix.unitaryGroup (Fin m → Fin n) ℂ`. -/
theorem blockwisePermMatrix_mem_unitaryGroup {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n)) :
    blockwisePermMatrix σ ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockwisePermMatrix_conjTranspose,
    ← blockwisePermMatrix_mul, mul_inv_cancel, blockwisePermMatrix_one]

lemma blockwisePermMatrix_conj_single {m n : ℕ} (σ : Fin m → Equiv.Perm (Fin n))
    (w₁ w₂ : Fin m → Fin n) (c : ℂ) :
    blockwisePermMatrix σ * Matrix.single w₁ w₂ c * (blockwisePermMatrix σ)ᴴ =
      Matrix.single (blockwisePermAction σ w₁) (blockwisePermAction σ w₂) c := by
  ext z₁ z₂; simp only [Matrix.mul_apply, Matrix.single_apply, blockwisePermMatrix_conjTranspose,
    blockwisePermMatrix_apply]
  rw [Finset.sum_eq_single w₂]
  · rw [Finset.sum_eq_single w₁]
    · have heq₁ : (z₁ = blockwisePermAction σ w₁) ↔ (blockwisePermAction σ w₁ = z₁) := eq_comm
      have heq₂ : (w₂ = blockwisePermAction σ⁻¹ z₂) ↔ (blockwisePermAction σ w₂ = z₂) :=
        ⟨fun h ↦ by rw [h, blockwisePermAction_apply_inv_self],
          fun h ↦ by rw [← h, blockwisePermAction_inv_apply_self]⟩
      by_cases h₁ : blockwisePermAction σ w₁ = z₁ <;>
        by_cases h₂ : blockwisePermAction σ w₂ = z₂ <;> simp [heq₁, heq₂, h₁, h₂]
    · intro a _ ha; simp [ha.symm]
    · intro hw₁; exact (hw₁ (Finset.mem_univ _)).elim
  · intro b _ hb; rw [Finset.sum_eq_zero (fun a _ ↦ by simp [hb.symm]), zero_mul]
  · intro hw₂; exact (hw₂ (Finset.mem_univ _)).elim

lemma conjTranspose_blockwisePermMatrix_mulVec_apply {m n : ℕ}
    (σ : Fin m → Equiv.Perm (Fin n)) (v : (Fin m → Fin n) → ℂ) (z : Fin m → Fin n) :
    ((blockwisePermMatrix σ)ᴴ *ᵥ v) z = v (blockwisePermAction σ z) := by
  rw [blockwisePermMatrix_conjTranspose, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (blockwisePermAction σ z)]
  · simp
  · intro w _ hw
    simp [show z ≠ blockwisePermAction σ⁻¹ w from fun h ↦
      hw (by rw [h, blockwisePermAction_apply_inv_self])]
  · intro hz; exact (hz (Finset.mem_univ _)).elim

/-- Independent blockwise permutations do not preserve column one-hot feasibility in general: on
$2 \times 2$ assignments, swapping block $0$ while fixing block $1$ sends `id` to a collision. -/
theorem exists_blockwisePermAction_not_mem_feasibleSet_permConstraintKernel
    (obj : (Fin 2 → Fin 2) → ℝ) :
    id ∈ (permConstraintKernel 2 obj).feasibleSet ∧
      blockwisePermAction (fun b : Fin 2 ↦ if b = 0 then Equiv.swap 0 1 else 1) id ∉
        (permConstraintKernel 2 obj).feasibleSet := by
  rw [mem_feasibleSet_permConstraintKernel_iff, mem_feasibleSet_permConstraintKernel_iff]
  refine ⟨Function.bijective_id, fun hbij ↦ Fin.zero_ne_one (hbij.1 ?_)⟩; decide

/-- Coarse $(n + 1)$-point angle grid $\mathcal{G}_{n+1} = \{j \pi / n : 0 \le j \le n\}$. -/
def coarseAngleGrid (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image fun j : ℕ ↦ (j : ℝ) * Real.pi / n

lemma coarseAngleGrid_def (n : ℕ) :
    coarseAngleGrid n = (Finset.range (n + 1)).image fun j : ℕ ↦ (j : ℝ) * Real.pi / n := rfl
@[simp] theorem zero_mem_coarseAngleGrid (n : ℕ) : (0 : ℝ) ∈ coarseAngleGrid n :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp⟩
theorem coarseAngleGrid_nonempty (n : ℕ) : (coarseAngleGrid n).Nonempty :=
  ⟨0, zero_mem_coarseAngleGrid n⟩
theorem pi_mem_coarseAngleGrid {n : ℕ} (hn : 0 < n) : Real.pi ∈ coarseAngleGrid n :=
  Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n),
    mul_div_cancel_left₀ Real.pi (Nat.cast_ne_zero.mpr hn.ne')⟩

theorem mem_Icc_of_mem_coarseAngleGrid {n : ℕ} {θ : ℝ} (hθ : θ ∈ coarseAngleGrid n) :
    θ ∈ Set.Icc 0 Real.pi := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hθ
  have hle : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg j) Real.pi_pos.le) (Nat.cast_nonneg n), ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [Real.pi_pos.le]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]; nlinarith [Real.pi_pos]

theorem card_coarseAngleGrid {n : ℕ} (hn : 0 < n) : (coarseAngleGrid n).card = n + 1 := by
  rw [coarseAngleGrid_def, Finset.card_image_of_injective, Finset.card_range]
  exact fun i j hij ↦ Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero
    ((div_left_inj₀ (Nat.cast_ne_zero.mpr hn.ne')).mp hij))

/-- Arithmetic mean operator $\overline{O} = |s|^{-1} \sum_{t \in s} O_t$. -/
def meanOperator {T d : Type*} (s : Finset T) (O : T → Matrix d d ℂ) : Matrix d d ℂ :=
  (s.card : ℂ)⁻¹ • ∑ t ∈ s, O t

lemma meanOperator_def {T d : Type*} (s : Finset T) (O : T → Matrix d d ℂ) :
    meanOperator s O = (s.card : ℂ)⁻¹ • ∑ t ∈ s, O t := rfl
@[simp] lemma meanOperator_empty {T d : Type*} (O : T → Matrix d d ℂ) :
    meanOperator (∅ : Finset T) O = 0 := by simp [meanOperator_def]

theorem isHermitian_meanOperator {T d : Type*} {s : Finset T} {O : T → Matrix d d ℂ}
    (hO : ∀ t ∈ s, (O t).IsHermitian) : (meanOperator s O).IsHermitian := by
  rw [Matrix.IsHermitian, meanOperator_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1; · simp [star_inv₀]
  exact Finset.sum_congr rfl fun t ht ↦ (hO t ht).eq

private lemma im_trace_mul_eq_zero_of_isHermitian {d : Type*} [Fintype d]
    {ρ H : Matrix d d ℂ} (hρ : ρ.IsHermitian) (hH : H.IsHermitian) : ((ρ * H).trace).im = 0 := by
  have hconj : star (ρ * H).trace = (ρ * H).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hH.eq, Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Linearity of the real trace expectation across `meanOperator s O`. -/
theorem re_trace_mul_meanOperator {T d : Type*} [Fintype d] (s : Finset T)
    (O : T → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    ((ρ * meanOperator s O).trace).re = (s.card : ℝ)⁻¹ * ∑ t ∈ s, ((ρ * O t).trace).re := by
  rw [meanOperator_def, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum,
    show ((s.card : ℂ)⁻¹) = (((s.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_sum]

/-- Averaging principle for real trace expectations of a finite nonempty operator family. -/
theorem exists_le_re_trace_mul_meanOperator {T d : Type*} [Fintype d] {s : Finset T}
    (hs : s.Nonempty) (O : T → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    ∃ tStar ∈ s, ((ρ * meanOperator s O).trace).re ≤ ((ρ * O tStar).trace).re := by
  obtain ⟨tStar, htStar, hmax⟩ := s.exists_max_image (fun t ↦ ((ρ * O t).trace).re) hs
  have hsum : ∑ t ∈ s, ((ρ * O t).trace).re ≤ (s.card : ℝ) * ((ρ * O tStar).trace).re := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s _ _ hmax
  exact ⟨tStar, htStar, re_trace_mul_meanOperator s O ρ ▸
    (inv_mul_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)).mpr (by linarith)⟩

/-- Existence from an average for Hermitian observables in a quantum density state: the complex
expectations are real-valued and some index $t^\star \in s$ attains at least the mean value. -/
theorem exists_le_re_trace_mul_of_isDensityMatrix {T d : Type*} [Fintype d] {s : Finset T}
    (hs : s.Nonempty) {O : T → Matrix d d ℂ} (hO : ∀ t ∈ s, (O t).IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ tStar ∈ s, (ρ * meanOperator s O).trace = (((ρ * meanOperator s O).trace).re : ℂ) ∧
      (ρ * O tStar).trace = (((ρ * O tStar).trace).re : ℂ) ∧
      ((ρ * meanOperator s O).trace).re ≤ ((ρ * O tStar).trace).re := by
  obtain ⟨tStar, htStar, hle⟩ := exists_le_re_trace_mul_meanOperator hs O ρ
  exact ⟨tStar, htStar,
    Complex.ext rfl
      (im_trace_mul_eq_zero_of_isHermitian hρ.isHermitian (isHermitian_meanOperator hO)),
    Complex.ext rfl (im_trace_mul_eq_zero_of_isHermitian hρ.isHermitian (hO tStar htStar)), hle⟩

/-- Uniform conjugation of any basis projector $|x^\star\rangle\langle x^\star|$ by blockwise
permutations yields $n^{-m} I_{n^m}$. -/
theorem blockwisePermMatrix_twirl_single {m n : ℕ} (hn : 0 < n) (xStar : Fin m → Fin n) :
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ)⁻¹ •
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        blockwisePermMatrix σ * Matrix.single xStar xStar 1 * (blockwisePermMatrix σ)ᴴ =
      (((n : ℂ) ^ m)⁻¹) • (1 : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) := by
  simp_rw [blockwisePermMatrix_conj_single]
  set M : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ := ∑ σ : Fin m → Equiv.Perm (Fin n),
    Matrix.single (blockwisePermAction σ xStar) (blockwisePermAction σ xStar) 1
  have hoff : ∀ z w : Fin m → Fin n, z ≠ w → M z w = 0 := fun z w hzw ↦ by
    simp only [M, Matrix.sum_apply, Matrix.single_apply]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      split_ifs with h; · exact (hzw (h.1.symm.trans h.2)).elim
      · rfl
  have hdiag_const : ∀ z₁ z₂ : Fin m → Fin n, M z₁ z₁ = M z₂ z₂ := fun z₁ z₂ ↦ by
    simp only [M, Matrix.sum_apply, Matrix.single_apply, and_self]
    let π : Fin m → Equiv.Perm (Fin n) := fun b ↦ Equiv.swap (z₁ b) (z₂ b)
    rw [← Equiv.sum_comp (Equiv.mulLeft π)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have heq : (blockwisePermAction (π * σ) xStar = z₁) ↔ (blockwisePermAction σ xStar = z₂) := by
      simp [funext_iff, π, Equiv.swap_apply_eq_iff]
    simp [heq]
  let z₀ : Fin m → Fin n := fun _ ↦ ⟨0, hn⟩
  have hsum_diag : ∑ z : Fin m → Fin n, M z z =
      (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ) := by
    simp only [M, Matrix.sum_apply, Matrix.single_apply, and_self]; rw [Finset.sum_comm]; simp
  have hconst : ∑ z : Fin m → Fin n, M z z = ((n : ℂ) ^ m) * M z₀ z₀ := by
    rw [Finset.sum_congr rfl fun z _ ↦ hdiag_const z z₀]; simp
  have hnm : ((n : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
  have hval : M z₀ z₀ = (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ) * (((n : ℂ) ^ m)⁻¹) := by
    rw [← inv_mul_cancel_left₀ hnm (M z₀ z₀), ← hconst, hsum_diag, mul_comm]
  have hcard_ne : (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext z w; simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hzw : z = w
  · subst hzw; rw [hdiag_const z z₀, hval, inv_mul_cancel_left₀ hcard_ne, Matrix.one_apply_eq,
      mul_one]
  · rw [hoff z w hzw, Matrix.one_apply_ne hzw, mul_zero, mul_zero]

/-- Operator-level blockwise permutation twirl identity under unitary $U \in \mathrm{U}(n^m)$. -/
theorem blockwisePermMatrix_twirl_conj_single {m n : ℕ} (hn : 0 < n)
    {U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ) (xStar : Fin m → Fin n) :
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ)⁻¹ •
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        Uᴴ * blockwisePermMatrix σ * Matrix.single xStar xStar 1 * (blockwisePermMatrix σ)ᴴ * U =
      (((n : ℂ) ^ m)⁻¹) • (1 : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) := by
  simp_rw [show ∀ σ : Fin m → Equiv.Perm (Fin n),
      Uᴴ * blockwisePermMatrix σ * Matrix.single xStar xStar 1 * (blockwisePermMatrix σ)ᴴ * U =
        Uᴴ * (blockwisePermMatrix σ * Matrix.single xStar xStar 1 *
          (blockwisePermMatrix σ)ᴴ) * U from fun _ ↦ by simp only [Matrix.mul_assoc]]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc, ← mul_smul_comm,
    blockwisePermMatrix_twirl_single hn xStar, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
    ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU]

/-- On every diagonal matrix `Matrix.diagonal d`, the uniform blockwise permutation twirl agrees
identically with the first-moment Haar twirl `Matrix.haarTwirl (Matrix.diagonal d)`. -/
theorem blockwisePermMatrix_twirl_diagonal_eq_haarTwirl {m n : ℕ} (hn : 0 < n)
    (d : (Fin m → Fin n) → ℂ) :
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ)⁻¹ •
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        blockwisePermMatrix σ * Matrix.diagonal d * (blockwisePermMatrix σ)ᴴ =
      Matrix.haarTwirl (Matrix.diagonal d) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hdiag : Matrix.diagonal d = ∑ z : Fin m → Fin n, d z • Matrix.single z z 1 := by
    ext z w; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hzw : z = w; · subst hzw; simp
    rw [Matrix.diagonal_apply_ne _ hzw]
    exact (Finset.sum_eq_zero fun x _ ↦ by by_cases hxz : x = z <;> simp [hxz, hzw]).symm
  have hsum : (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ)⁻¹ •
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        blockwisePermMatrix σ * Matrix.diagonal d * (blockwisePermMatrix σ)ᴴ =
      ∑ z : Fin m → Fin n, d z • ((Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ)⁻¹ •
        ∑ σ : Fin m → Equiv.Perm (Fin n),
          blockwisePermMatrix σ * Matrix.single z z 1 * (blockwisePermMatrix σ)ᴴ) := by
    rw [hdiag]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.smul_sum, smul_comm]
  rw [hsum]; simp_rw [blockwisePermMatrix_twirl_single hn, smul_smul]
  rw [← Finset.sum_smul, Matrix.haarTwirl_eq_trace_smul_one, Matrix.trace_diagonal,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  simp [div_eq_mul_inv, Finset.sum_mul]

/-- Pure single-block permutation matrices fix `uniformQuditState n`. -/
theorem singlePermMatrix_toEuclideanLin_uniformQuditState {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Matrix.toEuclideanLin (singlePermMatrix τ) (uniformQuditState n) = uniformQuditState n := by
  ext i; change (singlePermMatrix τ *ᵥ (uniformQuditState n).ofLp) i = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (τ.symm i)]
  · simp
  · intro j _ hj; simp [show i ≠ τ j from fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])]
  · intro hi; exact (hi (Finset.mem_univ _)).elim

/-- On two-level blocks (`n = 2`), pure permutation matrices alone have cardinality at most $2 < 4$
and therefore do not form a full off-diagonal `Matrix.IsUnitaryOneDesign`. -/
theorem not_isUnitaryOneDesign_singlePermMatrix_two :
    ¬ Matrix.IsUnitaryOneDesign (Finset.univ.image (singlePermMatrix (n := 2))) := fun h ↦ by
  have hlow := Matrix.card_sq_le_card_of_isUnitaryOneDesign h
  have hup : (Finset.univ.image (singlePermMatrix (n := 2))).card ≤
      Fintype.card (Equiv.Perm (Fin 2)) := Finset.card_image_le
  rw [Fintype.card_fin 2] at hlow
  rw [show Fintype.card (Equiv.Perm (Fin 2)) = 2 by decide] at hup; omega

/-- Signed permutation matrix multiplying `singlePermMatrix τ` by diagonal $\pm 1$ signs `ε`. -/
def signedPermMatrix {n : ℕ} (ε : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  singlePermMatrix τ * Matrix.diagonal fun j ↦ if ε j then (-1 : ℂ) else 1

lemma signedPermMatrix_def {n : ℕ} (ε : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    signedPermMatrix ε τ =
      singlePermMatrix τ * Matrix.diagonal fun j ↦ if ε j then (-1 : ℂ) else 1 := rfl

private lemma signedPermMatrix_apply {n : ℕ} (ε : Fin n → Bool) (τ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    signedPermMatrix ε τ i j = if j = τ.symm i then (if ε j then -1 else 1) else 0 := by
  rw [signedPermMatrix_def, Matrix.mul_diagonal, singlePermMatrix_apply]
  have heq : (i = τ j) ↔ (j = τ.symm i) :=
    ⟨fun h ↦ by rw [h, Equiv.symm_apply_apply], fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  by_cases h : j = τ.symm i <;> simp [heq, h]

private lemma signedPermMatrix_mem_unitaryGroup {n : ℕ} (ε : Fin n → Bool)
    (τ : Equiv.Perm (Fin n)) : signedPermMatrix ε τ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  refine Submonoid.mul_mem _ (singlePermMatrix_mem_unitaryGroup τ) ?_
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hε : ε i <;> simp [hε]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma signedPermMatrix_injective {n : ℕ} :
    Function.Injective
      (fun p : (Fin n → Bool) × Equiv.Perm (Fin n) ↦ signedPermMatrix p.1 p.2) := by
  rintro ⟨ε₁, τ₁⟩ ⟨ε₂, τ₂⟩ h
  have hτ : τ₁ = τ₂ := by
    ext j; have heval := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M (τ₁ j) j) h
    simp only [signedPermMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte] at heval
    by_contra hne
    have hne' : j ≠ τ₂.symm (τ₁ j) := fun heq ↦
      hne (congrArg Fin.val (by simpa using (congrArg τ₂ heq).symm))
    simp only [hne', ↓reduceIte] at heval; cases hε : ε₁ j <;> norm_num [hε] at heval
  subst hτ; refine Prod.ext (funext fun j ↦ ?_) rfl; dsimp only
  have heval := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M (τ₁ j) j) h
  simp only [signedPermMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte] at heval
  cases h₁ : ε₁ j <;> cases h₂ : ε₂ j <;> first | rfl | norm_num [h₁, h₂] at heval

private lemma signedPermMatrix_conj_apply {n : ℕ} (ε : Fin n → Bool) (τ : Equiv.Perm (Fin n))
    (O : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) :
    (signedPermMatrix ε τ * O * (signedPermMatrix ε τ)ᴴ) i k =
      (if ε (τ.symm i) then (-1 : ℂ) else 1) * O (τ.symm i) (τ.symm k) *
        (if ε (τ.symm k) then -1 else 1) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signedPermMatrix_apply]
  rw [Finset.sum_eq_single (τ.symm k)]
  · rw [Finset.sum_eq_single (τ.symm i)]
    · by_cases hε : ε (τ.symm k) <;> simp [hε]
    · intro a _ ha; simp [ha]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  · intro b _ hb; simp [hb]
  · intro hk; exact (hk (Finset.mem_univ _)).elim

/-- Adjoining $\pm 1$ phase flips to single-block permutations yields an exact full
`Matrix.IsUnitaryOneDesign` on `Matrix (Fin n) (Fin n) ℂ` for every $0 < n$. -/
theorem isUnitaryOneDesign_signedPermMatrix {n : ℕ} (hn : 0 < n) :
    Matrix.IsUnitaryOneDesign
      (Finset.univ.image fun p : (Fin n → Bool) × Equiv.Perm (Fin n) ↦
        signedPermMatrix p.1 p.2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Matrix.isUnitaryOneDesign_iff_depolarizing]
  refine ⟨fun V hV ↦ by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hV
                        exact signedPermMatrix_mem_unitaryGroup p.1 p.2, fun O ↦ ?_⟩
  rw [Matrix.empiricalTwirl_def, Finset.card_image_of_injective _ signedPermMatrix_injective,
    Finset.sum_image (fun _ _ _ _ h ↦ signedPermMatrix_injective h), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  ext i k; simp only [Matrix.smul_apply, Matrix.sum_apply, signedPermMatrix_conj_apply, smul_eq_mul,
    Fintype.sum_prod_type_right]
  by_cases hik : i = k
  · subst hik
    have hε_sum : ∀ τ : Equiv.Perm (Fin n),
        ∑ ε : Fin n → Bool, (if ε (τ.symm i) then (-1 : ℂ) else 1) * O (τ.symm i) (τ.symm i) *
          (if ε (τ.symm i) then -1 else 1) = (2 : ℂ) ^ n * O (τ.symm i) (τ.symm i) := fun τ ↦ by
      simp_rw [show ∀ ε : Fin n → Bool,
        (if ε (τ.symm i) then (-1 : ℂ) else 1) * O (τ.symm i) (τ.symm i) *
          (if ε (τ.symm i) then -1 else 1) = O (τ.symm i) (τ.symm i) from
        fun ε ↦ by by_cases hε : ε (τ.symm i) <;> simp [hε]]; simp
    simp_rw [hε_sum, ← Finset.mul_sum]
    have hτ_const : ∀ j : Fin n, ∑ τ : Equiv.Perm (Fin n), O (τ.symm i) (τ.symm i) =
        ∑ τ : Equiv.Perm (Fin n), O (τ.symm j) (τ.symm j) := fun j ↦ by
      rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hsymm : (Equiv.swap i j * τ).symm i = τ.symm j := by
        rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      simp [hsymm]
    have hτ_tot : (n : ℂ) * ∑ τ : Equiv.Perm (Fin n), O (τ.symm i) (τ.symm i) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ) * O.trace := by
      have h1 : (n : ℂ) * ∑ τ : Equiv.Perm (Fin n), O (τ.symm i) (τ.symm i) =
          ∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n), O (τ.symm j) (τ.symm j) := by
        rw [← Finset.sum_congr rfl fun j _ ↦ hτ_const j]; simp
      rw [h1, Finset.sum_comm,
        Finset.sum_congr rfl fun τ _ ↦ (τ.symm.sum_comp fun a ↦ O a a : _ = O.trace)]
      simp
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2_ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
    have hperm_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two, Matrix.one_apply_eq, mul_one]
    field_simp [hn_ne, h2_ne, hperm_ne]; linear_combination hτ_tot
  · rw [Matrix.one_apply_ne hik, mul_zero]
    have hzero : ∀ τ : Equiv.Perm (Fin n), ∑ ε : Fin n → Bool,
        (if ε (τ.symm i) then (-1 : ℂ) else 1) * O (τ.symm i) (τ.symm k) *
          (if ε (τ.symm k) then -1 else 1) = 0 := fun τ ↦ by
      have hne_idx : τ.symm i ≠ τ.symm k := τ.symm.injective.ne hik
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        ⟨fun ε ↦ Function.update ε (τ.symm i) (!ε (τ.symm i)),
         fun ε ↦ Function.update ε (τ.symm i) (!ε (τ.symm i)),
         fun ε ↦ by ext a; by_cases ha : a = τ.symm i <;> simp [ha],
         fun ε ↦ by ext a; by_cases ha : a = τ.symm i <;> simp [ha]⟩
      set S := ∑ ε : Fin n → Bool,
        (if ε (τ.symm i) then (-1 : ℂ) else 1) * O (τ.symm i) (τ.symm k) *
          (if ε (τ.symm k) then -1 else 1)
      have hneg : S = -S := by
        dsimp only [S]; conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
        have hfi : flip ε (τ.symm i) = !ε (τ.symm i) :=
          Function.update_self (τ.symm i) (!ε (τ.symm i)) ε
        have hfk : flip ε (τ.symm k) = ε (τ.symm k) :=
          Function.update_of_ne hne_idx.symm (!ε (τ.symm i)) ε
        rw [hfi, hfk]; cases ε (τ.symm i) <;> cases ε (τ.symm k) <;> simp
      linear_combination (1 / 2 : ℂ) * hneg
    simp_rw [hzero]; simp

private def pureStateDensity {d : Type*} (φ : EuclideanSpace ℂ d) : Matrix d d ℂ :=
  Matrix.vecMulVec φ.ofLp (star φ.ofLp)

private lemma isDensityMatrix_pureStateDensity {d : Type*} [Fintype d]
    {φ : EuclideanSpace ℂ d} (hφ : IsNormalizedState φ) :
    (pureStateDensity φ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, ?_⟩
  · ext i j; simp [pureStateDensity, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [pureStateDensity, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply]
    have hfac : ∑ i : d, star (x i) * ∑ j : d, φ.ofLp i * star (φ.ofLp j) * x j =
        star (∑ j : d, star (φ.ofLp j) * x j) * (∑ j : d, star (φ.ofLp j) * x j) := by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [star_mul', star_star]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac]; exact star_mul_self_nonneg _
  · simp only [pureStateDensity, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum]
    simpa [bornProb_apply] using congrArg (Complex.ofReal : ℝ → ℂ) hφ.sum_bornProb_eq_one

private lemma isHermitian_conj_single {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (xStar : d) : (Mᴴ * Matrix.single xStar xStar 1 * M).IsHermitian := by
  have hsingle : (Matrix.single xStar xStar (1 : ℂ))ᴴ = Matrix.single xStar xStar 1 := by
    ext i j; by_cases hi : xStar = i <;> by_cases hj : xStar = j <;>
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, hi, hj]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hsingle, Matrix.mul_assoc]

private lemma trace_pureStateDensity_mul_conj_single {d : Type*} [Fintype d] [DecidableEq d]
    (φ : EuclideanSpace ℂ d) (M : Matrix d d ℂ) (xStar : d) :
    (pureStateDensity φ * (Mᴴ * Matrix.single xStar xStar 1 * M)).trace =
      ((‖(M *ᵥ φ.ofLp) xStar‖ ^ 2 : ℝ) : ℂ) := by
  have hentry : ∀ j i : d,
      (Mᴴ * Matrix.single xStar xStar (1 : ℂ) * M) j i = star (M xStar j) * M xStar i := by
    intro j i; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single xStar]
    · rw [Finset.sum_eq_single xStar]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    · intro b _ hb; rw [Finset.sum_eq_zero (fun a _ ↦ by simp [hb.symm]), zero_mul]
    · intro hx; exact (hx (Finset.mem_univ _)).elim
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateDensity,
    Matrix.vecMulVec_apply, Pi.star_apply, hentry]
  have hfac : ∑ i : d, ∑ j : d, φ.ofLp i * star (φ.ofLp j) * (star (M xStar j) * M xStar i) =
      ((M *ᵥ φ.ofLp) xStar) * star ((M *ᵥ φ.ofLp) xStar) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma re_inv_natCast_pow (m n : ℕ) : (((n : ℂ) ^ m)⁻¹).re = ((n : ℝ) ^ m)⁻¹ := by
  rw [show (((n : ℂ) ^ m)⁻¹) = ((((n : ℝ) ^ m)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

private def twirlProjOp {m n : ℕ} (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ :=
  Uᴴ * blockwisePermMatrix σ * Matrix.single xStar xStar 1 * (blockwisePermMatrix σ)ᴴ * U

private lemma twirlProjOp_eq_conj {m n : ℕ} (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) :
    (((blockwisePermMatrix σ)ᴴ * U)ᴴ * Matrix.single xStar xStar 1 *
      ((blockwisePermMatrix σ)ᴴ * U)) = twirlProjOp U xStar σ := by
  simp [twirlProjOp, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma re_trace_pureStateDensity_mul_twirlProjOp {m n : ℕ}
    (φ : EuclideanSpace ℂ (Fin m → Fin n)) (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) :
    ((pureStateDensity φ * twirlProjOp U xStar σ).trace).re =
      ‖(((blockwisePermMatrix σ)ᴴ * U) *ᵥ φ.ofLp) xStar‖ ^ 2 := by
  rw [← twirlProjOp_eq_conj, trace_pureStateDensity_mul_conj_single, Complex.ofReal_re]

/-- Scalar overlap identity for the blockwise permutation twirl: the uniform average of
$|\langle x^\star \mid \mathsf{P}_\sigma^\dagger U \mid \phi \rangle|^2$ equals $n^{-m}$. -/
theorem blockwisePermMatrix_twirl_overlap_eq {m n : ℕ} (hn : 0 < n)
    {U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ) (xStar : Fin m → Fin n)
    {φ : EuclideanSpace ℂ (Fin m → Fin n)} (hφ : IsNormalizedState φ) :
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        ‖(((blockwisePermMatrix σ)ᴴ * U) *ᵥ φ.ofLp) xStar‖ ^ 2 = ((n : ℝ) ^ m)⁻¹ := by
  simp_rw [← re_trace_pureStateDensity_mul_twirlProjOp φ U xStar]
  have hmean := re_trace_mul_meanOperator Finset.univ (twirlProjOp U xStar) (pureStateDensity φ)
  rw [Finset.card_univ] at hmean
  rw [← hmean, meanOperator_def, Finset.card_univ]
  change ((pureStateDensity φ * ((Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℂ)⁻¹ •
    ∑ σ, Uᴴ * blockwisePermMatrix σ * Matrix.single xStar xStar 1 *
      (blockwisePermMatrix σ)ᴴ * U)).trace).re = _
  rw [blockwisePermMatrix_twirl_conj_single hn hU, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, (isDensityMatrix_pureStateDensity hφ).trace, smul_eq_mul, mul_one,
    re_inv_natCast_pow]

private lemma exists_le_twirledOverlap_of_mem_unitaryGroup {m n : ℕ} (hn : 0 < n)
    {U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m → Fin n) ℂ) (xStar : Fin m → Fin n) :
    ∃ σStar : Fin m → Equiv.Perm (Fin n), ((n : ℝ) ^ m)⁻¹ ≤
      ‖(((blockwisePermMatrix σStar)ᴴ * U) *ᵥ (uniformBlockState m n).ofLp) xStar‖ ^ 2 := by
  let ρ := pureStateDensity (uniformBlockState m n)
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_pureStateDensity (isNormalizedState_uniformBlockState hn)
  obtain ⟨σStar, _, _, _, hle⟩ := exists_le_re_trace_mul_of_isDensityMatrix Finset.univ_nonempty
    (fun σ _ ↦ twirlProjOp_eq_conj U xStar σ ▸ isHermitian_conj_single _ xStar) hρ
  refine ⟨σStar, ?_⟩
  rw [re_trace_pureStateDensity_mul_twirlProjOp] at hle
  rwa [meanOperator_def, Finset.card_univ, show (∑ t, twirlProjOp U xStar t) =
    ∑ σ, Uᴴ * blockwisePermMatrix σ * Matrix.single xStar xStar 1 *
      (blockwisePermMatrix σ)ᴴ * U from rfl, blockwisePermMatrix_twirl_conj_single hn hU xStar,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ.trace, smul_eq_mul, mul_one,
    re_inv_natCast_pow] at hle

/-- Single-layer blockwise-twirled CE-QAOA target overlap. -/
def twirledCEQAOAOverlap {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  ‖(((blockwisePermMatrix σ)ᴴ * encodedCEQAOALayer C γ β) *ᵥ
    (uniformBlockState m n).ofLp) xStar‖ ^ 2

lemma twirledCEQAOAOverlap_def {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) :
    twirledCEQAOAOverlap C γ β xStar σ =
      ‖(((blockwisePermMatrix σ)ᴴ * encodedCEQAOALayer C γ β) *ᵥ
        (uniformBlockState m n).ofLp) xStar‖ ^ 2 := rfl

/-- Multi-layer depth-$p$ blockwise-twirled CE-QAOA target overlap. -/
def twirledCEQAOADepthOverlap {m n p : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : Fin p → ℝ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  ‖(((blockwisePermMatrix σ)ᴴ * encodedCEQAOAMatrix C γ β) *ᵥ
    (uniformBlockState m n).ofLp) xStar‖ ^ 2

lemma twirledCEQAOADepthOverlap_def {m n p : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : Fin p → ℝ)
    (xStar : Fin m → Fin n) (σ : Fin m → Equiv.Perm (Fin n)) :
    twirledCEQAOADepthOverlap C γ β xStar σ =
      ‖(((blockwisePermMatrix σ)ᴴ * encodedCEQAOAMatrix C γ β) *ᵥ
        (uniformBlockState m n).ofLp) xStar‖ ^ 2 := rfl

/-- Native (untwirled, $\sigma = 1$) single-layer CE-QAOA target overlap. -/
def nativeCEQAOAOverlap {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ)
    (xStar : Fin m → Fin n) : ℝ := twirledCEQAOAOverlap C γ β xStar 1

lemma nativeCEQAOAOverlap_def {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ)
    (xStar : Fin m → Fin n) :
    nativeCEQAOAOverlap C γ β xStar = twirledCEQAOAOverlap C γ β xStar 1 := rfl
@[simp] theorem nativeCEQAOAOverlap_eq_norm_sq {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ β : ℝ)
    (xStar : Fin m → Fin n) : nativeCEQAOAOverlap C γ β xStar =
      ‖(encodedCEQAOALayer C γ β *ᵥ (uniformBlockState m n).ofLp) xStar‖ ^ 2 := by
  simp [nativeCEQAOAOverlap_def, twirledCEQAOAOverlap_def]

/-- Uniform average of `twirledCEQAOAOverlap` over $S_n^{\times m}$ equals the $n^{-m}$ baseline. -/
theorem mean_twirledCEQAOAOverlap {m n : ℕ} (hn : 0 < n) (C : (Fin m → Fin n) → ℝ)
    (γ β : ℝ) (xStar : Fin m → Fin n) :
    (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Fin m → Equiv.Perm (Fin n), twirledCEQAOAOverlap C γ β xStar σ = ((n : ℝ) ^ m)⁻¹ :=
  blockwisePermMatrix_twirl_overlap_eq hn (encodedCEQAOALayer_mem_unitaryGroup C γ β) xStar
    (isNormalizedState_uniformBlockState hn)

/-- Existence of a uniform overlap lower bound via blockwise permutations: for any $0 < n$, cost
$C$, angles $(\gamma, \beta)$, and $x^\star$, some $\sigma^\star$ achieves overlap $\ge n^{-m}$. -/
theorem exists_le_twirledCEQAOAOverlap {m n : ℕ} (hn : 0 < n) (C : (Fin m → Fin n) → ℝ)
    (γ β : ℝ) (xStar : Fin m → Fin n) :
    ∃ σStar : Fin m → Equiv.Perm (Fin n),
      ((n : ℝ) ^ m)⁻¹ ≤ twirledCEQAOAOverlap C γ β xStar σStar :=
  exists_le_twirledOverlap_of_mem_unitaryGroup hn (encodedCEQAOALayer_mem_unitaryGroup C γ β) xStar

/-- Depth-$p$ blockwise-permutation overlap lower bound on `encodedCEQAOAMatrix C γ β`. -/
theorem exists_le_twirledCEQAOADepthOverlap {m n p : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (γ β : Fin p → ℝ) (xStar : Fin m → Fin n) :
    ∃ σStar : Fin m → Equiv.Perm (Fin n),
      ((n : ℝ) ^ m)⁻¹ ≤ twirledCEQAOADepthOverlap C γ β xStar σStar :=
  exists_le_twirledOverlap_of_mem_unitaryGroup hn (encodedCEQAOAMatrix_mem_unitaryGroup C γ β) xStar

/-- Global feasible-optimum predicate: `xStar ∈ K.feasibleSet` minimizing `K.obj`. -/
def CEQAOAKernel.IsFeasibleOptimum {m n : ℕ} (K : CEQAOAKernel m n)
    (xStar : Fin m → Fin n) : Prop :=
  xStar ∈ K.feasibleSet ∧ ∀ z ∈ K.feasibleSet, K.obj xStar ≤ K.obj z

@[simp] lemma CEQAOAKernel.isFeasibleOptimum_iff {m n : ℕ} (K : CEQAOAKernel m n)
    (xStar : Fin m → Fin n) : K.IsFeasibleOptimum xStar ↔
      xStar ∈ K.feasibleSet ∧ ∀ z ∈ K.feasibleSet, K.obj xStar ≤ K.obj z := Iff.rfl
lemma CEQAOAKernel.IsFeasibleOptimum.mem_feasibleSet {m n : ℕ} {K : CEQAOAKernel m n}
    {xStar : Fin m → Fin n} (h : K.IsFeasibleOptimum xStar) : xStar ∈ K.feasibleSet := h.1
lemma CEQAOAKernel.IsFeasibleOptimum.cost_eq_obj {m n : ℕ} {K : CEQAOAKernel m n}
    {xStar : Fin m → Fin n} (h : K.IsFeasibleOptimum xStar) : K.cost xStar = K.obj xStar := by
  rw [CEQAOAKernel.cost_apply, (K.mem_feasibleSet_iff xStar).mp h.1, zero_add]
theorem CEQAOAKernel.exists_isFeasibleOptimum {m n : ℕ} (K : CEQAOAKernel m n)
    (hfeas : K.feasibleSet.Nonempty) : ∃ xStar : Fin m → Fin n, K.IsFeasibleOptimum xStar :=
  K.feasibleSet.exists_min_image K.obj hfeas

/-- Feasible-optimum specialization on `coarseAngleGrid n`: for every grid pair $(\gamma, \beta)$
and feasible optimal $x^\star$, some blockwise permutation achieves overlap at least $n^{-m}$. -/
theorem forall_coarseAngleGrid_exists_le_twirledCEQAOAOverlap {m n : ℕ} (hn : 0 < n)
    (K : CEQAOAKernel m n) :
    ∀ γ ∈ coarseAngleGrid n, ∀ β ∈ coarseAngleGrid n,
      ∀ xStar : Fin m → Fin n, K.IsFeasibleOptimum xStar →
        ∃ σStar : Fin m → Equiv.Perm (Fin n),
          ((n : ℝ) ^ m)⁻¹ ≤ twirledCEQAOAOverlap K.cost γ β xStar σStar :=
  fun γ _ β _ xStar _ ↦ exists_le_twirledCEQAOAOverlap hn K.cost γ β xStar

/-- Whenever `K.feasibleSet` is nonempty and $0 < n$, `K` admits a global feasible optimum $x^\star$
achieving twirled overlap at least $n^{-m}$ at every pair of coarse grid angles. -/
theorem exists_feasibleOptimum_grid_twirledCEQAOAOverlap {m n : ℕ} (hn : 0 < n)
    (K : CEQAOAKernel m n) (hfeas : K.feasibleSet.Nonempty) :
    ∃ xStar : Fin m → Fin n, K.IsFeasibleOptimum xStar ∧
      ∀ γ ∈ coarseAngleGrid n, ∀ β ∈ coarseAngleGrid n,
        ∃ σStar : Fin m → Equiv.Perm (Fin n),
          ((n : ℝ) ^ m)⁻¹ ≤ twirledCEQAOAOverlap K.cost γ β xStar σStar := by
  obtain ⟨xStar, hx⟩ := K.exists_isFeasibleOptimum hfeas
  exact ⟨xStar, hx, fun γ hγ β hβ ↦
    forall_coarseAngleGrid_exists_le_twirledCEQAOAOverlap hn K γ hγ β hβ xStar hx⟩

/-- Intended-domain inhabitation on `permConstraintKernel n obj`: for every $0 < n$, a global
feasible optimum exists and attains the $n^{-n}$ twirled overlap bound on `coarseAngleGrid n`. -/
theorem exists_feasibleOptimum_permConstraintKernel {n : ℕ} (hn : 0 < n)
    (obj : (Fin n → Fin n) → ℝ) :
    ∃ xStar : Fin n → Fin n, (permConstraintKernel n obj).IsFeasibleOptimum xStar ∧
      ∀ γ ∈ coarseAngleGrid n, ∀ β ∈ coarseAngleGrid n,
        ∃ σStar : Fin n → Equiv.Perm (Fin n), ((n : ℝ) ^ n)⁻¹ ≤
          twirledCEQAOAOverlap (permConstraintKernel n obj).cost γ β xStar σStar :=
  exists_feasibleOptimum_grid_twirledCEQAOAOverlap hn (permConstraintKernel n obj)
    ⟨id, (mem_feasibleSet_permConstraintKernel_iff obj id).mpr Function.bijective_id⟩

/-- Miss-probability upper bound $(1 - p_\star)^S \le e^{-p_\star S}$ for $p_\star \le 1$. -/
theorem one_sub_pow_le_exp_neg_mul {pStar : ℝ} (hp₁ : pStar ≤ 1) (S : ℕ) :
    (1 - pStar) ^ S ≤ Real.exp (-pStar * S) := by
  have h1 : 1 - pStar ≤ Real.exp (-pStar) := by linarith [Real.add_one_le_exp (-pStar)]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hp₁) h1 S).trans_eq
    (by rw [← Real.exp_nat_mul, mul_comm])

/-- Shot-complexity sufficiency: if $0 < p_\star \le 1$, $0 < \delta$, and
$\ln(1 / \delta) / p_\star \le S$, then $1 - \delta \le 1 - (1 - p_\star)^S$. -/
theorem one_sub_delta_le_one_sub_pow_of_log_div_le {pStar δ : ℝ} {S : ℕ}
    (hp₀ : 0 < pStar) (hp₁ : pStar ≤ 1) (hδ₀ : 0 < δ)
    (hS : Real.log (1 / δ) / pStar ≤ (S : ℝ)) : 1 - δ ≤ 1 - (1 - pStar) ^ S := by
  have hlog : -pStar * (S : ℝ) ≤ Real.log δ := by
    have hmul := (div_le_iff₀ hp₀).mp hS; rw [one_div, Real.log_inv] at hmul; linarith
  have hexp : Real.exp (-pStar * (S : ℝ)) ≤ δ :=
    (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hδ₀)
  linarith [one_sub_pow_le_exp_neg_mul hp₁ S]

/-- Heavy-output $c$-fold shot reduction: when $p_\star = c / n^m$ with $1 < c$, the continuous
shot threshold shrinks strictly by a factor of $c$ relative to $n^m \ln(1 / \delta)$. -/
theorem heavy_output_shot_reduction {m n : ℕ} {c δ : ℝ} (hn : 0 < n) (hc : 1 < c)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Real.log (1 / δ) / (c / (n : ℝ) ^ m) = ((n : ℝ) ^ m * Real.log (1 / δ)) / c ∧
      Real.log (1 / δ) / (c / (n : ℝ) ^ m) < (n : ℝ) ^ m * Real.log (1 / δ) := by
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hnm : 0 < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hn) m
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ₀ hδ₁)
  have heq : Real.log (1 / δ) / (c / (n : ℝ) ^ m) = ((n : ℝ) ^ m * Real.log (1 / δ)) / c := by
    field_simp [hc₀.ne', hnm.ne']
  exact ⟨heq, heq.symm ▸ div_lt_self (mul_pos hnm hlog) hc⟩

/-- Polynomial shot sufficiency under heavy outputs: if $n^{-k} \le p_\star \le 1$ and
$n^k \ln(1 / \delta) \le S$ for $0 < \delta \le 1$, then $1 - \delta \le 1 - (1 - p_\star)^S$. -/
private theorem poly_shot_bound_of_inv_pow_le {n k S : ℕ} {pStar δ : ℝ} (hn : 0 < n)
    (hp₁ : pStar ≤ 1) (hpk : ((n : ℝ) ^ k)⁻¹ ≤ pStar) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hS : (n : ℝ) ^ k * Real.log (1 / δ) ≤ (S : ℝ)) : 1 - δ ≤ 1 - (1 - pStar) ^ S := by
  have hnk_pos : 0 < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
  have hp₀ : 0 < pStar := (inv_pos.mpr hnk_pos).trans_le hpk
  have hdiv : Real.log (1 / δ) / pStar ≤ (n : ℝ) ^ k * Real.log (1 / δ) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hnk_pos hp₀).mp hpk)
      (Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁))
  exact one_sub_delta_le_one_sub_pow_of_log_div_le hp₀ hp₁ hδ₀ (hdiv.trans hS)

/-- Every native single-layer CE-QAOA target probability satisfies `nativeCEQAOAOverlap ≤ 1`. -/
theorem nativeCEQAOAOverlap_le_one {m n : ℕ} (hn : 0 < n) (C : (Fin m → Fin n) → ℝ)
    (γ β : ℝ) (xStar : Fin m → Fin n) :
    nativeCEQAOAOverlap C γ β xStar ≤ 1 := by
  have hmat : encodedCEQAOAMatrix C ![γ] ![β] = encodedCEQAOALayer C γ β := by
    rw [encodedCEQAOAMatrix_succ, encodedCEQAOAMatrix_zero, mul_one]; rfl
  have hnorm : IsNormalizedState
      (Matrix.toEuclideanLin (encodedCEQAOALayer C γ β) (uniformBlockState m n)) := by
    rw [← hmat]; exact isNormalizedState_encodedCEQAOAState hn C ![γ] ![β]
  rw [nativeCEQAOAOverlap_eq_norm_sq]
  simpa [bornProb_apply] using hnorm.bornProb_le_one xStar

/-- **Corollary `\ref{cor:shots}` (exact shot complexity for `nativeCEQAOAOverlap`)**:
when `p_\star = nativeCEQAOAOverlap C γ β xStar > 0`, drawing at least
$\ln(1 / \delta) / p_\star$ shots guarantees hitting $x^\star$ with probability $\ge 1 - \delta$. -/
theorem nativeCEQAOA_shot_bound_of_log_div_le {m n S : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (γ β : ℝ) (xStar : Fin m → Fin n) {δ : ℝ}
    (hp₀ : 0 < nativeCEQAOAOverlap C γ β xStar) (hδ₀ : 0 < δ)
    (hS : Real.log (1 / δ) / nativeCEQAOAOverlap C γ β xStar ≤ (S : ℝ)) :
    1 - δ ≤ 1 - (1 - nativeCEQAOAOverlap C γ β xStar) ^ S :=
  one_sub_delta_le_one_sub_pow_of_log_div_le hp₀ (nativeCEQAOAOverlap_le_one hn C γ β xStar)
    hδ₀ hS

/-- **Corollary `\ref{cor:shots}` (polynomial shot bound from $n^{-k} \le p_\star$)**: whenever
$n^{-k} \le \mathrm{nativeCEQAOAOverlap}\,C\,\gamma\,\beta\,x^\star$ and
$0 < \delta \le 1$, $S \ge n^k \ln(1 / \delta)$ shots suffice for recovery probability
at least $1 - \delta$. -/
theorem nativeCEQAOA_shot_bound_of_inv_pow_le {m n k S : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (γ β : ℝ) (xStar : Fin m → Fin n) {δ : ℝ}
    (hpk : ((n : ℝ) ^ k)⁻¹ ≤ nativeCEQAOAOverlap C γ β xStar) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hS : (n : ℝ) ^ k * Real.log (1 / δ) ≤ (S : ℝ)) :
    1 - δ ≤ 1 - (1 - nativeCEQAOAOverlap C γ β xStar) ^ S :=
  poly_shot_bound_of_inv_pow_le hn (nativeCEQAOAOverlap_le_one hn C γ β xStar) hpk hδ₀ hδ₁ hS

end OneDesignTwirl

/-! ### 2. Classical competitiveness Models A and B -/

section ClassicalCompetitiveness

/-- Single-trial feasibility hit probability under uniform sampling on `Fin m → Fin n`. -/
def uniformBlockHitProb {m n : ℕ} (F : Finset (Fin m → Fin n)) : ℝ :=
  ∑ _z ∈ F, (Fintype.card (Fin m → Fin n) : ℝ)⁻¹
@[simp] theorem uniformBlockHitProb_eq {m n : ℕ} (F : Finset (Fin m → Fin n)) :
    uniformBlockHitProb F = (F.card : ℝ) / (n : ℝ) ^ m := by
  simp [uniformBlockHitProb, div_eq_mul_inv]

/-- Expected i.i.d. Bernoulli($p$) trials until first hit, $\sum_{t=0}^\infty (1 - p)^t$. -/
def iidExpectedTrials (p : ℝ) : ℝ := ∑' t : ℕ, (1 - p) ^ t
lemma iidExpectedTrials_def (p : ℝ) : iidExpectedTrials p = ∑' t : ℕ, (1 - p) ^ t := rfl
@[simp] theorem iidExpectedTrials_eq_inv {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    iidExpectedTrials p = p⁻¹ := by
  rw [iidExpectedTrials_def, tsum_geometric_of_lt_one (sub_nonneg.mpr hp₁) (by linarith),
    sub_sub_cancel]

/-- Total Born-rule mass on `F` after applying `U` and `blockwisePermMatrix σ` to `φ`. -/
def twirledFeasibleHitProb {m n : ℕ} (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
    (φ : EuclideanSpace ℂ (Fin m → Fin n)) (F : Finset (Fin m → Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) : ℝ :=
  ∑ x ∈ F, ‖(((blockwisePermMatrix σ)ᴴ * U) *ᵥ φ.ofLp) x‖ ^ 2
lemma twirledFeasibleHitProb_def {m n : ℕ} (U : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)
    (φ : EuclideanSpace ℂ (Fin m → Fin n)) (F : Finset (Fin m → Fin n))
    (σ : Fin m → Equiv.Perm (Fin n)) : twirledFeasibleHitProb U φ F σ =
      ∑ x ∈ F, ‖(((blockwisePermMatrix σ)ᴴ * U) *ᵥ φ.ofLp) x‖ ^ 2 := rfl

/-- Model A structured-domain baseline: uniform sampling on `Fin m → Fin n` and blockwise-twirled
CE-QAOA both achieve hit probability $|F| / n^m$ and expected trial count $n^m / |F|$. -/
theorem modelA_uniform_and_twirled_baseline {m n p : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (γ β : Fin p → ℝ) {F : Finset (Fin m → Fin n)} (hF : F.Nonempty) :
    let U := encodedCEQAOAMatrix C γ β
    let φ := uniformBlockState m n
    let qMean := (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Fin m → Equiv.Perm (Fin n), twirledFeasibleHitProb U φ F σ
    uniformBlockHitProb F = (F.card : ℝ) / (n : ℝ) ^ m ∧
      iidExpectedTrials (uniformBlockHitProb F) = (n : ℝ) ^ m / (F.card : ℝ) ∧
      qMean = (F.card : ℝ) / (n : ℝ) ^ m ∧
      iidExpectedTrials qMean = (n : ℝ) ^ m / (F.card : ℝ) := by
  intro U φ qMean
  have hnm_pos : 0 < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hn) m
  have hp₀ : 0 < (F.card : ℝ) / (n : ℝ) ^ m := div_pos (Nat.cast_pos.mpr hF.card_pos) hnm_pos
  have hp₁ : (F.card : ℝ) / (n : ℝ) ^ m ≤ 1 :=
    (div_le_one hnm_pos).mpr (by exact_mod_cast (show F.card ≤ n ^ m by simpa using F.card_le_univ))
  have hq : qMean = (F.card : ℝ) / (n : ℝ) ^ m := by
    simp only [qMean, twirledFeasibleHitProb_def]; rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ ↦ blockwisePermMatrix_twirl_overlap_eq hn
      (encodedCEQAOAMatrix_mem_unitaryGroup C γ β) x (isNormalizedState_uniformBlockState hn),
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact ⟨uniformBlockHitProb_eq F,
    by rw [uniformBlockHitProb_eq, iidExpectedTrials_eq_inv hp₀ hp₁, inv_div], hq,
    by rw [hq, iidExpectedTrials_eq_inv hp₀ hp₁, inv_div]⟩

/-- Number of 1-indexed sequential membership queries until permutation `π` first hits `F`
(returning `M + 1` if `F = ∅`). -/
def firstHitQueries {M : ℕ} (π : Equiv.Perm (Fin M)) (F : Finset (Fin M)) : ℕ :=
  if h : (Finset.univ.filter fun k : Fin M ↦ π k ∈ F).Nonempty then
    ((Finset.univ.filter fun k : Fin M ↦ π k ∈ F).min' h).val + 1
  else M + 1

private lemma firstHitQueries_eq_one_add_card_prefix_miss {M : ℕ} (π : Equiv.Perm (Fin M))
    {F : Finset (Fin M)} (hF : F.Nonempty) : firstHitQueries π F =
      1 + (Finset.univ.filter fun t : Fin M ↦ ∀ j : Fin M, j ≤ t → π j ∉ F).card := by
  obtain ⟨x₀, hx₀⟩ := hF
  have hne : (Finset.univ.filter fun k : Fin M ↦ π k ∈ F).Nonempty :=
    ⟨π.symm x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx₀⟩⟩
  simp only [firstHitQueries, hne, ↓reduceDIte]
  set k₀ := (Finset.univ.filter fun k : Fin M ↦ π k ∈ F).min' hne
  have hk₀_mem : π k₀ ∈ F := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hfilt : (Finset.univ.filter fun t : Fin M ↦ ∀ j : Fin M, j ≤ t → π j ∉ F) =
      Finset.univ.filter (· < k₀) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ lt_of_not_ge fun hle ↦ ht k₀ hle hk₀_mem, fun ht j hjt hjF ↦
      (lt_irrefl k₀ ((Finset.min'_le _ j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjF⟩)).trans_lt (lt_of_le_of_lt hjt ht))).elim⟩
  rw [hfilt, add_comm]; congr 1; symm; rw [← Finset.card_range k₀.val]
  exact Finset.card_bij (fun t _ ↦ t.val)
    (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans k₀.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)

/-- Exact hockey-stick minimax expectation over all $S$-subsets of `Fin M`: for $1 \le S \le M$
and any order $\pi$, the uniform average of `firstHitQueries π F` equals $(M + 1) / (S + 1)$. -/
theorem mean_firstHitQueries_powersetCard {M S : ℕ} (hS₁ : 1 ≤ S) (hSM : S ≤ M)
    (π : Equiv.Perm (Fin M)) :
    ((Nat.choose M S : ℝ)⁻¹) *
      ∑ F ∈ (Finset.univ : Finset (Fin M)).powersetCard S, (firstHitQueries π F : ℝ) =
      ((M : ℝ) + 1) / ((S : ℝ) + 1) := by
  have hsum_nat : ∑ F ∈ (Finset.univ : Finset (Fin M)).powersetCard S, firstHitQueries π F =
      Nat.choose (M + 1) (S + 1) := by
    have hcongr : ∀ F ∈ (Finset.univ : Finset (Fin M)).powersetCard S, firstHitQueries π F =
        1 + ∑ t : Fin M, if (∀ j : Fin M, j ≤ t → π j ∉ F) then 1 else 0 := fun F hF ↦ by
      rw [firstHitQueries_eq_one_add_card_prefix_miss π
        (Finset.card_pos.mp ((Finset.mem_powersetCard.mp hF).2 ▸ hS₁)),
        Finset.sum_boole, Nat.cast_id]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Finset.sum_comm]
    have htail : ∀ t : Fin M, (∑ F ∈ (Finset.univ : Finset (Fin M)).powersetCard S,
        if (∀ j : Fin M, j ≤ t → π j ∉ F) then 1 else 0) = Nat.choose (M - 1 - t.val) S :=
      fun t ↦ by
        rw [Finset.sum_boole, Nat.cast_id]
        let rem : Finset (Fin M) := (Finset.univ.filter fun j : Fin M ↦ t < j).image π
        have hbij : ((Finset.univ : Finset (Fin M)).powersetCard S).filter
            (fun F ↦ ∀ j : Fin M, j ≤ t → π j ∉ F) = rem.powersetCard S := by
          ext F; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and]
          refine ⟨fun ⟨hcard, hmiss⟩ ↦ ⟨fun x hx ↦ Finset.mem_image.mpr ⟨π.symm x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_of_not_ge fun hle ↦ hmiss (π.symm x) hle (by simpa using hx)⟩, by simp⟩, hcard⟩,
            fun ⟨hsub, hcard⟩ ↦ ⟨hcard, fun j hjt hjF ↦ ?_⟩⟩
          obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (hsub hjF)
          exact (not_lt_of_ge hjt (π.injective heq ▸ (Finset.mem_filter.mp hk).2)).elim
        have hrem_card : rem.card = M - 1 - t.val := by
          rw [Finset.card_image_of_injective _ π.injective, ← Finset.card_range (M - 1 - t.val)]
          exact Finset.card_bij (fun j _ ↦ j.val - (t.val + 1))
            (fun j hj ↦ by have hlt : t.val < j.val := (Finset.mem_filter.mp hj).2
                           exact Finset.mem_range.mpr (by omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have h₁ : t.val < j₁.val := (Finset.mem_filter.mp hj₁).2
              have h₂ : t.val < j₂.val := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega))
            (fun i hi ↦ by
              have hi' : i < M - 1 - t.val := Finset.mem_range.mp hi
              exact ⟨⟨t.val + 1 + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by change t.val < t.val + 1 + i; omega⟩, Nat.add_sub_cancel_left (t.val + 1) i⟩)
        rw [hbij, Finset.card_powersetCard, hrem_card]
    simp_rw [htail]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Nat.choose (M - 1 - i) S) M,
      Finset.sum_range_reflect (fun r ↦ Nat.choose r S) M, add_comm (Nat.choose M S),
      ← Finset.sum_range_succ, show M + 1 = S + (M - S + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (fun x hx ↦ Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)), zero_add,
      Finset.sum_congr rfl (fun x (_ : x ∈ Finset.range (M - S + 1)) ↦ by rw [add_comm S x]),
      Nat.sum_range_add_choose]
    congr 1; omega
  have hident : ((M : ℝ) + 1) * (Nat.choose M S : ℝ) =
      (Nat.choose (M + 1) (S + 1) : ℝ) * ((S : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M S
  have hc_ne : (Nat.choose M S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hSM).ne'
  rw [← Nat.cast_sum, hsum_nat, eq_div_iff (by positivity : ((S : ℝ) + 1) ≠ 0), mul_assoc, ← hident]
  field_simp [hc_ne]

/-- Model B raw-bitstring specialization to $M = 2^{n^2}$: every deterministic query order requires
$(2^{n^2} + 1) / (S + 1)$ expected feasibility queries over a random $S$-subset. -/
theorem modelB_raw_bitstring_expected_queries {n S : ℕ} (hS₁ : 1 ≤ S)
    (hSM : S ≤ 2 ^ (n ^ 2)) (π : Equiv.Perm (Fin (2 ^ (n ^ 2)))) :
    ((Nat.choose (2 ^ (n ^ 2)) S : ℝ)⁻¹) *
      ∑ F ∈ (Finset.univ : Finset (Fin (2 ^ (n ^ 2)))).powersetCard S,
        (firstHitQueries π F : ℝ) = ((2 : ℝ) ^ (n ^ 2) + 1) / ((S : ℝ) + 1) := by
  simpa using mean_firstHitQueries_powersetCard hS₁ hSM π

/-- Super-exponential separation between the Model B raw-bitstring scale $2^{n^2} / S$ and the
encoded permutation-manifold CE-QAOA scale $n^n / S$ for $n > 0$ and $S > 0$. -/
theorem modelB_to_quantum_trial_ratio {n S : ℕ} (hn : 0 < n) (hS : 0 < S) :
    ((2 : ℝ) ^ (n ^ 2) / (S : ℝ)) / ((n : ℝ) ^ n / (S : ℝ)) = ((2 : ℝ) ^ n / (n : ℝ)) ^ n ∧
      ((2 : ℝ) ^ n / (n : ℝ)) ^ n =
        Real.exp ((n : ℝ) * ((n : ℝ) * Real.log 2 - Real.log n)) := by
  refine ⟨by rw [div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hS.ne'), sq, pow_mul, div_pow], ?_⟩
  rw [show (2 : ℝ) ^ n / (n : ℝ) = Real.exp ((n : ℝ) * Real.log 2 - Real.log n) by
    rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr hn), Real.exp_nat_mul, Real.exp_log two_pos],
    ← Real.exp_nat_mul]

end ClassicalCompetitiveness

/-! ### 3. PHQC solver and sample complexity -/

section PHQCSolver

/-- Exact zero-hit probability across $S$ i.i.d. samples from any discrete distribution `w` with
$\sum_a w(a) = 1$: the probability that no sample falls in `Opt` equals $(1 - p_{\min})^S$. -/
theorem prob_forall_not_mem_eq_one_sub_pow {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw₁ : ∑ a : α, w a = 1) (Opt : Finset α) (S : ℕ) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin S → α ↦ ∀ i, ω i ∉ Opt), ∏ i : Fin S, w (ω i)) =
      (1 - ∑ a ∈ Opt, w a) ^ S := by
  have hset : Finset.univ.filter (fun ω : Fin S → α ↦ ∀ i, ω i ∉ Opt) =
      Fintype.piFinset (fun _ : Fin S ↦ Finset.univ.filter (· ∉ Opt)) := by
    ext ω; simp [Fintype.mem_piFinset]
  have hcomp : ∑ a ∈ Finset.univ.filter (· ∉ Opt), w a = 1 - ∑ a ∈ Opt, w a := by
    have hadd := Finset.sum_filter_not_add_sum_filter (Finset.univ : Finset α) (· ∈ Opt) w
    rw [show Finset.univ.filter (· ∈ Opt) = Opt by ext a; simp, hw₁] at hadd; linarith
  rw [hset, ← Finset.prod_univ_sum (fun _ : Fin S ↦ Finset.univ.filter (· ∉ Opt)) fun _ a ↦ w a,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcomp]

/-- Exponential zero-hit tail bound $\Pr[N_\star = 0] = (1 - p_{\min})^S \le e^{-p_{\min} S}$ for
$S$ i.i.d. samples from any discrete probability distribution `w`. -/
theorem prob_forall_not_mem_le_exp_neg {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : ProbabilityTheory.IsProbDist w) (Opt : Finset α) (S : ℕ) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin S → α ↦ ∀ i, ω i ∉ Opt), ∏ i : Fin S, w (ω i)) ≤
      Real.exp (-(∑ a ∈ Opt, w a) * S) := by
  rw [prob_forall_not_mem_eq_one_sub_pow hw.sum_eq_one Opt S]
  exact one_sub_pow_le_exp_neg_mul
    ((Finset.sum_le_univ_sum_of_nonneg hw.nonneg).trans_eq hw.sum_eq_one) S

/-- Chernoff hit bound for $S$ i.i.d. discrete samples: if $p_{\min} > 0$, $0 < \delta$, and
$\lceil \ln(1 / \delta) / p_{\min} \rceil \le S$, then $\Pr[\exists i, \omega_i \in \mathrm{Opt}]
\ge 1 - \delta$. -/
theorem chernoff_shot_bound {α : Type*} [Fintype α] [DecidableEq α]
    {w : α → ℝ} (hw : ProbabilityTheory.IsProbDist w) {Opt : Finset α}
    (hp : 0 < ∑ a ∈ Opt, w a) {δ : ℝ} (hδ : 0 < δ) {S : ℕ}
    (hS : Nat.ceil (Real.log (1 / δ) / (∑ a ∈ Opt, w a)) ≤ S) :
    1 - δ ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin S → α ↦ ∃ i, ω i ∈ Opt), ∏ i : Fin S, w (ω i) := by
  have hp₁ : ∑ a ∈ Opt, w a ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg hw.nonneg).trans_eq hw.sum_eq_one
  have htot : ∑ ω : Fin S → α, ∏ i : Fin S, w (ω i) = 1 := by
    rw [show (Finset.univ : Finset (Fin S → α)) =
      Fintype.piFinset (fun _ : Fin S ↦ (Finset.univ : Finset α)) by ext ω; simp,
      ← Finset.prod_univ_sum, Finset.prod_const, hw.sum_eq_one, one_pow]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin S → α))
    (fun ω : Fin S → α ↦ ∃ i, ω i ∈ Opt) (fun ω ↦ ∏ i : Fin S, w (ω i))
  rw [show (Finset.univ.filter fun ω : Fin S → α ↦ ¬ ∃ i, ω i ∈ Opt) =
      Finset.univ.filter (fun ω : Fin S → α ↦ ∀ i, ω i ∉ Opt) by ext ω; simp,
    prob_forall_not_mem_eq_one_sub_pow hw.sum_eq_one Opt S, htot] at hpart
  linarith [one_sub_delta_le_one_sub_pow_of_log_div_le hp hp₁ hδ
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hS))]

/-- Deterministic post-processing checker of the PHQC solver: filters sampled assignments for
feasibility (`z ∈ K.feasibleSet`) and returns a minimum-objective pair `(bStar, K.obj bStar)`. -/
def phqcChecker {m n : ℕ} (K : CEQAOAKernel m n) :
    List (Fin m → Fin n) → Option ((Fin m → Fin n) × ℝ)
  | [] => none
  | b :: bs =>
    if b ∈ K.feasibleSet then
      match phqcChecker K bs with
      | none => some (b, K.obj b)
      | some (bStar, cStar) => if K.obj b ≤ cStar then some (b, K.obj b) else some (bStar, cStar)
    else phqcChecker K bs
@[simp] lemma phqcChecker_nil {m n : ℕ} (K : CEQAOAKernel m n) : phqcChecker K [] = none := rfl

private lemma phqcChecker_eq_none_of_forall_not_mem {m n : ℕ} (K : CEQAOAKernel m n) :
    ∀ {samples : List (Fin m → Fin n)},
      (∀ z ∈ samples, z ∉ K.feasibleSet) → phqcChecker K samples = none
  | [], _ => rfl
  | b :: bs, h => by
    simp [phqcChecker, h b List.mem_cons_self,
      phqcChecker_eq_none_of_forall_not_mem K fun z hz ↦ h z (List.mem_cons_of_mem b hz)]

/-- Whenever `samples` contains at least one feasible assignment, `phqcChecker K samples` returns a
feasible pair `(bStar, K.obj bStar)` minimizing `K.obj` among all feasible samples in `samples`. -/
theorem phqcChecker_of_exists_mem_feasibleSet {m n : ℕ} (K : CEQAOAKernel m n) :
    ∀ {samples : List (Fin m → Fin n)}, (∃ z ∈ samples, z ∈ K.feasibleSet) →
      ∃ bStar cStar, phqcChecker K samples = some (bStar, cStar) ∧
        bStar ∈ K.feasibleSet ∧ cStar = K.obj bStar ∧
        ∀ z ∈ samples, z ∈ K.feasibleSet → cStar ≤ K.obj z
  | [], ⟨_, hz, _⟩ => by cases hz
  | b :: bs, hex => by
    by_cases hbs : ∃ z ∈ bs, z ∈ K.feasibleSet
    · obtain ⟨b₁, c₁, hres₁, hb₁, rfl, hmin₁⟩ := phqcChecker_of_exists_mem_feasibleSet K hbs
      by_cases hb : b ∈ K.feasibleSet
      · by_cases hle : K.obj b ≤ K.obj b₁
        · refine ⟨b, K.obj b, by simp [phqcChecker, hb, hres₁, hle], hb, rfl, fun z hz hzf ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz_bs; · exact le_rfl
          exact hle.trans (hmin₁ z hz_bs hzf)
        · refine ⟨b₁, K.obj b₁, by simp [phqcChecker, hb, hres₁, hle], hb₁, rfl, fun z hz hzf ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz_bs; · exact le_of_not_ge hle
          exact hmin₁ z hz_bs hzf
      · refine ⟨b₁, K.obj b₁, by simp [phqcChecker, hb, hres₁], hb₁, rfl, fun z hz hzf ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz_bs; · exact (hb hzf).elim
        exact hmin₁ z hz_bs hzf
    · push Not at hbs; obtain ⟨z₀, hz₀, hzf₀⟩ := hex
      have hb : b ∈ K.feasibleSet := by
        rcases List.mem_cons.mp hz₀ with rfl | hz_bs; · exact hzf₀
        exact (hbs z₀ hz_bs hzf₀).elim
      refine ⟨b, K.obj b, by simp [phqcChecker, hb, phqcChecker_eq_none_of_forall_not_mem K hbs],
        hb, rfl, fun z hz hzf ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz_bs; · exact le_rfl
      exact (hbs z hz_bs hzf).elim

/-- Deterministic global-recovery guarantee of `phqcChecker`: if any single sampled configuration
in `samples` is a global feasible optimum, `phqcChecker K samples` outputs a global optimum. -/
theorem phqcChecker_of_exists_isFeasibleOptimum {m n : ℕ} (K : CEQAOAKernel m n)
    {samples : List (Fin m → Fin n)} (hex : ∃ z ∈ samples, K.IsFeasibleOptimum z) :
    ∃ bStar cStar, phqcChecker K samples = some (bStar, cStar) ∧
      K.IsFeasibleOptimum bStar ∧ cStar = K.obj bStar := by
  obtain ⟨z₀, hz₀, hopt₀⟩ := hex
  obtain ⟨bStar, cStar, hres, hb_feas, hc_eq, hmin⟩ :=
    phqcChecker_of_exists_mem_feasibleSet K ⟨z₀, hz₀, hopt₀.1⟩
  exact ⟨bStar, cStar, hres,
    ⟨hb_feas, fun w hw ↦ (hc_eq ▸ hmin z₀ hz₀ hopt₀.1).trans (hopt₀.2 w hw)⟩, hc_eq⟩

/-- Finset of globally optimal feasible assignments of a `CEQAOAKernel`. -/
def CEQAOAKernel.optimalSet {m n : ℕ} (K : CEQAOAKernel m n) : Finset (Fin m → Fin n) :=
  K.feasibleSet.filter fun z ↦ ∀ w ∈ K.feasibleSet, K.obj z ≤ K.obj w
@[simp] lemma CEQAOAKernel.mem_optimalSet_iff {m n : ℕ} (K : CEQAOAKernel m n)
    (z : Fin m → Fin n) : z ∈ K.optimalSet ↔ K.IsFeasibleOptimum z := by
  simp [CEQAOAKernel.optimalSet, CEQAOAKernel.IsFeasibleOptimum]

/-- Sample complexity for global optimum recovery in PHQC: for depth-$p$ `encodedCEQAOAState` with
$n > 0$ and $p_{\min} > 0$, drawing $S \ge \lceil \ln(1 / \delta) / p_{\min} \rceil$ i.i.d. Born
samples recovers a global feasible optimum with probability at least $1 - \delta$ (probabilistic
sample-complexity and optimality guarantee; the classical $O(S n^2)$ RAM runtime bound is out of
scope). -/
theorem phqc_sample_complexity {m n p S : ℕ} (hn : 0 < n) (K : CEQAOAKernel m n)
    (γ β : Fin p → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hp : 0 < ∑ z ∈ K.optimalSet, bornProb (encodedCEQAOAState K.cost γ β) z)
    (hS : Nat.ceil (Real.log (1 / δ) /
      (∑ z ∈ K.optimalSet, bornProb (encodedCEQAOAState K.cost γ β) z)) ≤ S) :
    1 - δ ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin S → (Fin m → Fin n) ↦
        ∃ bStar ∈ K.optimalSet, phqcChecker K (List.ofFn ω) = some (bStar, K.obj bStar)),
        ∏ i : Fin S, bornProb (encodedCEQAOAState K.cost γ β) (ω i) := by
  let ψ := encodedCEQAOAState K.cost γ β
  refine (chernoff_shot_bound
    (isNormalizedState_encodedCEQAOAState hn K.cost γ β).isProbDist_bornProb hp hδ hS).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) fun ω _ _ ↦
      Finset.prod_nonneg fun i _ ↦ bornProb_nonneg ψ (ω i))
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
  obtain ⟨bStar, cStar, hres, hopt, rfl⟩ := phqcChecker_of_exists_isFeasibleOptimum K
    ⟨ω i, List.mem_ofFn.mpr ⟨i, rfl⟩, (K.mem_optimalSet_iff (ω i)).mp hi⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, bStar, (K.mem_optimalSet_iff _).mpr hopt, hres⟩

/-- Polynomial PHQC shot complexity under the $k$-residual cascade bound $p_{\min} \ge n^{-k}$:
$\lceil n^k \ln(1 / \delta) \rceil$ shots suffice for recovery probability at least $1 - \delta$. -/
theorem phqc_sample_complexity_of_cascade_bound {m n p k S : ℕ} (hn : 0 < n)
    (K : CEQAOAKernel m n) (γ β : Fin p → ℝ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hcascade : ((n : ℝ) ^ k)⁻¹ ≤
      ∑ z ∈ K.optimalSet, bornProb (encodedCEQAOAState K.cost γ β) z)
    (hS : Nat.ceil ((n : ℝ) ^ k * Real.log (1 / δ)) ≤ S) :
    1 - δ ≤
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin S → (Fin m → Fin n) ↦
        ∃ bStar ∈ K.optimalSet, phqcChecker K (List.ofFn ω) = some (bStar, K.obj bStar)),
        ∏ i : Fin S, bornProb (encodedCEQAOAState K.cost γ β) (ω i) := by
  set pMin := ∑ z ∈ K.optimalSet, bornProb (encodedCEQAOAState K.cost γ β) z
  have hnk_pos : 0 < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) k
  have hp : 0 < pMin := (inv_pos.mpr hnk_pos).trans_le hcascade
  have hdiv : Real.log (1 / δ) / pMin ≤ (n : ℝ) ^ k * Real.log (1 / δ) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hnk_pos hp).mp hcascade)
      (Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁))
  exact phqc_sample_complexity hn K γ β hδ₀ hp ((Nat.ceil_mono hdiv).trans hS)

/-- Block-locking shot-advantage ratio $S_{\mathrm{cl}} / S_{\mathrm{q}} = n^{m - 1 - k}$ comparing
the anchored classical budget $n^{m - 1} \ln(1 / \delta)$ against $n^k \ln(1 / \delta)$. -/
theorem block_locking_shot_advantage_ratio {m n k : ℕ} {δ : ℝ} (hk : k ≤ m - 1)
    (hn : 0 < n) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ((n : ℝ) ^ (m - 1) * Real.log (1 / δ)) / ((n : ℝ) ^ k * Real.log (1 / δ)) =
      (n : ℝ) ^ (m - 1 - k) := by
  have hlog_ne : Real.log (1 / δ) ≠ 0 := (Real.log_pos (one_lt_one_div hδ₀ hδ₁)).ne'
  have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hn.ne')
  rw [mul_div_mul_right _ _ hlog_ne,
    show (n : ℝ) ^ (m - 1) = (n : ℝ) ^ (m - 1 - k) * (n : ℝ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hk],
    mul_div_cancel_right₀ _ hnk_ne]

end PHQCSolver

end Papers.arxiv_2511_14296
