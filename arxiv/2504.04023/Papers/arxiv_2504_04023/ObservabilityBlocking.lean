module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajasekhar Anguluri, Abdullah Al Maruf,
   "Mode Participation and Inter-Area-Observability Blocking Controllers for Power Networks",
   arXiv:2504.04023 (v1), https://arxiv.org/abs/2504.04023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.ModalAnalysis
public import PaperLib.Optimization.Control.EigenstructureAssignment
public import PaperLib.Optimization.Control.QuotientTransversality
public import Papers.arxiv_2504_04023.SmallSignalDAE
public import Papers.arxiv_2504_04023.ModalObservability
public import Papers.arxiv_2504_04023.ParticipationBlocking

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surgical Eigenstructure Assignment for Tie-Line Observability Blocking

Formalizes the tie-line observability-blocking controller (`Algorithm 2`, Section III and
Subsection IV.B) and multi-mode repeatability (`main.tex` line 419) from `arXiv:2504.04023v1`
under standard Lean axioms.

## Main declarations

- `obsKernelAugmented`, `alg2ExtractNullVec`, `alg2BlockedSubspace`,
  `alg2_closedLoop_eigenstructure_and_realGain`, `alg2_null_vec_in_ker_output`,
  `alg2_blocks_observability`, `alg2_blocks_plant_observability`.
- `alg2_exists_nonzero_null_vec`, `alg2_extractNullVec_ne_zero_of_linearIndependent`,
  `alg2_exists_ker_bases_M1_M3`, `alg2_exists_ker_basis_and_null_vec`,
  `alg2_exists_gain_of_transverse`, `alg2_det_eq_zero_of_le_unperturbedSpan`.
- `multiMode_iterated_assignment`, `multiMode_iterated_assignment_openLoopPencil`,
  `witness_alg2_observability_blocking`, `witness_multiMode_iterated_assignment`.

## Source correspondence

Section III (`\label{sec: problem setup1}`) and Subsection IV.B (`Algorithm 2`, Steps 1–6, and
repeated multi-mode blocking, `main.tex` line 419) of `main.tex`
(`arXiv:2504.04023v1`).
-/

public section

namespace Papers.arxiv_2504_04023

open Matrix

/-! ### 1. Tie-Line Observability-Blocking Controller (Algorithm 2) -/

section ObservabilityBlocking

/-- Augmented kernel matrix $[N_1 \;\; M_1] \in M_{n \times (q \oplus r)}(\mathbb{C})$. -/
def obsKernelAugmented {n q r : Type*}
    (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ) : Matrix n (q ⊕ r) ℂ := Matrix.fromCols N₁ M₁

/-- Definitional unfolding lemma for `obsKernelAugmented`. -/
theorem obsKernelAugmented_def {n q r : Type*} (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ) :
    obsKernelAugmented N₁ M₁ = Matrix.fromCols N₁ M₁ := by rfl

/-- Left-block entry evaluation of `obsKernelAugmented`. -/
@[simp, grind =] theorem obsKernelAugmented_apply_inl {n q r : Type*}
    (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ) (i : n) (j : q) :
    obsKernelAugmented N₁ M₁ i (Sum.inl j) = N₁ i j := by rfl

/-- Right-block entry evaluation of `obsKernelAugmented`. -/
@[simp, grind =] theorem obsKernelAugmented_apply_inr {n q r : Type*}
    (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ) (i : n) (j : r) :
    obsKernelAugmented N₁ M₁ i (Sum.inr j) = M₁ i j := by rfl

/-- Action of `obsKernelAugmented N₁ M₁` on `Sum.elim h g`. -/
@[simp, grind =] theorem obsKernelAugmented_mulVec_elim {n q r : Type*} [Fintype q] [Fintype r]
    (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ) (h : q → ℂ) (g : r → ℂ) :
    obsKernelAugmented N₁ M₁ *ᵥ Sum.elim h g = N₁ *ᵥ h + M₁ *ᵥ g := by
  rw [obsKernelAugmented_def, Matrix.fromCols_mulVec_sumElim]

/-- Extract the leading `q` coordinates from `col : q ⊕ r → ℂ`. -/
def alg2ExtractNullVec {q r : Type*} (col : q ⊕ r → ℂ) : q → ℂ := col ∘ Sum.inl

/-- Definitional unfolding lemma for `alg2ExtractNullVec`. -/
theorem alg2ExtractNullVec_def {q r : Type*} (col : q ⊕ r → ℂ) :
    alg2ExtractNullVec col = col ∘ Sum.inl := by rfl

/-- Coordinatewise evaluation of `alg2ExtractNullVec`. -/
@[simp, grind =] theorem alg2ExtractNullVec_apply {q r : Type*} (col : q ⊕ r → ℂ) (k : q) :
    alg2ExtractNullVec col k = col (Sum.inl k) := by rfl

/-- Subspace of assignable eigenvector directions $\mathrm{im}(N_1) \cap \ker(C_{\mathbb{C}})$. -/
def alg2BlockedSubspace {n p q : Type*} [Fintype n] [Fintype q]
    (N₁ : Matrix n q ℂ) (C : Matrix p n ℝ) : Submodule ℂ (n → ℂ) :=
  (LinearMap.range N₁.mulVecLin) ⊓ (LinearMap.ker (C.map Complex.ofReal).mulVecLin)

/-- Definitional unfolding lemma for `alg2BlockedSubspace`. -/
theorem alg2BlockedSubspace_def {n p q : Type*} [Fintype n] [Fintype q]
    (N₁ : Matrix n q ℂ) (C : Matrix p n ℝ) : alg2BlockedSubspace N₁ C =
      (LinearMap.range N₁.mulVecLin) ⊓ (LinearMap.ker (C.map Complex.ofReal).mulVecLin) := by rfl

/-- Membership characterization for `alg2BlockedSubspace`. -/
@[simp, grind =] theorem mem_alg2BlockedSubspace_iff {n p q : Type*} [Fintype n] [Fintype q]
    (N₁ : Matrix n q ℂ) (C : Matrix p n ℝ) (v : n → ℂ) : v ∈ alg2BlockedSubspace N₁ C ↔
      v ∈ LinearMap.range N₁.mulVecLin ∧ (C.map Complex.ofReal) *ᵥ v = 0 := by
  rw [alg2BlockedSubspace_def, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Closed-loop eigenstructure preservation, characteristic polynomial invariance, and real
feedback gain realization (`F_R.map Complex.ofReal = F_C`) for Algorithm 2. -/
theorem alg2_closedLoop_eigenstructure_and_realGain {n q r : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - modes i • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0)
    (w : q ⊕ r → ℂ) (hdet : IsUnit
      (surgicalRightModal V i j (alg1AssignedEigenvector N₁ (alg2ExtractNullVec w))).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    let A_C := A.map Complex.ofReal; let B_C := B.map Complex.ofReal; let h := alg2ExtractNullVec w
    let V_hat := surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)
    let Z := surgicalInputMatrix q i j (alg1AssignedInput N₂ h)
    let F_C := surgicalComplexGain V_hat Z; let F_R := surgicalRealGain V_hat Z
    (A_C + B_C * F_C) * V_hat = V_hat * Matrix.diagonal modes ∧
      (A_C + B_C * F_C).charpoly = A_C.charpoly ∧ (∀ r' c', (F_C r' c').im = 0) ∧
      F_R.map Complex.ofReal = F_C ∧
      ((A + B * F_R).map Complex.ofReal) * V_hat = V_hat * Matrix.diagonal modes ∧
      ((A + B * F_R).map Complex.ofReal).charpoly = A_C.charpoly :=
  alg1_closedLoop_eigenstructure A B V modes hAV hVdet hij hmode N₁ N₂ hker
    (alg2ExtractNullVec w) hdet σ hσ hσi hσj hV

private theorem map_ofReal_mulVec_star_eq_zero {n p : Type*} [Fintype n]
    (C : Matrix p n ℝ) {v : n → ℂ} (hv : (C.map Complex.ofReal) *ᵥ v = 0) :
    (C.map Complex.ofReal) *ᵥ (star v) = 0 := by
  ext r; have hr := congrArg star (congr_fun hv r)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Pi.star_apply, star_sum,
    star_mul', Complex.star_def, Complex.conj_ofReal, star_zero] at hr ⊢
  exact hr

private theorem modalObs_pbh_unobs_of_col_zero {n p : Type*} [Fintype n] [DecidableEq n]
    (A_CL : Matrix n n ℂ) (C_C : Matrix p n ℂ) (V_hat : Matrix n n ℂ) (modes : n → ℂ)
    (hCL : A_CL * V_hat = V_hat * Matrix.diagonal modes) (hdet : IsUnit V_hat.det)
    {i : n} {v_hat : n → ℂ} (hVcol : V_hat.col i = v_hat) (hCv : C_C *ᵥ v_hat = 0) :
    (Matrix.modalObservabilityMatrix C_C V_hat).col i = 0 ∧
      (Matrix.pbhObsMatrix A_CL C_C (modes i)).rank < Fintype.card n ∧
      v_hat ∈ Matrix.unobservableSubmodule A_CL C_C := by
  have hobs : (Matrix.modalObservabilityMatrix C_C V_hat).col i = 0 := by
    rw [Matrix.modalObservabilityMatrix_col, hVcol]; exact hCv
  let M := Matrix.ModalDecomposition.ofRightModal V_hat modes hCL hdet
  have hobs_M : (Matrix.modalObservabilityMatrix C_C M.rightModal).col i = 0 := by
    rwa [Matrix.ModalDecomposition.ofRightModal_rightModal]
  have hrank := Matrix.rank_pbhObsMatrix_lt_of_col_modalObservabilityMatrix_eq_zero M C_C hobs_M
  have hunobs := Matrix.col_rightModal_mem_unobservableSubmodule M C_C hobs_M
  rw [Matrix.ModalDecomposition.ofRightModal_modes] at hrank
  rw [Matrix.ModalDecomposition.ofRightModal_rightModal, hVcol] at hunobs
  exact ⟨hobs, hrank, hunobs⟩

/-- If `(C.map Complex.ofReal) * M₁ = 0` and `obsKernelAugmented N₁ M₁ *ᵥ w = 0`, then
`v_hat := alg1AssignedEigenvector N₁ (alg2ExtractNullVec w)` and `star v_hat` both lie in
`ker (C.map Complex.ofReal)`. -/
theorem alg2_null_vec_in_ker_output {n p q r : Type*} [Fintype n] [Fintype q] [Fintype r]
    (C : Matrix p n ℝ) (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ)
    (hCM : (C.map Complex.ofReal) * M₁ = 0) (w : q ⊕ r → ℂ)
    (hw : obsKernelAugmented N₁ M₁ *ᵥ w = 0) :
    let h := alg2ExtractNullVec w; let v_hat := alg1AssignedEigenvector N₁ h
    (C.map Complex.ofReal) *ᵥ v_hat = 0 ∧ (C.map Complex.ofReal) *ᵥ (star v_hat) = 0 := by
  intro h v_hat
  have hw_elim : w = Sum.elim h (w ∘ Sum.inr) := by ext (_ | _) <;> rfl
  have hsum : N₁ *ᵥ h + M₁ *ᵥ (w ∘ Sum.inr) = 0 := by
    have hw' := hw; rwa [hw_elim, obsKernelAugmented_mulVec_elim] at hw'
  have hv_eq : v_hat = -(M₁ *ᵥ (w ∘ Sum.inr)) := by
    dsimp only [v_hat]; rw [alg1AssignedEigenvector_def]; exact eq_neg_of_add_eq_zero_left hsum
  have hCv : (C.map Complex.ofReal) *ᵥ v_hat = 0 := by
    rw [hv_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hCM, Matrix.zero_mulVec, neg_zero]
  exact ⟨hCv, map_ofReal_mulVec_star_eq_zero C hCv⟩

/-- Tie-line observability blocking and PBH unobservability: when `(C.map Complex.ofReal) * M₁ = 0`
and `obsKernelAugmented N₁ M₁ *ᵥ w = 0` with `IsUnit V_hat.det`, both `v_hat` and `star v_hat` lie
in `ker C_C`, columns `i` and `j` of `Matrix.modalObservabilityMatrix` vanish, the PBH matrices
drop rank below `Fintype.card n`, and `v_hat, star v_hat ∈ Matrix.unobservableSubmodule`. -/
theorem alg2_blocks_observability {n p q r : Type*}
    [Fintype n] [Fintype q] [Fintype r] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - modes i • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0)
    (M₁ : Matrix n r ℂ) (hCM : (C.map Complex.ofReal) * M₁ = 0)
    (w : q ⊕ r → ℂ) (hw : obsKernelAugmented N₁ M₁ *ᵥ w = 0) (hdet : IsUnit
      (surgicalRightModal V i j (alg1AssignedEigenvector N₁ (alg2ExtractNullVec w))).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    let h := alg2ExtractNullVec w; let v_hat := alg1AssignedEigenvector N₁ h
    let V_hat := surgicalRightModal V i j v_hat
    let F_R := surgicalRealGain V_hat (surgicalInputMatrix q i j (alg1AssignedInput N₂ h))
    let A_CL := (A + B * F_R).map Complex.ofReal; let C_C := C.map Complex.ofReal
    C_C *ᵥ v_hat = 0 ∧ C_C *ᵥ (star v_hat) = 0 ∧
      (Matrix.modalObservabilityMatrix C_C V_hat).col i = 0 ∧
      (Matrix.modalObservabilityMatrix C_C V_hat).col j = 0 ∧
      (Matrix.pbhObsMatrix A_CL C_C (modes i)).rank < Fintype.card n ∧
      (Matrix.pbhObsMatrix A_CL C_C (modes j)).rank < Fintype.card n ∧
      v_hat ∈ Matrix.unobservableSubmodule A_CL C_C ∧
      star v_hat ∈ Matrix.unobservableSubmodule A_CL C_C := by
  intro h v_hat V_hat F_R A_CL C_C
  obtain ⟨hCv, hCstar⟩ := alg2_null_vec_in_ker_output C N₁ M₁ hCM w hw
  obtain ⟨_, _, _, _, hCL, _⟩ := alg2_closedLoop_eigenstructure_and_realGain A B V modes hAV
    hVdet hij hmode N₁ N₂ hker w hdet σ hσ hσi hσj hV
  obtain ⟨hcol_i, hrank_i, hunobs_i⟩ := modalObs_pbh_unobs_of_col_zero A_CL C_C V_hat modes hCL
    hdet (surgicalRightModal_col_left V i j v_hat) hCv
  obtain ⟨hcol_j, hrank_j, hunobs_j⟩ := modalObs_pbh_unobs_of_col_zero A_CL C_C V_hat modes hCL
    hdet (surgicalRightModal_col_right V hij v_hat) hCstar
  exact ⟨hCv, hCstar, hcol_i, hcol_j, hrank_i, hrank_j, hunobs_i, hunobs_j⟩

/-- Closed-loop `SmallSignalPlant` realization of Algorithm 2: constructs a closed-loop modal
decomposition `M_cl` of `(plant.closedLoop F_R).complexStateMat` rendering modes `i` and `j`
unobservable in `modeObservabilityMatrix (plant.closedLoop F_R) M_cl` and breaking Kalman
observability of `plant.closedLoop F_R`. -/
theorem alg2_blocks_plant_observability {n q p r : Type*}
    [Fintype n] [Fintype q] [Fintype p] [Fintype r] [DecidableEq n]
    (plant : SmallSignalPlant n q p) (M : Matrix.ModalDecomposition plant.complexStateMat)
    {i j : n} (hij : i ≠ j) (hmode : M.modes j = star (M.modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (plant.complexStateMat - M.modes i • 1) * N₁ + plant.complexInputMat * N₂ = 0)
    (M₁ : Matrix n r ℂ) (hCM : plant.complexOutputMat * M₁ = 0)
    (w : q ⊕ r → ℂ) (hw : obsKernelAugmented N₁ M₁ *ᵥ w = 0)
    (hdet : IsUnit (surgicalRightModal M.rightModal i j
      (alg1AssignedEigenvector N₁ (alg2ExtractNullVec w))).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → M.rightModal.col (σ k) = star (M.rightModal.col k)) :
    let V_hat := surgicalRightModal M.rightModal i j
      (alg1AssignedEigenvector N₁ (alg2ExtractNullVec w))
    let F_R := surgicalRealGain V_hat
      (surgicalInputMatrix q i j (alg1AssignedInput N₂ (alg2ExtractNullVec w)))
    ∃ M_cl : Matrix.ModalDecomposition (plant.closedLoop F_R).complexStateMat,
      M_cl.rightModal = V_hat ∧ M_cl.modes = M.modes ∧
        (∀ k : p, modeObservabilityMatrix (plant.closedLoop F_R) M_cl k i = 0) ∧
        (∀ k : p, modeObservabilityMatrix (plant.closedLoop F_R) M_cl k j = 0) ∧
        ¬ Matrix.IsObservable (plant.closedLoop F_R).complexStateMat
          (plant.closedLoop F_R).complexOutputMat := by
  intro V_hat F_R
  have hAV : plant.stateMat.map Complex.ofReal * M.rightModal =
      M.rightModal * Matrix.diagonal M.modes := by
    simpa [plant.complexStateMat_def] using M.mul_rightModal
  have hker' : (plant.stateMat.map Complex.ofReal - M.modes i • 1) * N₁ +
      (plant.inputMat.map Complex.ofReal) * N₂ = 0 := by
    simpa [plant.complexStateMat_def, plant.complexInputMat_def] using hker
  have hCM' : (plant.outputMat.map Complex.ofReal) * M₁ = 0 := by
    simpa [plant.complexOutputMat_def] using hCM
  obtain ⟨_, _, _, _, hCL_R, _⟩ := alg2_closedLoop_eigenstructure_and_realGain plant.stateMat
    plant.inputMat M.rightModal M.modes hAV M.isUnit_det_rightModal hij hmode N₁ N₂ hker' w hdet
    σ hσ hσi hσj hV
  obtain ⟨_, _, hcol_i, hcol_j, _, _, _, _⟩ := alg2_blocks_observability plant.stateMat
    plant.inputMat plant.outputMat M.rightModal M.modes hAV M.isUnit_det_rightModal hij hmode N₁
    N₂ hker' M₁ hCM' w hw hdet σ hσ hσi hσj hV
  have hmap : (plant.stateMat + plant.inputMat * F_R).map Complex.ofReal =
      (plant.closedLoop F_R).complexStateMat := by
    rw [SmallSignalPlant.complexStateMat_closedLoop, plant.complexStateMat_def,
      plant.complexInputMat_def]; ext r' c'; simp [Matrix.mul_apply]
  have hCL_plant : (plant.closedLoop F_R).complexStateMat * V_hat =
      V_hat * Matrix.diagonal M.modes := hmap ▸ hCL_R
  let M_cl := Matrix.ModalDecomposition.ofRightModal V_hat M.modes hCL_plant hdet
  have hMcl_V := Matrix.ModalDecomposition.ofRightModal_rightModal V_hat M.modes hCL_plant hdet
  have hobs_i : ∀ k : p, modeObservabilityMatrix (plant.closedLoop F_R) M_cl k i = 0 := fun k ↦ by
    rw [modeObservabilityMatrix_closedLoop, plant.complexOutputMat_def, hMcl_V]
    exact congr_fun hcol_i k
  have hobs_j : ∀ k : p, modeObservabilityMatrix (plant.closedLoop F_R) M_cl k j = 0 := fun k ↦ by
    rw [modeObservabilityMatrix_closedLoop, plant.complexOutputMat_def, hMcl_V]
    exact congr_fun hcol_j k
  exact ⟨M_cl, hMcl_V, Matrix.ModalDecomposition.ofRightModal_modes V_hat M.modes hCL_plant hdet,
    hobs_i, hobs_j, not_isObservable_of_mode_unobservable (plant.closedLoop F_R) M_cl i hobs_i⟩

/-- Existence of a nontrivial null vector `w ≠ 0` satisfying `obsKernelAugmented N₁ M₁ *ᵥ w = 0`
whenever `Fintype.card n < Fintype.card q + Fintype.card r`. -/
theorem alg2_exists_nonzero_null_vec {n q r : Type*} [Fintype n] [Fintype q] [Fintype r]
    (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ)
    (hlt : Fintype.card n < Fintype.card q + Fintype.card r) :
    ∃ w : q ⊕ r → ℂ, w ≠ 0 ∧ obsKernelAugmented N₁ M₁ *ᵥ w = 0 :=
  Matrix.exists_ne_zero_mulVec_of_lt (by rwa [Fintype.card_sum]) (obsKernelAugmented N₁ M₁)

/-- When `M₁` has linearly independent columns, every nontrivial null vector `w ≠ 0` of
`obsKernelAugmented N₁ M₁` yields a nonzero parameter vector `alg2ExtractNullVec w ≠ 0`. -/
theorem alg2_extractNullVec_ne_zero_of_linearIndependent {n q r : Type*} [Fintype q] [Fintype r]
    (N₁ : Matrix n q ℂ) (M₁ : Matrix n r ℂ) (hM₁ : LinearIndependent ℂ M₁.col)
    {w : q ⊕ r → ℂ} (hwne : w ≠ 0) (hw : obsKernelAugmented N₁ M₁ *ᵥ w = 0) :
    alg2ExtractNullVec w ≠ 0 := by
  intro hh
  have hw_elim : w = Sum.elim (alg2ExtractNullVec w) (w ∘ Sum.inr) := by ext (_ | _) <;> rfl
  have hM₁_mul : M₁ *ᵥ (w ∘ Sum.inr) = 0 := by
    have hw' := hw
    rwa [hw_elim, obsKernelAugmented_mulVec_elim, hh, Matrix.mulVec_zero, zero_add] at hw'
  have hsum : ∑ j : r, (w ∘ Sum.inr) j • M₁.col j = 0 := by
    ext i; have hi := congr_fun hM₁_mul i
    simp only [Matrix.mulVec_eq_sum, Matrix.col, Matrix.transpose_apply, Pi.zero_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm ((w ∘ Sum.inr) j) _).trans hi
  have hinr : w ∘ Sum.inr = 0 := funext ((Fintype.linearIndependent_iff.mp hM₁) _ hsum)
  apply hwne; ext (_ | _)
  · exact congr_fun hh _
  · exact congr_fun hinr _

private lemma exists_ker_basis_matrix {m k : Type*} [Fintype k]
    (M : Matrix m k ℂ) {d : ℕ} (hd : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = d) :
    ∃ B : Matrix k (Fin d) ℂ, LinearIndependent ℂ B.col ∧
      Submodule.span ℂ (Set.range B.col) = LinearMap.ker M.mulVecLin ∧ M * B = 0 := by
  classical
  let K := LinearMap.ker M.mulVecLin
  let b : Module.Basis (Fin d) ℂ K := Module.finBasisOfFinrankEq ℂ K hd
  let B : Matrix k (Fin d) ℂ := Matrix.of fun i j ↦ (b j : k → ℂ) i
  have hcol : B.col = K.subtype ∘ b := by ext j i; rfl
  refine ⟨B, ?_, ?_, by ext i j; exact congr_fun (b j).2 i⟩
  · rw [hcol]; exact b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
  · rw [hcol, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]

/-- Constructive Step 3 synthesis of kernel basis matrices `M₁` (`ker C_C`) and `M₃` (`ker M₂`):
whenever `(C.map Complex.ofReal).rank < Fintype.card q`, there exist `d` with
`Fintype.card q - rank C_C ≤ d` (and `2 ≤ d` when `rank C_C + 2 ≤ Fintype.card q`), a basis `M₁`
of `ker C_C`, and a basis `M₃` of `ker (obsKernelAugmented N₁ M₁)` whose every column extracts
`h ≠ 0` placing `alg1AssignedEigenvector N₁ h` in `ker C_C`. -/
theorem alg2_exists_ker_bases_M1_M3 {n p q : Type*} [Fintype n] [Fintype q]
    (C : Matrix p n ℝ) (N₁ : Matrix n q ℂ) (hrank : (C.map Complex.ofReal).rank < Fintype.card q) :
    let C_C := C.map Complex.ofReal; let r := Fintype.card n - C_C.rank
    ∃ (d : ℕ) (M₁ : Matrix n (Fin r) ℂ) (M₃ : Matrix (q ⊕ Fin r) (Fin d) ℂ),
      d = Module.finrank ℂ (LinearMap.ker (obsKernelAugmented N₁ M₁).mulVecLin) ∧
      0 < d ∧ Fintype.card q - C_C.rank ≤ d ∧ (C_C.rank + 2 ≤ Fintype.card q → 2 ≤ d) ∧
      LinearIndependent ℂ M₁.col ∧
      Submodule.span ℂ (Set.range M₁.col) = LinearMap.ker C_C.mulVecLin ∧ C_C * M₁ = 0 ∧
      LinearIndependent ℂ M₃.col ∧
      Submodule.span ℂ (Set.range M₃.col) =
        LinearMap.ker (obsKernelAugmented N₁ M₁).mulVecLin ∧
      obsKernelAugmented N₁ M₁ * M₃ = 0 ∧
      ∀ l : Fin d, let h := alg2ExtractNullVec (M₃.col l)
        h ≠ 0 ∧ C_C *ᵥ alg1AssignedEigenvector N₁ h = 0 := by
  intro C_C r
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker C_C.mulVecLin
  change C_C.rank + Module.finrank ℂ (LinearMap.ker C_C.mulVecLin) =
    Module.finrank ℂ (n → ℂ) at hrn₁
  rw [Module.finrank_pi] at hrn₁
  have hrank₁_le : C_C.rank ≤ Fintype.card n := C_C.rank_le_card_width
  obtain ⟨M₁, hM₁_li, hM₁_span, hCM⟩ := exists_ker_basis_matrix C_C (d := r) (by dsimp [r]; omega)
  let M₂ := obsKernelAugmented N₁ M₁
  let d := Module.finrank ℂ (LinearMap.ker M₂.mulVecLin)
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.mulVecLin
  change Module.finrank ℂ (LinearMap.range M₂.mulVecLin) + d =
    Module.finrank ℂ (q ⊕ Fin r → ℂ) at hrn₂
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hrn₂
  have hrange₂ : Module.finrank ℂ (LinearMap.range M₂.mulVecLin) ≤ Fintype.card n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range M₂.mulVecLin)
  have hr_eq : C_C.rank + r = Fintype.card n := Nat.add_sub_of_le hrank₁_le
  have hrank_q : C_C.rank < Fintype.card q := hrank
  obtain ⟨M₃, hM₃_li, hM₃_span, hM₂M₃⟩ := exists_ker_basis_matrix M₂ rfl
  refine ⟨d, M₁, M₃, rfl, by omega, by omega, fun _ ↦ by omega, hM₁_li, hM₁_span, hCM,
    hM₃_li, hM₃_span, hM₂M₃, fun l ↦ ?_⟩
  have hw_l : obsKernelAugmented N₁ M₁ *ᵥ M₃.col l = 0 := by
    ext i; exact congr_fun (congr_fun hM₂M₃ i) l
  exact ⟨alg2_extractNullVec_ne_zero_of_linearIndependent N₁ M₁ hM₁_li (hM₃_li.ne_zero l) hw_l,
    (alg2_null_vec_in_ker_output C N₁ M₁ hCM (M₃.col l) hw_l).1⟩

/-- Rank-based nullspace witness for Algorithm 2: whenever `(C.map Complex.ofReal).rank <
Fintype.card q`, there exist a kernel basis matrix `M₁` of `ker C_C` and a nontrivial nullvector
`w` of `obsKernelAugmented N₁ M₁` extracting a nonzero `h := alg2ExtractNullVec w` with
`C_C *ᵥ alg1AssignedEigenvector N₁ h = 0`. -/
theorem alg2_exists_ker_basis_and_null_vec {n p q : Type*} [Fintype n] [Fintype q]
    (C : Matrix p n ℝ) (N₁ : Matrix n q ℂ) (hrank : (C.map Complex.ofReal).rank < Fintype.card q) :
    let r := Fintype.card n - (C.map Complex.ofReal).rank
    ∃ (M₁ : Matrix n (Fin r) ℂ) (w : q ⊕ Fin r → ℂ),
      LinearIndependent ℂ M₁.col ∧ (C.map Complex.ofReal) * M₁ = 0 ∧
      w ≠ 0 ∧ obsKernelAugmented N₁ M₁ *ᵥ w = 0 ∧ alg2ExtractNullVec w ≠ 0 ∧
      (C.map Complex.ofReal) *ᵥ alg1AssignedEigenvector N₁ (alg2ExtractNullVec w) = 0 := by
  intro r
  obtain ⟨d, M₁, M₃, _, hd_pos, _, _, hM₁_li, _, hCM, hM₃_li, _, hM₂M₃, hl⟩ :=
    alg2_exists_ker_bases_M1_M3 C N₁ hrank
  let l₀ : Fin d := ⟨0, hd_pos⟩
  have hw₀ : obsKernelAugmented N₁ M₁ *ᵥ M₃.col l₀ = 0 := by
    ext i; exact congr_fun (congr_fun hM₂M₃ i) l₀
  exact ⟨M₁, M₃.col l₀, hM₁_li, hCM, hM₃_li.ne_zero l₀, hw₀, (hl l₀).1, (hl l₀).2⟩

/-- Sharp quotient-transversality existence theorem for tie-line observability blocking: whenever
`alg2BlockedSubspace N₁ C ⊔ Matrix.unperturbedSpan V i j = ⊤` and the remaining columns of `V`
are conjugate-closed under `σ` swapping `i` and `j`, there exist `h : q → ℂ` and real feedback
`F_R` preserving all modes and characteristic polynomial while rendering modes `i` and `j`
unobservable. -/
theorem alg2_exists_gain_of_transverse {n p q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (N₁ : Matrix n q ℂ) (N₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - modes i • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k))
    (htrans : alg2BlockedSubspace N₁ C ⊔ Matrix.unperturbedSpan V i j = ⊤) :
    ∃ (h : q → ℂ) (F_R : Matrix q n ℝ),
      let v_hat := alg1AssignedEigenvector N₁ h; let V_hat := surgicalRightModal V i j v_hat
      let A_CL := (A + B * F_R).map Complex.ofReal; let C_C := C.map Complex.ofReal
      IsUnit V_hat.det ∧ A_CL * V_hat = V_hat * Matrix.diagonal modes ∧
        A_CL.charpoly = (A.map Complex.ofReal).charpoly ∧
        (Matrix.modalObservabilityMatrix C_C V_hat).col i = 0 ∧
        (Matrix.modalObservabilityMatrix C_C V_hat).col j = 0 ∧
        (Matrix.pbhObsMatrix A_CL C_C (modes i)).rank < Fintype.card n ∧
        v_hat ∈ Matrix.unobservableSubmodule A_CL C_C := by
  have hVli : LinearIndependent ℂ V.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det V).mpr hVdet)
  obtain ⟨v_hat, hv_mem, hdet_v⟩ := Matrix.exists_isUnit_det_replacePairCols_of_sup_eq_top
    V hVli hij σ hσi hσj hV (alg2BlockedSubspace N₁ C) htrans
  rw [mem_alg2BlockedSubspace_iff, LinearMap.mem_range] at hv_mem
  obtain ⟨⟨h, hh⟩, hCv⟩ := hv_mem
  have hv_eq : alg1AssignedEigenvector N₁ h = v_hat := by
    simpa [alg1AssignedEigenvector_def] using hh
  let V_hat := surgicalRightModal V i j (alg1AssignedEigenvector N₁ h)
  let F_R := surgicalRealGain V_hat (surgicalInputMatrix q i j (alg1AssignedInput N₂ h))
  have hdet : IsUnit V_hat.det := by simpa [V_hat, surgicalRightModal_def, hv_eq] using hdet_v
  obtain ⟨_, _, _, _, hCL_R, hchar_R⟩ := alg1_closedLoop_eigenstructure A B V modes hAV hVdet hij
    hmode N₁ N₂ hker h hdet σ hσ hσi hσj hV
  have hCv' : C.map Complex.ofReal *ᵥ alg1AssignedEigenvector N₁ h = 0 := by simpa [hv_eq] using hCv
  obtain ⟨hcol_i, hrank_i, hunobs_i⟩ := modalObs_pbh_unobs_of_col_zero
    ((A + B * F_R).map Complex.ofReal) (C.map Complex.ofReal) V_hat modes hCL_R hdet
    (surgicalRightModal_col_left V i j _) hCv'
  have hcol_j : (Matrix.modalObservabilityMatrix (C.map Complex.ofReal) V_hat).col j = 0 := by
    rw [Matrix.modalObservabilityMatrix_col]; dsimp only [V_hat]
    rw [surgicalRightModal_col_right V hij]; exact map_ofReal_mulVec_star_eq_zero C hCv'
  exact ⟨h, F_R, hdet, hCL_R, hchar_R, hcol_i, hcol_j, hrank_i, hunobs_i⟩

/-- Singularity obstruction for tie-line observability blocking: if `alg2BlockedSubspace N₁ C ≤
Matrix.unperturbedSpan V i j`, every `v_hat ∈ alg2BlockedSubspace N₁ C` produces a singular
`surgicalRightModal V i j v_hat`. -/
theorem alg2_det_eq_zero_of_le_unperturbedSpan {n p q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] (V : Matrix n n ℂ) {i j : n}
    (σ : Equiv.Perm n) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k))
    (N₁ : Matrix n q ℂ) (C : Matrix p n ℝ)
    (hle : alg2BlockedSubspace N₁ C ≤ Matrix.unperturbedSpan V i j)
    {v_hat : n → ℂ} (hv : v_hat ∈ alg2BlockedSubspace N₁ C) :
    (surgicalRightModal V i j v_hat).det = 0 := by
  rw [surgicalRightModal_def]
  exact Matrix.det_replacePairCols_eq_zero_of_le_unperturbedSpan V i j
    (Matrix.star_mem_unperturbedSpan_of_perm V σ hσi hσj hV) (alg2BlockedSubspace N₁ C) hle hv

end ObservabilityBlocking

/-! ### 2. Multi-Mode Iterated Surgical Assignment (`main.tex` line 419) -/

section MultiModeIteration

private theorem surgicalRightModal_conj_cols_step1 {n : Type*} [DecidableEq n]
    (V : Matrix n n ℂ) {i₁ j₁ : n} (hij₁ : i₁ ≠ j₁) (v_hat₁ : n → ℂ)
    (σ : Equiv.Perm n) (hσ₁i : σ i₁ = j₁) (hσ₁j : σ j₁ = i₁)
    (hV : ∀ k, k ≠ i₁ → k ≠ j₁ → V.col (σ k) = star (V.col k)) (k : n) :
    (surgicalRightModal V i₁ j₁ v_hat₁).col (σ k) =
      star ((surgicalRightModal V i₁ j₁ v_hat₁).col k) := by
  by_cases hki : k = i₁
  · subst hki; rw [hσ₁i, surgicalRightModal_col_left, surgicalRightModal_col_right V hij₁]
  · by_cases hkj : k = j₁
    · subst hkj
      rw [hσ₁j, surgicalRightModal_col_left, surgicalRightModal_col_right V hij₁, star_star]
    · have hσki : σ k ≠ i₁ := fun h ↦ hkj (σ.injective (h.trans hσ₁j.symm))
      have hσkj : σ k ≠ j₁ := fun h ↦ hki (σ.injective (h.trans hσ₁i.symm))
      rw [surgicalRightModal_col_ne V hσki hσkj, surgicalRightModal_col_ne V hki hkj]
      exact hV k hki hkj

private lemma disjoint_pair_ne {n : Type*} [DecidableEq n] {i₁ j₁ i₂ j₂ : n}
    (hdisj : Disjoint ({i₁, j₁} : Finset n) {i₂, j₂}) :
    i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
  have hd := Finset.disjoint_left.mp hdisj
  exact ⟨fun h ↦ @hd i₁ (by simp) (by simp [h]), fun h ↦ @hd i₁ (by simp) (by simp [h]),
    fun h ↦ @hd j₁ (by simp) (by simp [h]), fun h ↦ @hd j₁ (by simp) (by simp [h])⟩

/-- Multi-mode iterated surgical eigenstructure assignment across disjoint conjugate mode pairs
`(i₁, j₁)` and `(i₂, j₂)`: preserves all modes and characteristic polynomial under `F_R₁ + F_R₂`,
preserves stage-1 eigenvectors and stage-1 participation/observability blocking, and assigns the
stage-2 eigenvector pair `(v_hat₂, star v_hat₂)`. -/
theorem multiMode_iterated_assignment {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes) (hVdet : IsUnit V.det)
    {i₁ j₁ i₂ j₂ : n} (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    (hdisj : Disjoint ({i₁, j₁} : Finset n) {i₂, j₂})
    (hmode₁ : modes j₁ = star (modes i₁)) (hmode₂ : modes j₂ = star (modes i₂))
    (N₁₁ : Matrix n q ℂ) (N₂₁ : Matrix q q ℂ)
    (hker₁ : (A.map Complex.ofReal - modes i₁ • 1) * N₁₁ + (B.map Complex.ofReal) * N₂₁ = 0)
    (h₁ : q → ℂ) (hdet₁ : IsUnit (surgicalRightModal V i₁ j₁ (alg1AssignedEigenvector N₁₁ h₁)).det)
    (N₁₂ : Matrix n q ℂ) (N₂₂ : Matrix q q ℂ)
    (hker₂ :
      let V_hat₁ := surgicalRightModal V i₁ j₁ (alg1AssignedEigenvector N₁₁ h₁)
      let Z₁ := surgicalInputMatrix q i₁ j₁ (alg1AssignedInput N₂₁ h₁)
      ((A + B * surgicalRealGain V_hat₁ Z₁).map Complex.ofReal - modes i₂ • 1) * N₁₂ +
        (B.map Complex.ofReal) * N₂₂ = 0)
    (h₂ : q → ℂ) (hdet₂ : IsUnit (surgicalRightModal
      (surgicalRightModal V i₁ j₁ (alg1AssignedEigenvector N₁₁ h₁))
      i₂ j₂ (alg1AssignedEigenvector N₁₂ h₂)).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k)
    (hσ₁i : σ i₁ = j₁) (hσ₁j : σ j₁ = i₁) (hσ₂i : σ i₂ = j₂) (hσ₂j : σ j₂ = i₂)
    (hV : ∀ k, k ≠ i₁ → k ≠ j₁ → V.col (σ k) = star (V.col k)) :
    let v_hat₁ := alg1AssignedEigenvector N₁₁ h₁; let z_hat₁ := alg1AssignedInput N₂₁ h₁
    let V_hat₁ := surgicalRightModal V i₁ j₁ v_hat₁
    let F_R₁ := surgicalRealGain V_hat₁ (surgicalInputMatrix q i₁ j₁ z_hat₁)
    let v_hat₂ := alg1AssignedEigenvector N₁₂ h₂; let z_hat₂ := alg1AssignedInput N₂₂ h₂
    let V_hat₂ := surgicalRightModal V_hat₁ i₂ j₂ v_hat₂
    let F_R := F_R₁ + surgicalRealGain V_hat₂ (surgicalInputMatrix q i₂ j₂ z_hat₂)
    ((A + B * F_R).map Complex.ofReal) * V_hat₂ = V_hat₂ * Matrix.diagonal modes ∧
      ((A + B * F_R).map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly ∧
      (V_hat₂.col i₁ = V_hat₁.col i₁ ∧ V_hat₂.col j₁ = V_hat₁.col j₁) ∧
      (V_hat₂.col i₂ = v_hat₂ ∧ V_hat₂.col j₂ = star v_hat₂) ∧
      (∀ {m : Type*} (rows : m → n), rowSelectSubmatrix N₁₁ rows *ᵥ h₁ = 0 → ∀ r : m,
        Matrix.participationFactor V_hat₂ (V_hat₂⁻¹)ᵀ (rows r) i₁ = 0 ∧
        Matrix.participationFactor V_hat₂ (V_hat₂⁻¹)ᵀ (rows r) j₁ = 0) ∧
      (∀ {p r : Type*} [Fintype r] (C : Matrix p n ℝ) (M₁ : Matrix n r ℂ) (w : q ⊕ r → ℂ),
        h₁ = alg2ExtractNullVec w → (C.map Complex.ofReal) * M₁ = 0 →
        obsKernelAugmented N₁₁ M₁ *ᵥ w = 0 →
        (Matrix.modalObservabilityMatrix (C.map Complex.ofReal) V_hat₂).col i₁ = 0 ∧
          (Matrix.modalObservabilityMatrix (C.map Complex.ofReal) V_hat₂).col j₁ = 0 ∧
          (Matrix.pbhObsMatrix ((A + B * F_R).map Complex.ofReal)
            (C.map Complex.ofReal) (modes i₁)).rank < Fintype.card n ∧
          v_hat₁ ∈ Matrix.unobservableSubmodule
            ((A + B * F_R).map Complex.ofReal) (C.map Complex.ofReal)) := by
  intro v_hat₁ z_hat₁ V_hat₁ F_R₁ v_hat₂ z_hat₂ V_hat₂ F_R
  let F_R₂ := surgicalRealGain V_hat₂ (surgicalInputMatrix q i₂ j₂ z_hat₂); let A₁ := A + B * F_R₁
  obtain ⟨_, _, _, _, hCL₁, hchar₁⟩ := alg1_closedLoop_eigenstructure A B V modes hAV hVdet hij₁
    hmode₁ N₁₁ N₂₁ hker₁ h₁ hdet₁ σ hσ hσ₁i hσ₁j hV
  have hV₁_conj : ∀ k, k ≠ i₂ → k ≠ j₂ → V_hat₁.col (σ k) = star (V_hat₁.col k) :=
    fun k _ _ ↦ surgicalRightModal_conj_cols_step1 V hij₁ v_hat₁ σ hσ₁i hσ₁j hV k
  obtain ⟨_, _, _, _, hCL₂, hchar₂⟩ := alg1_closedLoop_eigenstructure A₁ B V_hat₁ modes hCL₁ hdet₁
    hij₂ hmode₂ N₁₂ N₂₂ hker₂ h₂ hdet₂ σ hσ hσ₂i hσ₂j hV₁_conj
  have hA_eq : A + B * F_R = A₁ + B * F_R₂ := by
    simp only [F_R, F_R₂, A₁, Matrix.mul_add, add_assoc]
  have hCL_tot : ((A + B * F_R).map Complex.ofReal) * V_hat₂ = V_hat₂ * Matrix.diagonal modes := by
    rwa [hA_eq]
  have hchar_tot : ((A + B * F_R).map Complex.ofReal).charpoly =
      (A.map Complex.ofReal).charpoly := by rw [hA_eq]; exact hchar₂.trans hchar₁
  obtain ⟨hi₁₂, hi₁j₂, hj₁₂, hj₁j₂⟩ := disjoint_pair_ne hdisj
  have hcol_i₁ : V_hat₂.col i₁ = V_hat₁.col i₁ := surgicalRightModal_col_ne V_hat₁ hi₁₂ hi₁j₂ v_hat₂
  have hcol_j₁ : V_hat₂.col j₁ = V_hat₁.col j₁ := surgicalRightModal_col_ne V_hat₁ hj₁₂ hj₁j₂ v_hat₂
  refine ⟨hCL_tot, hchar_tot, ⟨hcol_i₁, hcol_j₁⟩,
    ⟨surgicalRightModal_col_left V_hat₁ i₂ j₂ v_hat₂,
      surgicalRightModal_col_right V_hat₁ hij₂ v_hat₂⟩, ?_, ?_⟩
  · intro m rows hnull r
    have hrow : ∀ r' : m, v_hat₁ (rows r') = 0 := by
      simpa only [← alg1AssignedEigenvector_def] using
        (rowSelectSubmatrix_mulVec_eq_zero_iff N₁₁ rows h₁).mp hnull
    have hVi₁ : V_hat₂ (rows r) i₁ = 0 := by
      have hc := congr_fun (hcol_i₁.trans (surgicalRightModal_col_left V i₁ j₁ v_hat₁)) (rows r)
      change V_hat₂.col i₁ (rows r) = 0; rw [hc, hrow r]
    have hVj₁ : V_hat₂ (rows r) j₁ = 0 := by
      have hc := congr_fun (hcol_j₁.trans (surgicalRightModal_col_right V hij₁ v_hat₁)) (rows r)
      change V_hat₂.col j₁ (rows r) = 0; rw [hc]; simp [hrow r]
    exact ⟨Matrix.participationFactor_eq_zero_of_right_eq_zero hVi₁,
      Matrix.participationFactor_eq_zero_of_right_eq_zero hVj₁⟩
  · intro p r _ C M₁ w hw_eq hCM hw; subst hw_eq
    obtain ⟨hCv, hCstar⟩ := alg2_null_vec_in_ker_output C N₁₁ M₁ hCM w hw
    obtain ⟨hobs_i₁, hrank_i₁, hunobs_i₁⟩ := modalObs_pbh_unobs_of_col_zero
      ((A + B * F_R).map Complex.ofReal) (C.map Complex.ofReal) V_hat₂ modes hCL_tot hdet₂
      (hcol_i₁.trans (surgicalRightModal_col_left V i₁ j₁ v_hat₁)) hCv
    have hobs_j₁ : (Matrix.modalObservabilityMatrix (C.map Complex.ofReal) V_hat₂).col j₁ = 0 := by
      rw [Matrix.modalObservabilityMatrix_col, hcol_j₁]; dsimp only [V_hat₁]
      rw [surgicalRightModal_col_right V hij₁]; exact hCstar
    exact ⟨hobs_i₁, hobs_j₁, hrank_i₁, hunobs_i₁⟩

/-- Open-loop pencil reduction for two-stage iterated assignment: if `(N₁₂, N₂₂)` lies in the
nullspace of `[A - lam₂ Iₙ  B]`, then `(N₁₂, N₂₂ - (F_R₁.map Complex.ofReal) * N₁₂)` lies in the
nullspace of `[A + B F_R₁ - lam₂ Iₙ  B]`. -/
theorem multiMode_iterated_assignment_openLoopPencil {n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam₂ : ℂ)
    (F_R₁ : Matrix q n ℝ) (N₁₂ : Matrix n q ℂ) (N₂₂ : Matrix q q ℂ)
    (hker : (A.map Complex.ofReal - lam₂ • 1) * N₁₂ + (B.map Complex.ofReal) * N₂₂ = 0) :
    let A₁ := A + B * F_R₁; let N₂₂' := N₂₂ - (F_R₁.map Complex.ofReal) * N₁₂
    (A₁.map Complex.ofReal - lam₂ • 1) * N₁₂ + (B.map Complex.ofReal) * N₂₂' = 0 := by
  intro A₁ N₂₂'
  have hmap : A₁.map Complex.ofReal =
      A.map Complex.ofReal + (B.map Complex.ofReal) * (F_R₁.map Complex.ofReal) := by
    ext r c; simp [A₁, Matrix.mul_apply]
  rw [hmap, add_sub_right_comm, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]
  calc
    (A.map Complex.ofReal - lam₂ • 1) * N₁₂ +
        (B.map Complex.ofReal) * ((F_R₁.map Complex.ofReal) * N₁₂) +
        ((B.map Complex.ofReal) * N₂₂ -
          (B.map Complex.ofReal) * ((F_R₁.map Complex.ofReal) * N₁₂))
      = (A.map Complex.ofReal - lam₂ • 1) * N₁₂ + (B.map Complex.ofReal) * N₂₂ := by abel
    _ = 0 := hker

end MultiModeIteration

/-! ### 3. Concrete `Fin 4`, `q = 3` Observability and Multi-Mode Witnesses -/

section ConcreteWitnesses

private theorem isUnit_det_fin4_blockLower (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h12 : M 1 2 = 0) (h13 : M 1 3 = 0)
    (hd1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0)
    (hd2 : M 2 2 * M 3 3 - M 2 3 * M 3 2 ≠ 0) : IsUnit M.det := by
  have hdet : M.det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
      Fin.succAbove, h02, h03, h12, h13]; ring
  rw [hdet]; exact (mul_ne_zero hd1 hd2).isUnit

private theorem conj_cols_fin4 (V : Matrix (Fin 4) (Fin 4) ℂ) (σ : Equiv.Perm (Fin 4))
    (h2 : V.col (σ 2) = star (V.col 2)) (h3 : V.col (σ 3) = star (V.col 3)) :
    ∀ k : Fin 4, k ≠ 0 → k ≠ 1 → V.col (σ k) = star (V.col k) := fun k hk0 hk1 ↦ by
  fin_cases k
  · exact False.elim (hk0 rfl)
  · exact False.elim (hk1 rfl)
  · exact h2
  · exact h3

/-- Concrete controllable `Fin 4`, `q = 3` witness for Algorithm 2 tie-line observability
blocking: for `C = [0 0 0 1]`, `alg2_blocks_observability` yields `alg2ExtractNullVec w ≠ 0`,
vanishing modal observability columns `0` and `1`, PBH rank `< 4`, and unobservable closed-loop
eigenvectors. -/
theorem witness_alg2_observability_blocking :
    let A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 3]]
    let B : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let C : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1]]
    let V : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    let modes : Fin 4 → ℂ := ![-Complex.I, Complex.I, 2, 3]
    let N₁ : Matrix (Fin 4) (Fin 3) ℂ :=
      Matrix.of ![![1, 0, 0], ![Complex.I, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let N₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 0, 0], ![0, -(2 + Complex.I), 0], ![0, 0, -(3 + Complex.I)]]
    let w : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim ![1, 1, 0] ![-1, -Complex.I, -1]
    let v_hat := alg1AssignedEigenvector N₁ (alg2ExtractNullVec w)
    ∀ V_hat F_R, V_hat = surgicalRightModal V 0 1 v_hat →
      F_R = surgicalRealGain V_hat
        (surgicalInputMatrix (Fin 3) 0 1 (alg1AssignedInput N₂ (alg2ExtractNullVec w))) →
      alg2ExtractNullVec w ≠ 0 ∧
        (Matrix.modalObservabilityMatrix (C.map Complex.ofReal) V_hat).col 0 = 0 ∧
        (Matrix.modalObservabilityMatrix (C.map Complex.ofReal) V_hat).col 1 = 0 ∧
        (Matrix.pbhObsMatrix ((A + B * F_R).map Complex.ofReal)
          (C.map Complex.ofReal) (modes 0)).rank < 4 ∧
        v_hat ∈ Matrix.unobservableSubmodule
          ((A + B * F_R).map Complex.ofReal) (C.map Complex.ofReal) := by
  intro A B C V modes N₁ N₂ w v_hat V_hat F_R rfl rfl
  let V_hat := surgicalRightModal V 0 1 v_hat
  let M₁ : Matrix (Fin 4) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  have hAV : A.map Complex.ofReal * V = V * Matrix.diagonal modes := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A, V, modes, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  have hVdet : IsUnit V.det := isUnit_det_fin4_blockLower V rfl rfl rfl rfl
    (by simp [V, Complex.ext_iff]; norm_num) (by simp [V])
  have hker : (A.map Complex.ofReal - modes 0 • 1) * N₁ + (B.map Complex.ofReal) * N₂ = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> (apply Complex.ext <;>
      simp [A, B, modes, N₁, N₂, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
        Fin.sum_univ_three])
  have hCM : C.map Complex.ofReal * M₁ = 0 := by
    ext r c; fin_cases r; fin_cases c <;> simp [C, M₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hw : obsKernelAugmented N₁ M₁ *ᵥ w = 0 := by
    rw [show w = Sum.elim (![1, 1, 0] : Fin 3 → ℂ) (![-1, -Complex.I, -1] : Fin 3 → ℂ) from rfl,
      obsKernelAugmented_mulVec_elim]; ext r; fin_cases r <;> simp [N₁, M₁]
  have hVhat_eq : V_hat = Matrix.of
      ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0], ![1, 1, 1, 0], ![0, 0, 0, 1]] := by
    ext r c; dsimp only [V_hat, v_hat]; rw [surgicalRightModal_apply]
    fin_cases r <;> fin_cases c <;> simp [alg1AssignedEigenvector_apply, alg2ExtractNullVec_apply,
      V, N₁, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet : IsUnit V_hat.det := by
    rw [hVhat_eq]; exact isUnit_det_fin4_blockLower _ rfl rfl rfl rfl
      (by simp [Complex.ext_iff]; norm_num) (by simp)
  have hV_conj := conj_cols_fin4 V (Equiv.swap 0 1)
    (by rw [show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]; ext r; fin_cases r <;> simp [V])
    (by rw [show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]; ext r; fin_cases r <;> simp [V])
  have hhne : alg2ExtractNullVec w ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 0; simp [alg2ExtractNullVec_apply, w] at h00
  obtain ⟨_, _, hcol0, hcol1, hrank0, _, hunobs0, _⟩ :=
    alg2_blocks_observability A B C V modes hAV hVdet (by decide) (by simp [modes]) N₁ N₂ hker M₁
      hCM w hw hdet (Equiv.swap 0 1) (Equiv.swap_apply_self 0 1) (Equiv.swap_apply_left 0 1)
      (Equiv.swap_apply_right 0 1) hV_conj
  exact ⟨hhne, hcol0, hcol1, hrank0, hunobs0⟩

/-- Concrete `Fin 4`, `q = 3` non-vacuity witness for two-stage iterated assignment across `(0, 1)`
and `(2, 3)`: stage 1 blocks state `3` and output `C2`, and stage 2 assigns `![0, 0, 1, 2 * I]`
while preserving all modes, stage-1 participation blocking, and stage-1 unobservability. -/
theorem witness_multiMode_iterated_assignment :
    let A2 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, -1], ![0, 0, 1, 2]]
    let B2 : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let C2 : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![0, 0, 0, 1]]
    let V2 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0],
      ![0, 0, 1, 1], ![0, 0, Complex.I, -Complex.I]]
    let modes2 : Fin 4 → ℂ := ![-Complex.I, Complex.I, 2 - Complex.I, 2 + Complex.I]
    let N₁₁ : Matrix (Fin 4) (Fin 3) ℂ :=
      Matrix.of ![![1, 0, 0], ![Complex.I, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let N₂₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 0, 0], ![0, -(2 + Complex.I), 1], ![0, -1, -(2 + Complex.I)]]
    let h₁ : Fin 3 → ℂ := ![1, 1, 0]
    let N₁₂ : Matrix (Fin 4) (Fin 3) ℂ :=
      Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]
    let N₂₂ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 0, 0], ![-Complex.I, 1, 0], ![-1, -Complex.I, 0]]
    let h₂ : Fin 3 → ℂ := ![1, 2 * Complex.I, 0]
    ∀ V_hat₁ F_R₁ V_hat₂ F_R₂,
      V_hat₁ = surgicalRightModal V2 0 1 (alg1AssignedEigenvector N₁₁ h₁) →
      F_R₁ = surgicalRealGain V_hat₁
        (surgicalInputMatrix (Fin 3) 0 1 (alg1AssignedInput N₂₁ h₁)) →
      V_hat₂ = surgicalRightModal V_hat₁ 2 3 (alg1AssignedEigenvector N₁₂ h₂) →
      F_R₂ = surgicalRealGain V_hat₂ (surgicalInputMatrix (Fin 3) 2 3
        (alg1AssignedInput (N₂₂ - (F_R₁.map Complex.ofReal) * N₁₂) h₂)) →
      let A_CL := (A2 + B2 * (F_R₁ + F_R₂)).map Complex.ofReal
      A_CL * V_hat₂ = V_hat₂ * Matrix.diagonal modes2 ∧
        Matrix.participationFactor V_hat₂ (V_hat₂⁻¹)ᵀ 3 0 = 0 ∧
        Matrix.participationFactor V_hat₂ (V_hat₂⁻¹)ᵀ 3 1 = 0 ∧
        V_hat₂.col 2 = ![0, 0, 1, 2 * Complex.I] ∧
        (Matrix.modalObservabilityMatrix (C2.map Complex.ofReal) V_hat₂).col 0 = 0 ∧
        (Matrix.pbhObsMatrix A_CL (C2.map Complex.ofReal) (modes2 0)).rank < 4 := by
  intro A2 B2 C2 V2 modes2 N₁₁ N₂₁ h₁ N₁₂ N₂₂ h₂ V_hat₁ F_R₁ V_hat₂ F_R₂ rfl rfl rfl rfl A_CL
  let V_hat₁ := surgicalRightModal V2 0 1 (alg1AssignedEigenvector N₁₁ h₁)
  let F_R₁ := surgicalRealGain V_hat₁ (surgicalInputMatrix (Fin 3) 0 1 (alg1AssignedInput N₂₁ h₁))
  let V_hat₂ := surgicalRightModal V_hat₁ 2 3 (alg1AssignedEigenvector N₁₂ h₂)
  have hAV2 : A2.map Complex.ofReal * V2 = V2 * Matrix.diagonal modes2 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A2, V2, modes2, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal, Complex.ext_iff]
  have hV2det : IsUnit V2.det := isUnit_det_fin4_blockLower V2 rfl rfl rfl rfl
    (by simp [V2, Complex.ext_iff]; norm_num) (by simp [V2, Complex.ext_iff]; norm_num)
  have hker₁ : (A2.map Complex.ofReal - modes2 0 • 1) * N₁₁ +
      (B2.map Complex.ofReal) * N₂₁ = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A2, B2, modes2, N₁₁, N₂₁, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
        Fin.sum_univ_three]
  have hVhat1_eq : V_hat₁ = Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0],
      ![1, 1, 1, 1], ![0, 0, Complex.I, -Complex.I]] := by
    ext r c; dsimp only [V_hat₁]; rw [surgicalRightModal_apply]; fin_cases r <;> fin_cases c <;>
      simp [alg1AssignedEigenvector_apply, V2, N₁₁, h₁, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hdet₁ : IsUnit V_hat₁.det := by
    rw [hVhat1_eq]; exact isUnit_det_fin4_blockLower _ rfl rfl rfl rfl
      (by simp [Complex.ext_iff]; norm_num) (by simp [Complex.ext_iff]; norm_num)
  have hker₂ := multiMode_iterated_assignment_openLoopPencil A2 B2 (modes2 2) F_R₁ N₁₂ N₂₂ (by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [A2, B2, modes2, N₁₂, N₂₂, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
        Fin.sum_univ_three])
  have hVhat2_eq : V_hat₂ = Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0],
      ![1, 1, 1, 1], ![0, 0, 2 * Complex.I, -2 * Complex.I]] := by
    ext r c; dsimp only [V_hat₂]; rw [surgicalRightModal_apply, hVhat1_eq]
    fin_cases r <;> fin_cases c <;>
      simp [alg1AssignedEigenvector_apply, N₁₂, h₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet₂ : IsUnit V_hat₂.det := by
    rw [hVhat2_eq]; exact isUnit_det_fin4_blockLower _ rfl rfl rfl rfl
      (by simp [Complex.ext_iff]; norm_num) (by simp [Complex.ext_iff]; norm_num)
  let σ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3
  have hV2_conj := conj_cols_fin4 V2 σ
    (by rw [show σ 2 = 3 by decide]; ext r; fin_cases r <;> simp [V2])
    (by rw [show σ 3 = 2 by decide]; ext r; fin_cases r <;> simp [V2])
  obtain ⟨hCL_tot, _, _, ⟨hcol2, _⟩, hpart_pres, hobs_pres⟩ :=
    multiMode_iterated_assignment A2 B2 V2 modes2 hAV2 hV2det (by decide) (by decide) (by decide)
      (by simp [modes2]) (by simp [modes2]) N₁₁ N₂₁ hker₁ h₁ hdet₁ N₁₂
      (N₂₂ - (F_R₁.map Complex.ofReal) * N₁₂) hker₂ h₂ hdet₂ σ (by decide) (by decide) (by decide)
      (by decide) (by decide) hV2_conj
  have hnull : rowSelectSubmatrix N₁₁ (![3] : Fin 1 → Fin 4) *ᵥ h₁ = 0 := by
    ext r; fin_cases r
    simp [rowSelectSubmatrix_apply, N₁₁, h₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hpart3 := hpart_pres (![3] : Fin 1 → Fin 4) hnull 0
  have hcol2_val : alg1AssignedEigenvector N₁₂ h₂ = ![0, 0, 1, 2 * Complex.I] := by
    ext r; fin_cases r <;>
      simp [alg1AssignedEigenvector_apply, N₁₂, h₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let M₁ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![1, 0], ![Complex.I, 0], ![0, 1], ![0, 0]]
  have hCM : C2.map Complex.ofReal * M₁ = 0 := by
    ext r c; fin_cases r; fin_cases c <;> simp [C2, M₁, Matrix.mul_apply, Fin.sum_univ_four]
  have hw : obsKernelAugmented N₁₁ M₁ *ᵥ
      (Sum.elim (![1, 1, 0] : Fin 3 → ℂ) (![-1, -1] : Fin 2 → ℂ)) = 0 := by
    rw [obsKernelAugmented_mulVec_elim]; ext r; fin_cases r <;> simp [N₁₁, M₁]
  obtain ⟨hobs0, _, hrank0, _⟩ := hobs_pres C2 M₁ _ rfl hCM hw
  exact ⟨hCL_tot, hpart3.1, hpart3.2, hcol2.trans hcol2_val, hobs0, hrank0⟩

end ConcreteWitnesses

end Papers.arxiv_2504_04023

end
