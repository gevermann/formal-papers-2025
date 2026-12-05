module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import PaperLib.Analysis.TotalPositivity.SignConsistency
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2503_19126.LTISystems
public import Papers.arxiv_2503_19126.SparseRecovery

import Papers.arxiv_2503_19126.SystemLogConcave
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fuel-Optimal Control Synthesis and Basis Pursuit Downfall Examples (arXiv:2503.19126)

Formalization under standard Lean axioms of the discrete-time fuel-optimal control row-permutation
invariance and concrete examples I and II from Marmary and Grussler (arXiv:2503.19126):

1. **Row-permutation invariance**: simultaneous state-index permutation `(A.submatrix σ σ, b ∘ σ)`
   preserves `(C^m(A, b))⁻¹ A^k b`.
2. **Fast-pole system `diag(0.8, 0.7, 0.6, 0.5, 0.4)`**: controllability, strict `5`-sign
   consistency (`SSC_5`), exact thresholds (`p_{35} > 1 > p_{36}` in `1`-indexed notation),
   unimodality and tail `< 1` for every horizon `N ≥ 36` (in particular `N = 50` and `N = 40`), and
   complete `N = 40` synthesis proving that `uStar` with `uStar 0 = 1`, `uStar 9 = -1` is the
   unique `ℓ_0` fuel-optimal control steering `fuelControlFastXi` to `0`, yet Basis Pursuit fails
   to recover `uStar`.
3. **Clustered slow-pole system `diag(0.98, 0.97, 0.96, 0.95, 0.94)`**: controllability, strict
   `5`-sign consistency (`SSC_5`), and exact verification `‖C^5(A, b)⁻¹ A^5 b‖₁ > 1`.

## Main declarations

- `Papers.arxiv_2503_19126.extControllabilityMatrix_submatrix_perm`,
  `Papers.arxiv_2503_19126.extControllabilityMatrix_inv_mulVec_perm`.
- `Papers.arxiv_2503_19126.fuelControlFastA`, `Papers.arxiv_2503_19126.fuelControlOnesB`,
  `Papers.arxiv_2503_19126.isControllableVec_fuelControlFast`,
  `Papers.arxiv_2503_19126.isStrictlySignConsistent_fuelControlFast`,
  `Papers.arxiv_2503_19126.linearIndependent_cols_fuelControlFast`,
  `Papers.arxiv_2503_19126.fuelControlFast_thresholds`,
  `Papers.arxiv_2503_19126.fuelControlFast_unimodal_and_tail_lt_one`,
  `Papers.arxiv_2503_19126.fuelControlFastUStar`, `Papers.arxiv_2503_19126.fuelControlFastXi`,
  `Papers.arxiv_2503_19126.fuelControlFastXi_unique`,
  `Papers.arxiv_2503_19126.fuelControlFast_unique_optimal_not_bp`.
- `Papers.arxiv_2503_19126.fuelControlSlowA`,
  `Papers.arxiv_2503_19126.isControllableVec_fuelControlSlow`,
  `Papers.arxiv_2503_19126.isStrictlySignConsistent_fuelControlSlow`,
  `Papers.arxiv_2503_19126.linearIndependent_cols_fuelControlSlow`,
  `Papers.arxiv_2503_19126.fuelControlSlow_col_five_gt_one`.

## Source correspondence

- `\label{sec:exm}`, `\label{exm:mat_v2}` (`sec_example.tex:1–58`,
  `sec_intro.tex:59–64`): `extControllabilityMatrix_submatrix_perm`,
  `extControllabilityMatrix_inv_mulVec_perm`, `fuelControlFast*`, `fuelControlSlow*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

private lemma det_ne_zero_of_mul_eq_one {r : ℕ} {M Minv : Matrix (Fin r) (Fin r) ℝ}
    (hmul : M * Minv = 1) : M.det ≠ 0 := by
  have hd := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

private lemma inv_eq_of_mul_eq_one {r : ℕ} {M Minv : Matrix (Fin r) (Fin r) ℝ}
    (hmul : M * Minv = 1) : M⁻¹ = Minv := by
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_eq_one hmul)
  calc M⁻¹
      = M⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = M⁻¹ * (M * Minv) := by rw [hmul]
    _ = (M⁻¹ * M) * Minv := (Matrix.mul_assoc _ _ _).symm
    _ = Minv := by rw [M.nonsing_inv_mul hunit, Matrix.one_mul]

private lemma extControllabilityMatrix_diagonal_ones {m N : ℕ} (x : Fin m → ℝ) :
    extControllabilityMatrix N (diagonal x) (fun _ ↦ 1) = vandermondeRect x := by
  ext i j
  rw [extControllabilityMatrix_apply, vandermondeRect_apply, diagonal_pow, mulVec_diagonal,
    Pi.pow_apply, mul_one]

private lemma coe_orderEmbedding_fin_self_ge {n : ℕ} (f : Fin n ↪o Fin n) (a : Fin n) :
    a.1 ≤ (f a).1 := by
  obtain ⟨k, hk⟩ := a
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev := ih (by omega)
    have hlt : (f ⟨k, by omega⟩).1 < (f ⟨k + 1, hk⟩).1 :=
      f.strictMono (Nat.lt_succ_self k)
    dsimp only at hprev ⊢
    omega

private lemma coe_orderEmbedding_fin_self {n : ℕ} (f : Fin n ↪o Fin n) :
    (f : Fin n → Fin n) = id := by
  let g : Fin n ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun a ↦ Fin.rev (f (Fin.rev a))) fun a b hab ↦
      Fin.rev_lt_rev.mpr (f.strictMono (Fin.rev_lt_rev.mpr hab))
  ext a
  have h1 := coe_orderEmbedding_fin_self_ge f a
  have h2 := coe_orderEmbedding_fin_self_ge g (Fin.rev a)
  change (Fin.rev a).1 ≤ (Fin.rev (f (Fin.rev (Fin.rev a)))).1 at h2
  rw [Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h2
  have ha := a.2
  have hfa := (f a).2
  change (f a).1 = a.1
  omega

/-! ### Fuel-Optimal Control Row-Permutation Invariance and Instances I & II -/

section FuelOptimalExamples

private lemma pow_submatrix_perm_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    (A.submatrix σ σ) ^ k *ᵥ (b ∘ σ) = (A ^ k *ᵥ b) ∘ σ := by
  induction k with
  | zero =>
    ext i
    simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    ext i
    change ∑ j, A (σ i) (σ j) * (A ^ k *ᵥ b) (σ j) = (A ^ (k + 1) *ᵥ b) (σ i)
    rw [Equiv.sum_comp σ fun j ↦ A (σ i) j * (A ^ k *ᵥ b) j, pow_succ', ← mulVec_mulVec]
    rfl

/-- Simultaneous row/column permutation `(A.submatrix σ σ, b ∘ σ)` permutes the rows of
`extControllabilityMatrix N A b` by `σ`. -/
theorem extControllabilityMatrix_submatrix_perm {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    extControllabilityMatrix N (A.submatrix σ σ) (b ∘ σ) =
      (extControllabilityMatrix N A b).submatrix σ id := by
  ext i j
  rw [extControllabilityMatrix_apply, submatrix_apply, id_eq, extControllabilityMatrix_apply,
    pow_submatrix_perm_mulVec]
  rfl

/-- Row-permutation invariance of `(C^m(A, b))⁻¹ *ᵥ (A^k *ᵥ b)` under simultaneous state-index
permutation `(A.submatrix σ σ, b ∘ σ)` whenever `(A, b)` is controllable. -/
theorem extControllabilityMatrix_inv_mulVec_perm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hctrl : IsControllableVec A b) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    (extControllabilityMatrix m (A.submatrix σ σ) (b ∘ σ))⁻¹ *ᵥ
        ((A.submatrix σ σ) ^ k *ᵥ (b ∘ σ)) =
      (extControllabilityMatrix m A b)⁻¹ *ᵥ (A ^ k *ᵥ b) := by
  let Cm := extControllabilityMatrix m A b
  let w := Cm⁻¹ *ᵥ (A ^ k *ᵥ b)
  have hunit : IsUnit Cm.det := isUnit_iff_ne_zero.mpr ((isControllableVec_iff A b).mp hctrl)
  have hCw : Cm *ᵥ w = A ^ k *ᵥ b := by
    calc Cm *ᵥ w
        = (Cm * Cm⁻¹) *ᵥ (A ^ k *ᵥ b) := mulVec_mulVec _ _ _
      _ = A ^ k *ᵥ b := by rw [Cm.mul_nonsing_inv hunit, one_mulVec]
  have hCw_perm : (Cm.submatrix σ id) *ᵥ w = (A ^ k *ᵥ b) ∘ σ := by
    ext i
    simpa [mulVec, dotProduct] using congr_fun hCw (σ i)
  have hdet_perm : (Cm.submatrix σ id).det ≠ 0 := by
    rw [Matrix.det_permute]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero (Equiv.Perm.sign σ)))
      ((isControllableVec_iff A b).mp hctrl)
  have hunit_perm : IsUnit (Cm.submatrix σ id).det := isUnit_iff_ne_zero.mpr hdet_perm
  rw [extControllabilityMatrix_submatrix_perm, pow_submatrix_perm_mulVec]
  change (Cm.submatrix σ id)⁻¹ *ᵥ ((A ^ k *ᵥ b) ∘ σ) = w
  rw [← hCw_perm, mulVec_mulVec, (Cm.submatrix σ id).nonsing_inv_mul hunit_perm, one_mulVec]

private lemma isStrictlySignConsistent_diagonal_decreasing {N : ℕ} (hN : 5 ≤ N)
    {v : Fin 5 → ℝ} (hpos : ∀ i, 0 < v i) (hanti : StrictAnti v) :
    (extControllabilityMatrix N (diagonal v) ![1, 1, 1, 1, 1]).IsStrictlySignConsistent 5 := by
  have hones : (![1, 1, 1, 1, 1] : Fin 5 → ℝ) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> rfl
  let w : Fin 5 → ℝ := v ∘ Fin.revPerm
  have hw_pos : ∀ i, 0 < w i := fun i ↦ hpos (Fin.revPerm i)
  have hw_mono : StrictMono w := fun i j hij ↦ by
    change v (Fin.rev i) < v (Fin.rev j)
    exact hanti (Fin.rev_lt_rev.mpr hij)
  have hTP : (vandermondeRect w : Matrix (Fin 5) (Fin N) ℝ).IsTotallyPositive :=
    Matrix.isTotallyPositive_vandermondeRect hw_pos hw_mono
  have hperm : extControllabilityMatrix N (diagonal v) ![1, 1, 1, 1, 1] =
      (vandermondeRect w : Matrix (Fin 5) (Fin N) ℝ).submatrix Fin.revPerm id := by
    ext i j
    rw [hones, extControllabilityMatrix_diagonal_ones, submatrix_apply, id_eq,
      vandermondeRect_apply, vandermondeRect_apply]
    simp [w]
  have hsign_rev : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 5)) = 1 := by decide
  rw [hperm, Matrix.isStrictlySignConsistent_fin_iff _ (by omega)]
  refine Or.inl fun I J ↦ ?_
  have hI : (I : Fin 5 → Fin 5) = id := coe_orderEmbedding_fin_self I
  rw [rectCompoundMatrix_apply, submatrix_submatrix, Function.id_comp]
  have hsub : ((vandermondeRect w : Matrix (Fin 5) (Fin N) ℝ).submatrix (Fin.revPerm ∘ I) J) =
      ((vandermondeRect w : Matrix (Fin 5) (Fin N) ℝ).submatrix id J).submatrix Fin.revPerm id := by
    rw [hI]
    rfl
  rw [hsub, Matrix.det_permute, hsign_rev, Units.val_one, Int.cast_one, one_mul]
  exact hTP strictMono_id J.strictMono

/-- Fast-pole diagonal state matrix `diag(4/5, 7/10, 3/5, 1/2, 2/5)`. -/
noncomputable def fuelControlFastA : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![4 / 5, 7 / 10, 3 / 5, 1 / 2, 2 / 5]

/-- Definitional unfolding of `fuelControlFastA`. -/
theorem fuelControlFastA_def :
    fuelControlFastA = diagonal ![4 / 5, 7 / 10, 3 / 5, 1 / 2, 2 / 5] := by rfl

/-- All-ones `5`-dimensional input vector `1_5`. -/
def fuelControlOnesB : Fin 5 → ℝ := ![1, 1, 1, 1, 1]

/-- Definitional unfolding of `fuelControlOnesB`. -/
theorem fuelControlOnesB_def : fuelControlOnesB = ![1, 1, 1, 1, 1] := by rfl

private noncomputable def fuelControlFastInv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![35, -160, 280, -224, 70],
    ![-1595 / 6, 3560 / 3, -2010, 4600 / 3, -2665 / 6],
    ![4475 / 6, -9700 / 3, 5275, -11500 / 3, 6275 / 6],
    ![-2750 / 3, 11500 / 3, -6000, 12500 / 3, -3250 / 3],
    ![1250 / 3, -5000 / 3, 2500, -5000 / 3, 1250 / 3]]

private lemma fuelControlFastLead_mul_inv :
    extControllabilityMatrix 5 fuelControlFastA fuelControlOnesB * fuelControlFastInv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_five, extControllabilityMatrix_apply,
    fuelControlFastA, fuelControlOnesB, fuelControlFastInv, diagonal_pow, mulVec_diagonal,
    Pi.pow_apply, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Controllability of `(fuelControlFastA, fuelControlOnesB)`. -/
theorem isControllableVec_fuelControlFast :
    IsControllableVec fuelControlFastA fuelControlOnesB :=
  (isControllableVec_iff _ _).mpr (det_ne_zero_of_mul_eq_one fuelControlFastLead_mul_inv)

/-- Strict `5`-sign consistency of `extControllabilityMatrix N fuelControlFastA fuelControlOnesB`
for all horizons `N ≥ 5`. -/
theorem isStrictlySignConsistent_fuelControlFast {N : ℕ} (hN : 5 ≤ N) :
    (extControllabilityMatrix N fuelControlFastA fuelControlOnesB).IsStrictlySignConsistent 5 := by
  refine isStrictlySignConsistent_diagonal_decreasing hN (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> norm_num
  · (fin_cases i <;> fin_cases j <;> simp at hij ⊢); all_goals norm_num

/-- Every `5` columns of `extControllabilityMatrix N fuelControlFastA fuelControlOnesB` (`N ≥ 5`)
are linearly independent. -/
theorem linearIndependent_cols_fuelControlFast {N : ℕ} (hN : 5 ≤ N) (f : Fin 5 ↪ Fin N) :
    LinearIndependent ℝ
      (fun j : Fin 5 ↦ fun a : Fin 5 ↦
        extControllabilityMatrix N fuelControlFastA fuelControlOnesB a (f j)) :=
  linearIndependent_cols_of_isStrictlySignConsistent (isStrictlySignConsistent_fuelControlFast hN) f

/-- Exact threshold crossings for `fuelControlFastA`: `p` exceeds `1` at `1`-indexed `k = 35`
(`0`-indexed `34`), drops strictly below `1` at `1`-indexed `k = 36` (`0`-indexed `35`), and
remains strictly below `1` at `1`-indexed `k = 40` (`0`-indexed `39`). -/
theorem fuelControlFast_thresholds :
    let V₀ := extControllabilityMatrix 5 fuelControlFastA fuelControlOnesB
    1 < vecL1Norm (V₀⁻¹ *ᵥ (fuelControlFastA ^ 34 *ᵥ fuelControlOnesB)) ∧
      vecL1Norm (V₀⁻¹ *ᵥ (fuelControlFastA ^ 35 *ᵥ fuelControlOnesB)) < 1 ∧
      vecL1Norm (V₀⁻¹ *ᵥ (fuelControlFastA ^ 39 *ᵥ fuelControlOnesB)) < 1 := by
  intro V₀
  dsimp only [V₀]
  rw [inv_eq_of_mul_eq_one fuelControlFastLead_mul_inv]
  simp only [vecL1Norm_def, mulVec, dotProduct, Fin.sum_univ_five, fuelControlFastInv,
    fuelControlFastA, fuelControlOnesB, diagonal_pow, Matrix.of_apply]
  norm_num

/-- For the fast-pole system `fuelControlFastA`, at any horizon `N ≥ 36` (in particular `N = 50`
and `N = 40`), the profile
`p = pinvColL1Vec (by omega : 5 ≤ N) (extControllabilityMatrix N fuelControlFastA fuelControlOnesB)`
is unimodal (`IsUnimodalFin p`), exceeds `1` at `1`-indexed `k = 35` (`0`-indexed `34`), and
remains strictly below `1` for every `k : Fin N` with `35 ≤ k.1` (`1`-indexed `k ≥ 36`). -/
theorem fuelControlFast_unimodal_and_tail_lt_one {N : ℕ} (hN : 36 ≤ N) :
    let p := pinvColL1Vec (by omega : 5 ≤ N)
      (extControllabilityMatrix N fuelControlFastA fuelControlOnesB)
    IsUnimodalFin p ∧ 1 < p ⟨34, by omega⟩ ∧ ∀ k : Fin N, 35 ≤ k.1 → p k < 1 := by
  have hr : infControllabilityRank fuelControlFastA fuelControlOnesB = 5 := by
    rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
    simpa using Matrix.rank_of_det_ne_zero
      ((isControllableVec_iff _ _).mp isControllableVec_fuelControlFast)
  have hSC : (infControllabilityMatrix fuelControlFastA fuelControlOnesB).IsSignConsistent
      (infControllabilityRank fuelControlFastA fuelControlOnesB) := by
    rw [hr, isSignConsistent_infControllabilityMatrix_iff]
    exact fun M hM ↦ (isStrictlySignConsistent_fuelControlFast hM).isSignConsistent
  have hunit : IsUnit (extControllabilityMatrix 5 fuelControlFastA fuelControlOnesB) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_eq_one fuelControlFastLead_mul_inv))
  have hval : ∀ k : Fin N,
      pinvColL1Vec (by omega : 5 ≤ N)
        (extControllabilityMatrix N fuelControlFastA fuelControlOnesB) k =
      vecL1Norm ((extControllabilityMatrix 5 fuelControlFastA fuelControlOnesB)⁻¹ *ᵥ
        (fuelControlFastA ^ k.1 *ᵥ fuelControlOnesB)) := fun k ↦ by
    rw [pinvColL1Vec_apply, extControllabilityMatrix_submatrix_castLE,
      Matrix.IsUnit.pinv_eq_inv hunit]
    congr 2; ext a; simp [extControllabilityMatrix_apply]
  have hr_le : infControllabilityRank fuelControlFastA fuelControlOnesB ≤ N := by
    rw [hr]; omega
  have hN_rk : max (infControllabilityRank fuelControlFastA fuelControlOnesB) 1 ≤ N :=
    max_le hr_le (by omega)
  have hcongr : ∀ {r₁ r₂ : ℕ} (h : r₁ = r₂) (h₁ : r₁ ≤ N) (h₂ : r₂ ≤ N),
      pinvColL1Vec h₁ (extControllabilityMatrix N fuelControlFastA fuelControlOnesB) =
        pinvColL1Vec h₂ (extControllabilityMatrix N fuelControlFastA fuelControlOnesB) := by
    intro r₁ r₂ h h₁ h₂
    subst h
    rfl
  have huni : IsUnimodalFin (pinvColL1Vec (by omega : 5 ≤ N)
      (extControllabilityMatrix N fuelControlFastA fuelControlOnesB)) := by
    simpa only [hcongr hr (le_trans (le_max_left _ _) hN_rk) (by omega : 5 ≤ N)] using
      isUnimodalFin_pinvColL1Vec_extControllabilityMatrix hSC hN_rk
  have hk35 : pinvColL1Vec hr_le
      (extControllabilityMatrix N fuelControlFastA fuelControlOnesB) ⟨35, by omega⟩ < 1 := by
    rw [hcongr hr hr_le (by omega : 5 ≤ N), hval ⟨35, by omega⟩]
    exact fuelControlFast_thresholds.2.1
  have htail := (pinvColL1Vec_extControllabilityMatrix_lt_one_of_le hSC hr_le hk35).2
  have htail5 : ∀ k : Fin N, 35 ≤ k.1 →
      pinvColL1Vec (by omega : 5 ≤ N)
        (extControllabilityMatrix N fuelControlFastA fuelControlOnesB) k < 1 := by
    intro k hk
    rw [← hcongr hr hr_le (by omega : 5 ≤ N)]
    exact htail k hk
  exact ⟨huni, (hval ⟨34, by omega⟩).trans_gt fuelControlFast_thresholds.1, htail5⟩

/-- Target `2`-sparse fuel-optimal control signal `uStar : Fin 40 → ℝ` with `uStar 0 = 1`,
`uStar 9 = -1`, and `0` elsewhere. -/
def fuelControlFastUStar : Fin 40 → ℝ :=
  fun t ↦ if t.1 = 0 then 1 else if t.1 = 9 then -1 else 0

/-- Definitional unfolding of `fuelControlFastUStar`. -/
theorem fuelControlFastUStar_def :
    fuelControlFastUStar =
      fun t : Fin 40 ↦ if t.1 = 0 then 1 else if t.1 = 9 then -1 else 0 := by rfl

/-- Exact rational initial state `ξ` (`≈ [8.0632, 33.9728, 163.7151, 1022, 9534.2432]`) steered
to `0` at horizon `N = 40` by `fuelControlFastUStar`. -/
noncomputable def fuelControlFastXi : Fin 5 → ℝ :=
  ![8454905 / 1048576, 9596463930 / 282475249, 9667210 / 59049, 1022, 9763065 / 1024]

/-- Definitional unfolding of `fuelControlFastXi`. -/
theorem fuelControlFastXi_def :
    fuelControlFastXi =
      ![8454905 / 1048576, 9596463930 / 282475249, 9667210 / 59049, 1022,
        9763065 / 1024] := by rfl

private lemma fuelControlFastUStar_rev_eq_zero_of_ne {j : Fin 40} (h30 : j ≠ ⟨30, by decide⟩)
    (h39 : j ≠ ⟨39, by decide⟩) :
    (fuelControlFastUStar ∘ Fin.revPerm) j = 0 := by
  have hj := j.2
  have hne30 : j.1 ≠ 30 := fun h ↦ h30 (Fin.ext h)
  have hne39 : j.1 ≠ 39 := fun h ↦ h39 (Fin.ext h)
  have h0 : 40 - (j.1 + 1) ≠ 0 := by omega
  have h9 : 40 - (j.1 + 1) ≠ 9 := by omega
  change (if (Fin.rev j).1 = 0 then (1 : ℝ) else if (Fin.rev j).1 = 9 then -1 else 0) = 0
  rw [Fin.val_rev, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (h9 h).elim]

private lemma fuelControlFast_state_eq :
    extControllabilityMatrix 40 fuelControlFastA fuelControlOnesB *ᵥ
        (fuelControlFastUStar ∘ Fin.revPerm) =
      -(fuelControlFastA ^ 40 *ᵥ fuelControlFastXi) := by
  let s : Finset (Fin 40) := {⟨30, by decide⟩, ⟨39, by decide⟩}
  ext i
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ ?_)]
  · rw [Finset.sum_pair (by decide : (⟨30, by decide⟩ : Fin 40) ≠ ⟨39, by decide⟩)]
    simp only [extControllabilityMatrix_apply, Function.comp_apply, Fin.revPerm_apply,
      fuelControlFastUStar, Fin.val_rev, fuelControlFastA, fuelControlOnesB, fuelControlFastXi,
      diagonal_pow, mulVec_diagonal, Pi.pow_apply, Pi.neg_apply]
    fin_cases i <;> norm_num
  · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [fuelControlFastUStar_rev_eq_zero_of_ne hj.1 hj.2, mul_zero]

/-- `fuelControlFastXi` is the unique initial state `ξ` steered to `0` at horizon `N = 40` by
`fuelControlFastUStar`. -/
theorem fuelControlFastXi_unique (ξ : Fin 5 → ℝ) :
    -(fuelControlFastA ^ 40 *ᵥ ξ) =
        extControllabilityMatrix 40 fuelControlFastA fuelControlOnesB *ᵥ
          (fuelControlFastUStar ∘ Fin.revPerm) ↔
      ξ = fuelControlFastXi := by
  rw [fuelControlFast_state_eq, neg_inj]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i
  have hi := congr_fun h i
  simp only [fuelControlFastA, diagonal_pow, mulVec_diagonal, Pi.pow_apply] at hi
  have hne : (![4 / 5, 7 / 10, 3 / 5, 1 / 2, 2 / 5] i : ℝ) ^ 40 ≠ 0 :=
    pow_ne_zero 40 (by fin_cases i <;> norm_num)
  exact mul_left_cancel₀ hne hi

private lemma vecL0Count_fuelControlFastUStar :
    vecL0Count (fuelControlFastUStar ∘ Fin.revPerm) = 2 := by
  classical
  rw [vecL0Count_def]
  have hfilt : (Finset.univ.filter fun j : Fin 40 ↦ (fuelControlFastUStar ∘ Fin.revPerm) j ≠ 0) =
      {⟨30, by decide⟩, ⟨39, by decide⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hne ↦ ?_, fun hmem ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      exact hne (fuelControlFastUStar_rev_eq_zero_of_ne hnot.1 hnot.2)
    · rcases hmem with rfl | rfl <;>
        simp [Function.comp_apply, Fin.revPerm_apply, fuelControlFastUStar]
  rw [hfilt, Finset.card_pair (by decide)]

/-- Complete `N = 40` fuel-optimal control synthesis and Basis Pursuit downfall for
`fuelControlFastA`: `fuelControlFastUStar` is the **unique** fuel-optimal (`ℓ_0`) control steering
`fuelControlFastXi` to `0`, yet fails to solve the `ℓ_1` Basis Pursuit relaxation
`IsFuelBPControl`. -/
theorem fuelControlFast_unique_optimal_not_bp :
    IsFuelOptimalControl fuelControlFastA fuelControlOnesB fuelControlFastXi fuelControlFastUStar ∧
      (∀ u : Fin 40 → ℝ,
        IsFuelOptimalControl fuelControlFastA fuelControlOnesB fuelControlFastXi u →
          u = fuelControlFastUStar) ∧
      ¬ IsFuelBPControl fuelControlFastA fuelControlOnesB fuelControlFastXi
          fuelControlFastUStar := by
  have hle : vecL0Count (fuelControlFastUStar ∘ Fin.revPerm) ≤ 5 / 2 := by
    rw [vecL0Count_fuelControlFastUStar]
  obtain ⟨hl0, huniq_rev, _⟩ := unique_isL0Minimizer_of_vecL0Count_le_half (by decide : 5 ≤ 40)
    (linearIndependent_cols_fuelControlFast (by decide : 5 ≤ 40)) fuelControlFast_state_eq hle
  have hopt : IsFuelOptimalControl fuelControlFastA fuelControlOnesB fuelControlFastXi
      fuelControlFastUStar :=
    (isFuelOptimalControl_iff_isL0Minimizer _ _ _ _).mpr hl0
  have huniq : ∀ u : Fin 40 → ℝ,
      IsFuelOptimalControl fuelControlFastA fuelControlOnesB fuelControlFastXi u →
        u = fuelControlFastUStar := fun u hu ↦ by
    have heq := huniq_rev (u ∘ Fin.revPerm)
      ((isFuelOptimalControl_iff_isL0Minimizer _ _ _ _).mp hu)
    ext t
    simpa [Function.comp_apply] using congr_fun heq (Fin.revPerm t)
  have hnot_bp : ¬ IsFuelBPControl fuelControlFastA fuelControlOnesB fuelControlFastXi
      fuelControlFastUStar := by
    rw [isFuelBPControl_iff_isBPMinimizer]
    have hlt39 := (fuelControlFast_unimodal_and_tail_lt_one (by decide : 36 ≤ 40)).2.2
      ⟨39, by decide⟩ (by decide)
    have hu39 : (fuelControlFastUStar ∘ Fin.revPerm) ⟨39, by decide⟩ ≠ 0 := by
      simp [Function.comp_apply, Fin.revPerm_apply, fuelControlFastUStar]
    have hrk_lead : ((extControllabilityMatrix 40 fuelControlFastA fuelControlOnesB).submatrix
        id (Fin.castLE (by decide : 5 ≤ 40))).rank = 5 := by
      rw [extControllabilityMatrix_submatrix_castLE]
      simpa using Matrix.rank_of_det_ne_zero (det_ne_zero_of_mul_eq_one fuelControlFastLead_mul_inv)
    have hrk_V : (extControllabilityMatrix 40 fuelControlFastA fuelControlOnesB).rank = 5 :=
      le_antisymm (by simpa using (extControllabilityMatrix 40 _ _).rank_le_card_height)
        (hrk_lead.symm.trans_le (Matrix.rank_submatrix_le _ _ _))
    exact not_isBPMinimizer_of_isL0Minimizer_of_rank_eq (by decide : 5 ≤ 40) hl0 hrk_lead hrk_V
      hu39 (by simpa only [pinvColL1Vec_apply] using hlt39)
  exact ⟨hopt, huniq, hnot_bp⟩

/-- Slow-pole clustered diagonal state matrix `diag(98/100, 97/100, 96/100, 95/100, 94/100)`. -/
noncomputable def fuelControlSlowA : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![98 / 100, 97 / 100, 96 / 100, 95 / 100, 94 / 100]

/-- Definitional unfolding of `fuelControlSlowA`. -/
theorem fuelControlSlowA_def :
    fuelControlSlowA = diagonal ![98 / 100, 97 / 100, 96 / 100, 95 / 100, 94 / 100] := by rfl

private noncomputable def fuelControlSlowInv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![3464840, -14002240, 21222145, -14297024, 3612280],
    ![-43543225 / 3, 175526600 / 3, -88449600, 178291000 / 3, -44925575 / 3],
    ![68398750 / 3, -275020000 / 3, 138227500, -277900000 / 3, 69838750 / 3],
    ![-47750000 / 3, 191500000 / 3, -96000000, 192500000 / 3, -48250000 / 3],
    ![12500000 / 3, -50000000 / 3, 25000000, -50000000 / 3, 12500000 / 3]]

private lemma fuelControlSlowLead_mul_inv :
    extControllabilityMatrix 5 fuelControlSlowA fuelControlOnesB * fuelControlSlowInv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_five, extControllabilityMatrix_apply,
    fuelControlSlowA, fuelControlOnesB, fuelControlSlowInv, diagonal_pow, mulVec_diagonal,
    Pi.pow_apply, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Controllability of `(fuelControlSlowA, fuelControlOnesB)`. -/
theorem isControllableVec_fuelControlSlow :
    IsControllableVec fuelControlSlowA fuelControlOnesB :=
  (isControllableVec_iff _ _).mpr (det_ne_zero_of_mul_eq_one fuelControlSlowLead_mul_inv)

/-- Strict `5`-sign consistency of `extControllabilityMatrix N fuelControlSlowA fuelControlOnesB`
for all horizons `N ≥ 5`. -/
theorem isStrictlySignConsistent_fuelControlSlow {N : ℕ} (hN : 5 ≤ N) :
    (extControllabilityMatrix N fuelControlSlowA fuelControlOnesB).IsStrictlySignConsistent 5 := by
  refine isStrictlySignConsistent_diagonal_decreasing hN (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> norm_num
  · (fin_cases i <;> fin_cases j <;> simp at hij ⊢); all_goals norm_num

/-- Every `5` columns of `extControllabilityMatrix N fuelControlSlowA fuelControlOnesB` (`N ≥ 5`)
are linearly independent. -/
theorem linearIndependent_cols_fuelControlSlow {N : ℕ} (hN : 5 ≤ N) (f : Fin 5 ↪ Fin N) :
    LinearIndependent ℝ
      (fun j : Fin 5 ↦ fun a : Fin 5 ↦
        extControllabilityMatrix N fuelControlSlowA fuelControlOnesB a (f j)) :=
  linearIndependent_cols_of_isStrictlySignConsistent (isStrictlySignConsistent_fuelControlSlow hN) f

/-- For the clustered slow-pole system `fuelControlSlowA`, the first post-basis column (`1`-indexed
`k = 6`, i.e. `A^5 b`) satisfies `‖C^5(A, b)⁻¹ A^5 b‖₁ = 3490212601 / 125000000 > 1`. -/
theorem fuelControlSlow_col_five_gt_one :
    vecL1Norm ((extControllabilityMatrix 5 fuelControlSlowA fuelControlOnesB)⁻¹ *ᵥ
        (fuelControlSlowA ^ 5 *ᵥ fuelControlOnesB)) = 3490212601 / 125000000 ∧
      1 < vecL1Norm ((extControllabilityMatrix 5 fuelControlSlowA fuelControlOnesB)⁻¹ *ᵥ
        (fuelControlSlowA ^ 5 *ᵥ fuelControlOnesB)) := by
  have hval : vecL1Norm ((extControllabilityMatrix 5 fuelControlSlowA fuelControlOnesB)⁻¹ *ᵥ
      (fuelControlSlowA ^ 5 *ᵥ fuelControlOnesB)) = 3490212601 / 125000000 := by
    rw [inv_eq_of_mul_eq_one fuelControlSlowLead_mul_inv]
    simp only [vecL1Norm_def, mulVec, dotProduct, Fin.sum_univ_five, fuelControlSlowInv,
      fuelControlSlowA, fuelControlOnesB, diagonal_pow, Matrix.of_apply]
    norm_num
  exact ⟨hval, hval ▸ by norm_num⟩

end FuelOptimalExamples

end Papers.arxiv_2503_19126
