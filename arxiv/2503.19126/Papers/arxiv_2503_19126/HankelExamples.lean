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

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.SignConsistency
public import PaperLib.Order.Monotone.UnimodalSequence
public import Papers.arxiv_2503_19126.LTISystems
public import Papers.arxiv_2503_19126.SparseRecovery

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete LTI and Rectangular Hankel Matrix Examples (arXiv:2503.19126)

Formalization under standard Lean axioms of the transfer-function invariance and concrete
Hankel matrix examples from Marmary and Grussler (arXiv:2503.19126):

1. **Realization invariance and 3rd-order Hankel behavior (`ex:hankel_multi_mod`)**:
   transfer-function and impulse-response invariance of `ltiHankelMatrix` and `pinvColL1Vec` across
   **all** realizations `(A, b, c)` (minimal or non-minimal, of arbitrary state dimension `d`),
   exact reduction of `pinvColL1Vec` on minimal realizations to `(C^m(A, b))⁻¹ A^k b`, proof
   that for positive poles `{1/10, 1/2, 4/5}` (`G(z) = 1 / ((z - 4/5)(z - 1/2)(z - 1/10))`) the
   sequence `p` on `H_{5,N}(A, b, c)` (`N ≥ 20`) is unimodal and stays strictly below `1` for all
   `k ≥ 11` (`0`-indexed `k ≥ 10`), and an oscillatory-pole 3rd-order Hankel realization
   (`G_osc(z) = 1 / ((z + 4/5)(z - 1/2)(z - 9/10))`) whose `p` has multiple local extrema
   (`¬ IsUnimodalFin`) and crosses `1` multiple times.
2. **Non-square `3 × 6` totally positive Hankel matrix**: total positivity (`STP_3`), sign
   consistency `(rowForwardDiff Vᵀ).IsSignConsistent 3`, full column rank
   `(rowForwardDiff Vᵀ).rank = 3`, and unimodality `IsUnimodalFin (pinvColL1Vec _ V)` for
   `H_{3,6}(diag(0.1, 0.2, 0.3, 0.4), 1_4, 1_4)`.

## Main declarations

- `Papers.arxiv_2503_19126.ltiHankelMatrix_eq_of_ltiImpulseResponse_eq`,
  `Papers.arxiv_2503_19126.ltiImpulseResponse_eq_of_transferFunction_eventually_eq`,
  `Papers.arxiv_2503_19126.pinvColL1Vec_ltiHankelMatrix_eq_controllability`,
  `Papers.arxiv_2503_19126.exampleHankelPos_unimodal_and_threshold`,
  `Papers.arxiv_2503_19126.exampleHankelPos_all_realizations_unimodal_and_threshold`,
  `Papers.arxiv_2503_19126.exampleHankelOsc_not_unimodal_and_crossings`.
- `Papers.arxiv_2503_19126.exampleRectHankelMatrix`,
  `Papers.arxiv_2503_19126.isTotallyPositive_exampleRectHankelMatrix`,
  `Papers.arxiv_2503_19126.isSignConsistent_rowForwardDiff_exampleRectHankelMatrix`,
  `Papers.arxiv_2503_19126.rank_rowForwardDiff_exampleRectHankelMatrix`,
  `Papers.arxiv_2503_19126.isUnimodalFin_pinvColL1Vec_exampleRectHankelMatrix`.

## Source correspondence

- `\label[example]{ex:hankel_multi_mod}` (`sec_main.tex:56–58`): `exampleHankelPos*`,
  `exampleHankelOsc*`, `ltiImpulseResponse_eq_of_transferFunction_eventually_eq`,
  `pinvColL1Vec_ltiHankelMatrix_eq_controllability`.
- `sec_main.tex:183–189` (non-square `3 × 6` Hankel matrix): `exampleRectHankelMatrix`,
  `isTotallyPositive_exampleRectHankelMatrix`,
  `isSignConsistent_rowForwardDiff_exampleRectHankelMatrix`,
  `rank_rowForwardDiff_exampleRectHankelMatrix`,
  `isUnimodalFin_pinvColL1Vec_exampleRectHankelMatrix`.

## Formalization Notes

- `sec_main.tex:56–58` (`\label[example]{ex:hankel_multi_mod}`):
  for **any** realization `(A, b, c)` (minimal or non-minimal, of arbitrary state dimension `d`)
  of `G(z) = 1 / ((z - 0.8)(z - 0.5)(z - 0.1))` (which has strictly positive real poles
  `0.1, 0.5, 0.8`), `H_{5,20}(A, b, c) = O^5(A, c) C^{20}(A, b)` agrees identically with the
  minimal realization's Hankel matrix (`ltiImpulseResponse_eq_of_transferFunction_eventually_eq`),
  so `p` is unimodal (`IsUnimodalFin`), satisfies `p_{10} = 102234131 / 100000000 > 1`, and drops
  below `1` once at `k = 11` (`p_{11} = 82754101 / 100000000 < 1`) while remaining strictly below
  `1` for all `k ≥ 11` rather than rising back above `1` on `12 ≤ k ≤ 16`
  (`exampleHankelPos_all_realizations_unimodal_and_threshold`). Genuine multi-modality with
  multiple crossings of `1` occurs when a negative pole is present, as verified for
  `G_osc(z) = 1 / ((z + 0.8)(z - 0.5)(z - 0.9))` (`exampleHankelOsc_not_unimodal_and_crossings`).
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 0: Internal Linear-Algebra Helpers -/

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

private lemma pinv_eq_of_mul_eq_one {r : ℕ} {M Minv : Matrix (Fin r) (Fin r) ℝ}
    (hmul : M * Minv = 1) : M.pinv = Minv := by
  have hunit : IsUnit M :=
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_eq_one hmul))
  rw [Matrix.IsUnit.pinv_eq_inv hunit, inv_eq_of_mul_eq_one hmul]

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

/-! ### Section 1: Minimal-Realization Hankel Invariance and 3rd-Order Examples -/

section HankelExamples

/-- Two realizations with identical impulse responses on `1 ≤ t ≤ M + N - 1` define the exact same
`M × N` Hankel matrix. -/
theorem ltiHankelMatrix_eq_of_ltiImpulseResponse_eq {m₁ m₂ M N : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin m₁) ℝ} {b₁ c₁ : Fin m₁ → ℝ}
    {A₂ : Matrix (Fin m₂) (Fin m₂) ℝ} {b₂ c₂ : Fin m₂ → ℝ}
    (himp : ∀ t : ℤ, 1 ≤ t → t ≤ (M + N : ℕ) - 1 →
      ltiImpulseResponse A₁ b₁ c₁ t = ltiImpulseResponse A₂ b₂ c₂ t) :
    ltiHankelMatrix M N A₁ b₁ c₁ = ltiHankelMatrix M N A₂ b₂ c₂ := by
  ext i j
  rw [ltiHankelMatrix_apply_eq_ltiImpulseResponse, ltiHankelMatrix_apply_eq_ltiImpulseResponse]
  apply himp
  · omega
  · have hi := i.2
    have hj := j.2
    omega

/-- Realization invariance of `pinvColL1Vec` on `ltiHankelMatrix`: any two realizations with the
same causal impulse response produce identical `pinvColL1Vec` profiles. -/
theorem pinvColL1Vec_ltiHankelMatrix_eq_of_ltiImpulseResponse_eq {m₁ m₂ M N r : ℕ} (hr : r ≤ N)
    {A₁ : Matrix (Fin m₁) (Fin m₁) ℝ} {b₁ c₁ : Fin m₁ → ℝ}
    {A₂ : Matrix (Fin m₂) (Fin m₂) ℝ} {b₂ c₂ : Fin m₂ → ℝ}
    (himp : ltiImpulseResponse A₁ b₁ c₁ = ltiImpulseResponse A₂ b₂ c₂) :
    pinvColL1Vec hr (ltiHankelMatrix M N A₁ b₁ c₁) =
      pinvColL1Vec hr (ltiHankelMatrix M N A₂ b₂ c₂) := by
  rw [ltiHankelMatrix_eq_of_ltiImpulseResponse_eq fun t _ _ ↦ congr_fun himp t]

private noncomputable def matEntryL1 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |A i j|

private lemma vecL1Norm_nonneg' {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecL1Norm u := by
  rw [vecL1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_apply_le_vecL1Norm' {d : ℕ} (u : Fin d → ℝ) (j : Fin d) :
    |u j| ≤ vecL1Norm u := by
  rw [vecL1Norm_def]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (u x)) (Finset.mem_univ j)

private lemma vecL1Norm_mulVec_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    vecL1Norm (A *ᵥ u) ≤ matEntryL1 A * vecL1Norm u := by
  rw [vecL1Norm_def, matEntryL1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  calc |∑ j : Fin d, A i j * u j|
      ≤ ∑ j : Fin d, |A i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |A i j| * |u j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin d, |A i j| * vecL1Norm u := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_vecL1Norm' u j) (abs_nonneg _)

private lemma abs_dotProduct_le_vecL1Norm {d : ℕ} (c u : Fin d → ℝ) :
    |c ⬝ᵥ u| ≤ vecL1Norm c * vecL1Norm u := by
  rw [dotProduct, vecL1Norm_def, Finset.sum_mul]
  calc |∑ i : Fin d, c i * u i|
      ≤ ∑ i : Fin d, |c i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |c i| * |u i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |c i| * vecL1Norm u := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_vecL1Norm' u i) (abs_nonneg _)

private lemma resolvent_step_and_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b c : Fin d → ℝ) {z : ℝ} (hz : matEntryL1 A + 1 ≤ z) :
    let B := z • (1 : Matrix (Fin d) (Fin d) ℝ) - A
    (∀ k : ℕ, c ⬝ᵥ (B⁻¹ *ᵥ (A ^ k *ᵥ b)) =
      z⁻¹ * (c ⬝ᵥ (A ^ k *ᵥ b) + c ⬝ᵥ (B⁻¹ *ᵥ (A ^ (k + 1) *ᵥ b)))) ∧
      (∀ k : ℕ, |c ⬝ᵥ (B⁻¹ *ᵥ (A ^ k *ᵥ b))| ≤ vecL1Norm c * vecL1Norm (A ^ k *ᵥ b)) := by
  intro B
  have hA_nn : 0 ≤ matEntryL1 A :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz_pos : 0 < z := by linarith
  have hbound : ∀ u : Fin d → ℝ, vecL1Norm u ≤ vecL1Norm (B *ᵥ u) := fun u ↦ by
    have hzu : z • u = B *ᵥ u + A *ᵥ u := by
      dsimp only [B]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_add_cancel]
    have hle : z * vecL1Norm u ≤ vecL1Norm (B *ᵥ u) + matEntryL1 A * vecL1Norm u := by
      calc z * vecL1Norm u
          = |z| * vecL1Norm u := by rw [abs_of_pos hz_pos]
        _ = vecL1Norm (z • u) := (vecL1Norm_smul z u).symm
        _ = vecL1Norm (B *ᵥ u + A *ᵥ u) := by rw [hzu]
        _ ≤ vecL1Norm (B *ᵥ u) + vecL1Norm (A *ᵥ u) := vecL1Norm_add_le _ _
        _ ≤ vecL1Norm (B *ᵥ u) + matEntryL1 A * vecL1Norm u :=
            add_le_add le_rfl (vecL1Norm_mulVec_le A u)
    have hnn := vecL1Norm_nonneg' u
    nlinarith
  have hinj : Function.Injective B.mulVec := fun u v huv ↦ by
    have h0 : B *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    have hle0 := hbound (u - v); rw [h0, vecL1Norm_zero] at hle0
    ext i
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_apply_le_vecL1Norm' (u - v) i).trans hle0))
  have hunit : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hB : z • (A ^ k *ᵥ b) - A ^ (k + 1) *ᵥ b = B *ᵥ (A ^ k *ᵥ b) := by
      dsimp only [B]
      rw [sub_mulVec, smul_mulVec, one_mulVec, pow_succ', ← mulVec_mulVec]
    have hvec : z • (B⁻¹ *ᵥ (A ^ k *ᵥ b)) - B⁻¹ *ᵥ (A ^ (k + 1) *ᵥ b) = A ^ k *ᵥ b := by
      calc z • (B⁻¹ *ᵥ (A ^ k *ᵥ b)) - B⁻¹ *ᵥ (A ^ (k + 1) *ᵥ b)
          = B⁻¹ *ᵥ (z • (A ^ k *ᵥ b)) - B⁻¹ *ᵥ (A ^ (k + 1) *ᵥ b) := by rw [mulVec_smul]
        _ = B⁻¹ *ᵥ (z • (A ^ k *ᵥ b) - A ^ (k + 1) *ᵥ b) := (mulVec_sub _ _ _).symm
        _ = B⁻¹ *ᵥ (B *ᵥ (A ^ k *ᵥ b)) := by rw [hB]
        _ = A ^ k *ᵥ b := by rw [mulVec_mulVec, B.nonsing_inv_mul hunit, one_mulVec]
    have hlin : z * (c ⬝ᵥ (B⁻¹ *ᵥ (A ^ k *ᵥ b))) - c ⬝ᵥ (B⁻¹ *ᵥ (A ^ (k + 1) *ᵥ b)) =
        c ⬝ᵥ (A ^ k *ᵥ b) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sub, hvec]
    calc c ⬝ᵥ (B⁻¹ *ᵥ (A ^ k *ᵥ b))
        = z⁻¹ * (z * (c ⬝ᵥ (B⁻¹ *ᵥ (A ^ k *ᵥ b)))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hz_pos.ne', one_mul]
      _ = z⁻¹ * (c ⬝ᵥ (A ^ k *ᵥ b) + c ⬝ᵥ (B⁻¹ *ᵥ (A ^ (k + 1) *ᵥ b))) := by
            congr 1; linarith
  · have hinv : vecL1Norm (B⁻¹ *ᵥ (A ^ k *ᵥ b)) ≤ vecL1Norm (A ^ k *ᵥ b) := by
      have h := hbound (B⁻¹ *ᵥ (A ^ k *ᵥ b))
      have hmul : B *ᵥ (B⁻¹ *ᵥ (A ^ k *ᵥ b)) = A ^ k *ᵥ b := by
        rw [mulVec_mulVec, B.mul_nonsing_inv hunit, one_mulVec]
      rwa [hmul] at h
    exact (abs_dotProduct_le_vecL1Norm c _).trans
      (mul_le_mul_of_nonneg_left hinv (vecL1Norm_nonneg' c))

/-- **Transfer-function uniqueness of causal impulse response across arbitrary realizations**:
if `(A₁, b₁, c₁)` (dimension `d₁`) and `(A₂, b₂, c₂)` (dimension `d₂`) have identical transfer
functions `c (z I - A)⁻¹ b` for all sufficiently large real `z`, then their causal impulse
responses `ltiImpulseResponse` agree at all times `t : ℤ` (whether minimal or non-minimal). -/
theorem ltiImpulseResponse_eq_of_transferFunction_eventually_eq {d₁ d₂ : ℕ}
    {A₁ : Matrix (Fin d₁) (Fin d₁) ℝ} {b₁ c₁ : Fin d₁ → ℝ}
    {A₂ : Matrix (Fin d₂) (Fin d₂) ℝ} {b₂ c₂ : Fin d₂ → ℝ}
    (htf : ∃ R : ℝ, ∀ z : ℝ, R ≤ z →
      c₁ ⬝ᵥ ((z • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) - A₁)⁻¹ *ᵥ b₁) =
        c₂ ⬝ᵥ ((z • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - A₂)⁻¹ *ᵥ b₂)) :
    ltiImpulseResponse A₁ b₁ c₁ = ltiImpulseResponse A₂ b₂ c₂ := by
  obtain ⟨R, hR⟩ := htf
  let g₁ : ℕ → ℝ := fun k ↦ c₁ ⬝ᵥ (A₁ ^ k *ᵥ b₁)
  let g₂ : ℕ → ℝ := fun k ↦ c₂ ⬝ᵥ (A₂ ^ k *ᵥ b₂)
  have hg : ∀ K : ℕ, g₁ K = g₂ K := fun K ↦ Nat.strongRecOn K fun K ih ↦ by
    by_contra hne
    have hpos : 0 < |g₁ K - g₂ K| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let C : ℝ := |g₁ (K + 1) - g₂ (K + 1)| +
      vecL1Norm c₁ * vecL1Norm (A₁ ^ (K + 2) *ᵥ b₁) +
      vecL1Norm c₂ * vecL1Norm (A₂ ^ (K + 2) *ᵥ b₂)
    have hC_nn : 0 ≤ C := add_nonneg
      (add_nonneg (abs_nonneg _) (mul_nonneg (vecL1Norm_nonneg' c₁) (vecL1Norm_nonneg' _)))
      (mul_nonneg (vecL1Norm_nonneg' c₂) (vecL1Norm_nonneg' _))
    let z : ℝ := max (max R (max (matEntryL1 A₁ + 1) (matEntryL1 A₂ + 1)))
      ((C + 1) / |g₁ K - g₂ K|)
    have hzR : R ≤ z := (le_max_left _ _).trans (le_max_left _ _)
    have hz1 : matEntryL1 A₁ + 1 ≤ z :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hz2 : matEntryL1 A₂ + 1 ≤ z :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
    have hzC : (C + 1) / |g₁ K - g₂ K| ≤ z := le_max_right _ _
    have hz_pos : 0 < z := lt_of_lt_of_le (div_pos (by linarith) hpos) hzC
    obtain ⟨hstep1, hbnd1⟩ := resolvent_step_and_bound A₁ b₁ c₁ hz1
    obtain ⟨hstep2, hbnd2⟩ := resolvent_step_and_bound A₂ b₂ c₂ hz2
    let φ₁ : ℕ → ℝ := fun k ↦
      c₁ ⬝ᵥ ((z • (1 : Matrix (Fin d₁) (Fin d₁) ℝ) - A₁)⁻¹ *ᵥ (A₁ ^ k *ᵥ b₁))
    let φ₂ : ℕ → ℝ := fun k ↦
      c₂ ⬝ᵥ ((z • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - A₂)⁻¹ *ᵥ (A₂ ^ k *ᵥ b₂))
    have hφ : ∀ k ≤ K, φ₁ k = φ₂ k := by
      intro k hk
      induction k with
      | zero => simpa [φ₁, φ₂] using hR z hzR
      | succ k ihk =>
        have hprev := ihk (by omega)
        have h1 := hstep1 k; have h2 := hstep2 k
        change φ₁ k = z⁻¹ * (g₁ k + φ₁ (k + 1)) at h1
        change φ₂ k = z⁻¹ * (g₂ k + φ₂ (k + 1)) at h2
        have hmul1 : z * φ₁ k = g₁ k + φ₁ (k + 1) := by
          rw [h1, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
        have hmul2 : z * φ₂ k = g₂ k + φ₂ (k + 1) := by
          rw [h2, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
        have hgk := ih k hk
        rw [← hprev, hmul1, hgk] at hmul2
        linarith
    have hK1 := hstep1 K; have hK2 := hstep2 K
    have hK1' := hstep1 (K + 1); have hK2' := hstep2 (K + 1)
    change φ₁ K = z⁻¹ * (g₁ K + φ₁ (K + 1)) at hK1
    change φ₂ K = z⁻¹ * (g₂ K + φ₂ (K + 1)) at hK2
    change φ₁ (K + 1) = z⁻¹ * (g₁ (K + 1) + φ₁ (K + 2)) at hK1'
    change φ₂ (K + 1) = z⁻¹ * (g₂ (K + 1) + φ₂ (K + 2)) at hK2'
    have hmulK1 : z * φ₁ K = g₁ K + φ₁ (K + 1) := by
      rw [hK1, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
    have hmulK2 : z * φ₂ K = g₂ K + φ₂ (K + 1) := by
      rw [hK2, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul]
    have hdiff : g₁ K - g₂ K =
        z⁻¹ * ((g₂ (K + 1) - g₁ (K + 1)) + φ₂ (K + 2) - φ₁ (K + 2)) := by
      have hφK := hφ K le_rfl
      rw [hK1'] at hmulK1
      rw [hK2'] at hmulK2
      rw [hφK] at hmulK1
      linarith [show z⁻¹ * (g₁ (K + 1) + φ₁ (K + 2)) - z⁻¹ * (g₂ (K + 1) + φ₂ (K + 2)) =
        -(z⁻¹ * ((g₂ (K + 1) - g₁ (K + 1)) + φ₂ (K + 2) - φ₁ (K + 2))) by ring]
    have habs : |g₁ K - g₂ K| ≤ z⁻¹ * C := by
      rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hz_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hz_pos.le)
      have hb1 : |φ₁ (K + 2)| ≤ vecL1Norm c₁ * vecL1Norm (A₁ ^ (K + 2) *ᵥ b₁) := hbnd1 (K + 2)
      have hb2 : |φ₂ (K + 2)| ≤ vecL1Norm c₂ * vecL1Norm (A₂ ^ (K + 2) *ᵥ b₂) := hbnd2 (K + 2)
      have htri : |(g₂ (K + 1) - g₁ (K + 1)) + φ₂ (K + 2) - φ₁ (K + 2)| ≤
          |g₁ (K + 1) - g₂ (K + 1)| + |φ₁ (K + 2)| + |φ₂ (K + 2)| := by
        rw [show (g₂ (K + 1) - g₁ (K + 1)) + φ₂ (K + 2) - φ₁ (K + 2) =
          (φ₂ (K + 2) - φ₁ (K + 2)) - (g₁ (K + 1) - g₂ (K + 1)) by ring]
        calc |(φ₂ (K + 2) - φ₁ (K + 2)) - (g₁ (K + 1) - g₂ (K + 1))|
            ≤ |φ₂ (K + 2) - φ₁ (K + 2)| + |g₁ (K + 1) - g₂ (K + 1)| := abs_sub _ _
          _ ≤ (|φ₂ (K + 2)| + |φ₁ (K + 2)|) + |g₁ (K + 1) - g₂ (K + 1)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = |g₁ (K + 1) - g₂ (K + 1)| + |φ₁ (K + 2)| + |φ₂ (K + 2)| := by ring
      dsimp only [C]; linarith
    have hz_inv : z⁻¹ ≤ |g₁ K - g₂ K| / (C + 1) := by
      rw [← one_div, div_le_div_iff₀ hz_pos (by linarith)]
      have hmul := (div_le_iff₀ hpos).mp hzC; linarith
    have hlt : z⁻¹ * C < |g₁ K - g₂ K| := by
      calc z⁻¹ * C
          ≤ (|g₁ K - g₂ K| / (C + 1)) * C := mul_le_mul_of_nonneg_right hz_inv hC_nn
        _ = |g₁ K - g₂ K| * (C / (C + 1)) := by ring
        _ < |g₁ K - g₂ K| * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hpos
        _ = |g₁ K - g₂ K| := mul_one _
    linarith
  ext t
  by_cases ht : 0 < t
  · have ht_eq : t = ((t.toNat - 1 : ℕ) : ℤ) + 1 := by omega
    rw [ht_eq, ltiImpulseResponse_natCast_add_one, ltiImpulseResponse_natCast_add_one]
    exact hg (t.toNat - 1)
  · rw [ltiImpulseResponse_of_nonpos _ _ _ (not_lt.mp ht),
      ltiImpulseResponse_of_nonpos _ _ _ (not_lt.mp ht)]

/-- On any minimal realization `(A, b, c)` of state dimension `m` with `m ≤ M` and `m ≤ N`,
`ltiHankelMatrix M N A b c` has rank `m`. -/
theorem rank_ltiHankelMatrix_eq_of_isMinimalRealization {m M N : ℕ} (hM : m ≤ M) (hN : m ≤ N)
    {A : Matrix (Fin m) (Fin m) ℝ} {b c : Fin m → ℝ} (hmin : IsMinimalRealization A b c) :
    (ltiHankelMatrix M N A b c).rank = m := by
  obtain ⟨hctrl, hobs⟩ := (isMinimalRealization_iff A b c).mp hmin
  rw [isControllableVec_iff] at hctrl
  rw [isObservableVec_iff] at hobs
  refine le_antisymm ?_ ?_
  · rw [ltiHankelMatrix_def]
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa using (extObservabilityMatrix M A c).rank_le_width)
  · have hsub : (ltiHankelMatrix M N A b c).submatrix (Fin.castLE hM) (Fin.castLE hN) =
        extObservabilityMatrix m A c * extControllabilityMatrix m A b := by
      ext i j
      rw [submatrix_apply, ltiHankelMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
      simp only [extObservabilityMatrix_apply, extControllabilityMatrix_apply, Fin.val_castLE]
    have hdet :
        ((ltiHankelMatrix M N A b c).submatrix (Fin.castLE hM) (Fin.castLE hN)).det ≠ 0 := by
      rw [hsub, Matrix.det_mul]
      exact mul_ne_zero hobs hctrl
    calc m
        = ((ltiHankelMatrix M N A b c).submatrix (Fin.castLE hM) (Fin.castLE hN)).rank := by
          simpa using (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (ltiHankelMatrix M N A b c).rank := Matrix.rank_submatrix_le _ _ _

/-- On any minimal realization `(A, b, c)` of state dimension `m` with `m ≤ M` and `m ≤ N`, the
leading `m`-column pseudoinverse coordinates of `ltiHankelMatrix M N A b c` reduce to
`(extControllabilityMatrix m A b)⁻¹ *ᵥ (A ^ k.1 *ᵥ b)`. -/
theorem pinv_ltiHankelMatrix_mulVec_eq_controllability {m M N : ℕ} (hM : m ≤ M) (hr : m ≤ N)
    {A : Matrix (Fin m) (Fin m) ℝ} {b c : Fin m → ℝ} (hmin : IsMinimalRealization A b c)
    (k : Fin N) :
    ((ltiHankelMatrix M N A b c).submatrix id (Fin.castLE hr)).pinv *ᵥ
        (fun i ↦ ltiHankelMatrix M N A b c i k) =
      (extControllabilityMatrix m A b)⁻¹ *ᵥ (A ^ k.1 *ᵥ b) := by
  obtain ⟨hctrl, hobs⟩ := (isMinimalRealization_iff A b c).mp hmin
  have hL : (extObservabilityMatrix M A c).rank = m := by
    refine le_antisymm (by simpa using (extObservabilityMatrix M A c).rank_le_width) ?_
    have hsub : (extObservabilityMatrix M A c).submatrix (Fin.castLE hM) id =
        extObservabilityMatrix m A c := by
      ext i j; simp [extObservabilityMatrix_apply]
    have hrk : ((extObservabilityMatrix M A c).submatrix (Fin.castLE hM) id).rank = m := by
      rw [hsub]; simpa using Matrix.rank_of_det_ne_zero ((isObservableVec_iff A c).mp hobs)
    exact calc m = ((extObservabilityMatrix M A c).submatrix (Fin.castLE hM) id).rank := hrk.symm
      _ ≤ (extObservabilityMatrix M A c).rank := Matrix.rank_submatrix_le _ _ _
  have hR : ((extControllabilityMatrix N A b).submatrix id (Fin.castLE hr)).det ≠ 0 := by
    rw [extControllabilityMatrix_submatrix_castLE]; exact (isControllableVec_iff A b).mp hctrl
  have hproj := (pinv_submatrix_mul_of_factor hr
    (extObservabilityMatrix M A c) (extControllabilityMatrix N A b) hL hR).1
  rw [← ltiHankelMatrix_def, extControllabilityMatrix_submatrix_castLE] at hproj
  have hmul := congrArg (· *ᵥ Pi.single k (1 : ℝ)) hproj
  simp only [← mulVec_mulVec] at hmul
  have hcol1 : ltiHankelMatrix M N A b c *ᵥ Pi.single k (1 : ℝ) =
      fun i ↦ ltiHankelMatrix M N A b c i k := by
    ext i; rw [mulVec_single_one, col_apply]
  have hcol2 : extControllabilityMatrix N A b *ᵥ Pi.single k (1 : ℝ) = A ^ k.1 *ᵥ b := by
    ext i; rw [mulVec_single_one, col_apply, extControllabilityMatrix_apply]
  rwa [hcol1, hcol2] at hmul

/-- On any minimal realization `(A, b, c)` of state dimension `m` with `m ≤ M` and `m ≤ N`,
`pinvColL1Vec hr (ltiHankelMatrix M N A b c)` agrees entrywise with
`k ↦ vecL1Norm ((extControllabilityMatrix m A b)⁻¹ *ᵥ (A ^ k.1 *ᵥ b))`. -/
theorem pinvColL1Vec_ltiHankelMatrix_eq_controllability {m M N : ℕ} (hM : m ≤ M) (hr : m ≤ N)
    {A : Matrix (Fin m) (Fin m) ℝ} {b c : Fin m → ℝ} (hmin : IsMinimalRealization A b c)
    (k : Fin N) :
    pinvColL1Vec hr (ltiHankelMatrix M N A b c) k =
      vecL1Norm ((extControllabilityMatrix m A b)⁻¹ *ᵥ (A ^ k.1 *ᵥ b)) := by
  rw [pinvColL1Vec_apply, pinv_ltiHankelMatrix_mulVec_eq_controllability hM hr hmin k]

/-- Diagonal state matrix `diag(1/10, 1/2, 4/5)` for
`G(z) = 1 / ((z - 4/5)(z - 1/2)(z - 1/10))`. -/
noncomputable def exampleHankelPosA : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![1 / 10, 1 / 2, 4 / 5]

/-- Definitional unfolding of `exampleHankelPosA`. -/
theorem exampleHankelPosA_def :
    exampleHankelPosA = diagonal ![1 / 10, 1 / 2, 4 / 5] := by rfl

/-- All-ones input vector for the positive-pole 3rd-order realization. -/
def exampleHankelPosB : Fin 3 → ℝ := ![1, 1, 1]

/-- Definitional unfolding of `exampleHankelPosB`. -/
theorem exampleHankelPosB_def : exampleHankelPosB = ![1, 1, 1] := by rfl

/-- Partial-fraction output vector `[25/7, -25/3, 100/21]` for
`G(z) = 1 / ((z - 4/5)(z - 1/2)(z - 1/10))`. -/
noncomputable def exampleHankelPosC : Fin 3 → ℝ := ![25 / 7, -25 / 3, 100 / 21]

/-- Definitional unfolding of `exampleHankelPosC`. -/
theorem exampleHankelPosC_def : exampleHankelPosC = ![25 / 7, -25 / 3, 100 / 21] := by rfl

private noncomputable def exampleHankelPosC3Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![10 / 7, -2 / 3, 5 / 21],
    ![-65 / 14, 15 / 2, -20 / 7],
    ![25 / 7, -25 / 3, 100 / 21]]

private lemma exampleHankelPosC3_mul_inv :
    extControllabilityMatrix 3 exampleHankelPosA exampleHankelPosB * exampleHankelPosC3Inv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, extControllabilityMatrix_apply,
    exampleHankelPosA, exampleHankelPosB, exampleHankelPosC3Inv, diagonal_pow, mulVec_diagonal,
    Pi.pow_apply, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `(exampleHankelPosA, exampleHankelPosB, exampleHankelPosC)` is a minimal realization. -/
theorem isMinimalRealization_exampleHankelPos :
    IsMinimalRealization exampleHankelPosA exampleHankelPosB exampleHankelPosC := by
  rw [isMinimalRealization_iff, isControllableVec_iff, isObservableVec_iff]
  refine ⟨det_ne_zero_of_mul_eq_one exampleHankelPosC3_mul_inv, ?_⟩
  rw [Matrix.det_fin_three]
  simp only [extObservabilityMatrix_apply, exampleHankelPosA, exampleHankelPosC, diagonal_transpose,
    diagonal_pow, mulVec_diagonal, Pi.pow_apply]
  norm_num

private lemma dotProduct_inv_smul_sub_diagonal3 {r₁ r₂ r₃ c₁ c₂ c₃ z : ℝ}
    (h1 : z - r₁ ≠ 0) (h2 : z - r₂ ≠ 0) (h3 : z - r₃ ≠ 0) :
    (![c₁, c₂, c₃] : Fin 3 → ℝ) ⬝ᵥ
        ((z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagonal ![r₁, r₂, r₃])⁻¹ *ᵥ ![1, 1, 1]) =
      c₁ * (z - r₁)⁻¹ + c₂ * (z - r₂)⁻¹ + c₃ * (z - r₃)⁻¹ := by
  let d : Fin 3 → ℝ := ![z - r₁, z - r₂, z - r₃]
  have hsub_diag : z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagonal ![r₁, r₂, r₃] = diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d]
  have hmul : (z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagonal ![r₁, r₂, r₃]) *
      diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [hsub_diag, diagonal_mul_diagonal]
    have hd : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i; fin_cases i
      · exact mul_inv_cancel₀ h1
      · exact mul_inv_cancel₀ h2
      · exact mul_inv_cancel₀ h3
    rw [hd, diagonal_one]
  rw [inv_eq_of_mul_eq_one hmul]
  simp only [d, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]

/-- Transfer-function identity `c (z I - A)⁻¹ b = 1 / ((z - 4/5)(z - 1/2)(z - 1/10))` for
`(exampleHankelPosA, exampleHankelPosB, exampleHankelPosC)` away from `{1/10, 1/2, 4/5}`. -/
theorem transferFunction_exampleHankelPos {z : ℝ} (hz1 : z ≠ 1 / 10) (hz2 : z ≠ 1 / 2)
    (hz3 : z ≠ 4 / 5) :
    exampleHankelPosC ⬝ᵥ
        ((z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - exampleHankelPosA)⁻¹ *ᵥ exampleHankelPosB) =
      1 / ((z - 4 / 5) * (z - 1 / 2) * (z - 1 / 10)) := by
  have h1 : z - 1 / 10 ≠ 0 := sub_ne_zero.mpr hz1
  have h2 : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hz2
  have h3 : z - 4 / 5 ≠ 0 := sub_ne_zero.mpr hz3
  rw [exampleHankelPosA, exampleHankelPosB, exampleHankelPosC,
    dotProduct_inv_smul_sub_diagonal3 h1 h2 h3]
  symm
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero h3 h2) h1)]
  calc (1 : ℝ)
      = 25 / 7 * ((z - 1 / 10)⁻¹ * (z - 1 / 10) * ((z - 4 / 5) * (z - 1 / 2))) +
          (-25 / 3) * ((z - 1 / 2)⁻¹ * (z - 1 / 2) * ((z - 4 / 5) * (z - 1 / 10))) +
          100 / 21 * ((z - 4 / 5)⁻¹ * (z - 4 / 5) * ((z - 1 / 2) * (z - 1 / 10))) := by
        rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, inv_mul_cancel₀ h3]; ring
    _ = _ := by ring

private noncomputable def exampleHankelPosFormula (k : ℕ) : ℝ :=
  |10 / 7 * (1 / 10 : ℝ) ^ k + (-2 / 3) * (1 / 2 : ℝ) ^ k + 5 / 21 * (4 / 5 : ℝ) ^ k| +
  |(-65 / 14) * (1 / 10 : ℝ) ^ k + 15 / 2 * (1 / 2 : ℝ) ^ k + (-20 / 7) * (4 / 5 : ℝ) ^ k| +
  |25 / 7 * (1 / 10 : ℝ) ^ k + (-25 / 3) * (1 / 2 : ℝ) ^ k + 100 / 21 * (4 / 5 : ℝ) ^ k|

private lemma pinvColL1Vec_exampleHankelPos_apply {N : ℕ} (hN : 3 ≤ N) (k : Fin N) :
    pinvColL1Vec hN
        (ltiHankelMatrix 5 N exampleHankelPosA exampleHankelPosB exampleHankelPosC) k =
      exampleHankelPosFormula k.1 := by
  rw [pinvColL1Vec_ltiHankelMatrix_eq_controllability (by decide : 3 ≤ 5) hN
    isMinimalRealization_exampleHankelPos k, inv_eq_of_mul_eq_one exampleHankelPosC3_mul_inv]
  simp only [vecL1Norm_def, mulVec, dotProduct, Fin.sum_univ_three, exampleHankelPosC3Inv,
    exampleHankelPosA, exampleHankelPosB, exampleHankelPosFormula, diagonal_pow, diagonal_apply,
    Pi.pow_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
    add_zero, zero_add]

private lemma pow_half_le_of_ge_four {k : ℕ} (hk : 4 ≤ k) :
    (1 / 2 : ℝ) ^ k ≤ (625 / 4096) * (4 / 5 : ℝ) ^ k := by
  have h45 : 0 ≤ (4 / 5 : ℝ) ^ k := by positivity
  have hpow : (5 / 8 : ℝ) ^ k ≤ (5 / 8 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hsplit : (1 / 2 : ℝ) ^ k = (5 / 8 : ℝ) ^ k * (4 / 5 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  rw [hsplit]
  exact (mul_le_mul_of_nonneg_right hpow h45).trans_eq (by norm_num)

private lemma exampleHankelPosFormula_eq_of_ge_four {k : ℕ} (hk : 4 ≤ k) :
    exampleHankelPosFormula k =
      135 / 14 * (1 / 10 : ℝ) ^ k - 33 / 2 * (1 / 2 : ℝ) ^ k + 55 / 7 * (4 / 5 : ℝ) ^ k := by
  have h10 : 0 ≤ (1 / 10 : ℝ) ^ k := by positivity
  have h45 : 0 ≤ (4 / 5 : ℝ) ^ k := by positivity
  have h12 := pow_half_le_of_ge_four hk
  have ht1 : 0 ≤ 10 / 7 * (1 / 10 : ℝ) ^ k + (-2 / 3) * (1 / 2 : ℝ) ^ k +
      5 / 21 * (4 / 5 : ℝ) ^ k := by nlinarith
  have ht2 : (-65 / 14) * (1 / 10 : ℝ) ^ k + 15 / 2 * (1 / 2 : ℝ) ^ k +
      (-20 / 7) * (4 / 5 : ℝ) ^ k ≤ 0 := by nlinarith
  have ht3 : 0 ≤ 25 / 7 * (1 / 10 : ℝ) ^ k + (-25 / 3) * (1 / 2 : ℝ) ^ k +
      100 / 21 * (4 / 5 : ℝ) ^ k := by nlinarith
  unfold exampleHankelPosFormula
  rw [abs_of_nonneg ht1, abs_of_nonpos ht2, abs_of_nonneg ht3]
  ring

private lemma exampleHankelPosFormula_anti_of_ge_four {k : ℕ} (hk : 4 ≤ k) :
    exampleHankelPosFormula (k + 1) ≤ exampleHankelPosFormula k := by
  rw [exampleHankelPosFormula_eq_of_ge_four hk, exampleHankelPosFormula_eq_of_ge_four (by omega)]
  have h10 : 0 ≤ (1 / 10 : ℝ) ^ k := by positivity
  have h45 : 0 ≤ (4 / 5 : ℝ) ^ k := by positivity
  have h12 := pow_half_le_of_ge_four hk
  have hdiff :
      (135 / 14 * (1 / 10 : ℝ) ^ k - 33 / 2 * (1 / 2 : ℝ) ^ k + 55 / 7 * (4 / 5 : ℝ) ^ k) -
      (135 / 14 * (1 / 10 : ℝ) ^ (k + 1) - 33 / 2 * (1 / 2 : ℝ) ^ (k + 1) +
        55 / 7 * (4 / 5 : ℝ) ^ (k + 1)) =
      243 / 28 * (1 / 10 : ℝ) ^ k + 11 / 7 * (4 / 5 : ℝ) ^ k - 33 / 4 * (1 / 2 : ℝ) ^ k := by
    simp only [pow_succ]; ring
  nlinarith

/-- **All-realizations invariance and threshold behavior (`ex:hankel_multi_mod`)**: for **any**
realization `(A, b, c)` (minimal or non-minimal, of arbitrary state dimension `d : ℕ`) whose
transfer function equals `1 / ((z - 4/5)(z - 1/2)(z - 1/10))` for large `z`, and for **any**
horizon `N ≥ 20`, the profile `p = pinvColL1Vec _ (ltiHankelMatrix 5 N A b c)` is unimodal,
satisfies `1 < p 9` (`1`-indexed `k = 10`), and remains strictly below `1` for every `k ≥ 10`. -/
theorem exampleHankelPos_all_realizations_unimodal_and_threshold {d N : ℕ} (hN : 20 ≤ N)
    (A : Matrix (Fin d) (Fin d) ℝ) (b c : Fin d → ℝ)
    (htf : ∃ R : ℝ, ∀ z : ℝ, R ≤ z →
      c ⬝ᵥ ((z • (1 : Matrix (Fin d) (Fin d) ℝ) - A)⁻¹ *ᵥ b) =
        1 / ((z - 4 / 5) * (z - 1 / 2) * (z - 1 / 10))) :
    let p := pinvColL1Vec (by omega : 3 ≤ N) (ltiHankelMatrix 5 N A b c)
    IsUnimodalFin p ∧ 1 < p ⟨9, by omega⟩ ∧ ∀ k : Fin N, 10 ≤ k.1 → p k < 1 := by
  obtain ⟨R, hR⟩ := htf
  have himp : ltiImpulseResponse A b c =
      ltiImpulseResponse exampleHankelPosA exampleHankelPosB exampleHankelPosC := by
    refine ltiImpulseResponse_eq_of_transferFunction_eventually_eq ⟨max R 1, fun z hz ↦ ?_⟩
    rw [hR z ((le_max_left R 1).trans hz)]
    have hz1 : 1 ≤ z := (le_max_right R 1).trans hz
    exact (transferFunction_exampleHankelPos (by linarith) (by linarith) (by linarith)).symm
  intro p
  have hp_eq : p = pinvColL1Vec (by omega : 3 ≤ N)
      (ltiHankelMatrix 5 N exampleHankelPosA exampleHankelPosB exampleHankelPosC) :=
    pinvColL1Vec_ltiHankelMatrix_eq_of_ltiImpulseResponse_eq (by omega : 3 ≤ N) himp
  rw [hp_eq]
  refine ⟨⟨⟨4, by omega⟩, IsModeOfFin.of_adjacent (fun i hi hlt ↦ ?_) (fun j hj hle ↦ ?_)⟩,
    ?_, fun k hk ↦ ?_⟩
  · rw [pinvColL1Vec_exampleHankelPos_apply, pinvColL1Vec_exampleHankelPos_apply]
    obtain ⟨k, _⟩ := i
    have hk4 : k < 4 := hlt
    change exampleHankelPosFormula k ≤ exampleHankelPosFormula (k + 1)
    interval_cases k <;> simp [exampleHankelPosFormula] <;> norm_num
  · rw [pinvColL1Vec_exampleHankelPos_apply, pinvColL1Vec_exampleHankelPos_apply]
    exact exampleHankelPosFormula_anti_of_ge_four hle
  · rw [pinvColL1Vec_exampleHankelPos_apply]
    simp only [exampleHankelPosFormula]; norm_num
  · rw [pinvColL1Vec_exampleHankelPos_apply, exampleHankelPosFormula_eq_of_ge_four (by omega)]
    have h10 : (1 / 10 : ℝ) ^ k.1 ≤ (1 / 10 : ℝ) ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h45 : (4 / 5 : ℝ) ^ k.1 ≤ (4 / 5 : ℝ) ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h12 : 0 ≤ (1 / 2 : ℝ) ^ k.1 := by positivity
    linarith [show 135 / 14 * (1 / 10 : ℝ) ^ 10 + 55 / 7 * (4 / 5 : ℝ) ^ 10 < 1 by norm_num]

/-- For the positive-pole transfer function `G(z) = 1 / ((z - 4/5)(z - 1/2)(z - 1/10))` on
`H_{5,20}`, the sequence `p` is in fact unimodal, satisfies `1 < p 9` (`1`-indexed `k = 10`), and
remains strictly below `1` for every `k ≥ 10` (`1`-indexed `k = 11 .. 20`). -/
theorem exampleHankelPos_unimodal_and_threshold :
    let p := pinvColL1Vec (by decide : 3 ≤ 20)
      (ltiHankelMatrix 5 20 exampleHankelPosA exampleHankelPosB exampleHankelPosC)
    IsUnimodalFin p ∧ 1 < p ⟨9, by decide⟩ ∧ ∀ k : Fin 20, 10 ≤ k.1 → p k < 1 :=
  exampleHankelPos_all_realizations_unimodal_and_threshold le_rfl
    exampleHankelPosA exampleHankelPosB exampleHankelPosC
    ⟨1, fun _ hz ↦ transferFunction_exampleHankelPos (by linarith) (by linarith) (by linarith)⟩

/-- Oscillatory diagonal state matrix `diag(-4/5, 1/2, 9/10)` realizing
`G_osc(z) = 1 / ((z + 4/5)(z - 1/2)(z - 9/10))`. -/
noncomputable def exampleHankelOscA : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![-4 / 5, 1 / 2, 9 / 10]

/-- Definitional unfolding of `exampleHankelOscA`. -/
theorem exampleHankelOscA_def :
    exampleHankelOscA = diagonal ![-4 / 5, 1 / 2, 9 / 10] := by rfl

/-- All-ones input vector for the oscillatory-pole 3rd-order realization. -/
def exampleHankelOscB : Fin 3 → ℝ := ![1, 1, 1]

/-- Definitional unfolding of `exampleHankelOscB`. -/
theorem exampleHankelOscB_def : exampleHankelOscB = ![1, 1, 1] := by rfl

/-- Partial-fraction output vector `[100/221, -25/13, 25/17]` for
`G_osc(z) = 1 / ((z + 4/5)(z - 1/2)(z - 9/10))`. -/
noncomputable def exampleHankelOscC : Fin 3 → ℝ := ![100 / 221, -25 / 13, 25 / 17]

/-- Definitional unfolding of `exampleHankelOscC`. -/
theorem exampleHankelOscC_def : exampleHankelOscC = ![100 / 221, -25 / 13, 25 / 17] := by rfl

private noncomputable def exampleHankelOscC3Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![45 / 221, 18 / 13, -10 / 17],
    ![-140 / 221, 5 / 26, 15 / 34],
    ![100 / 221, -25 / 13, 25 / 17]]

private lemma exampleHankelOscC3_mul_inv :
    extControllabilityMatrix 3 exampleHankelOscA exampleHankelOscB * exampleHankelOscC3Inv = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, extControllabilityMatrix_apply,
    exampleHankelOscA, exampleHankelOscB, exampleHankelOscC3Inv, diagonal_pow, mulVec_diagonal,
    Pi.pow_apply, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `(exampleHankelOscA, exampleHankelOscB, exampleHankelOscC)` is a minimal realization. -/
theorem isMinimalRealization_exampleHankelOsc :
    IsMinimalRealization exampleHankelOscA exampleHankelOscB exampleHankelOscC := by
  rw [isMinimalRealization_iff, isControllableVec_iff, isObservableVec_iff]
  refine ⟨det_ne_zero_of_mul_eq_one exampleHankelOscC3_mul_inv, ?_⟩
  rw [Matrix.det_fin_three]
  simp only [extObservabilityMatrix_apply, exampleHankelOscA, exampleHankelOscC, diagonal_transpose,
    diagonal_pow, mulVec_diagonal, Pi.pow_apply]
  norm_num

/-- Transfer-function identity `c (z I - A)⁻¹ b = 1 / ((z + 4/5)(z - 1/2)(z - 9/10))` for
`(exampleHankelOscA, exampleHankelOscB, exampleHankelOscC)` away from `{-4/5, 1/2, 9/10}`. -/
theorem transferFunction_exampleHankelOsc {z : ℝ} (hz1 : z ≠ -4 / 5) (hz2 : z ≠ 1 / 2)
    (hz3 : z ≠ 9 / 10) :
    exampleHankelOscC ⬝ᵥ
        ((z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - exampleHankelOscA)⁻¹ *ᵥ exampleHankelOscB) =
      1 / ((z + 4 / 5) * (z - 1 / 2) * (z - 9 / 10)) := by
  have h1 : z + 4 / 5 ≠ 0 := by intro h; apply hz1; linarith
  have h2 : z - 1 / 2 ≠ 0 := sub_ne_zero.mpr hz2
  have h3 : z - 9 / 10 ≠ 0 := sub_ne_zero.mpr hz3
  have h1' : z - (-4 / 5 : ℝ) ≠ 0 := by rwa [show z - (-4 / 5 : ℝ) = z + 4 / 5 by ring]
  rw [exampleHankelOscA, exampleHankelOscB, exampleHankelOscC,
    dotProduct_inv_smul_sub_diagonal3 h1' h2 h3,
    show z - (-4 / 5 : ℝ) = z + 4 / 5 by ring]
  symm
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero h1 h2) h3)]
  calc (1 : ℝ)
      = 100 / 221 * ((z + 4 / 5)⁻¹ * (z + 4 / 5) * ((z - 1 / 2) * (z - 9 / 10))) +
          (-25 / 13) * ((z - 1 / 2)⁻¹ * (z - 1 / 2) * ((z + 4 / 5) * (z - 9 / 10))) +
          25 / 17 * ((z - 9 / 10)⁻¹ * (z - 9 / 10) * ((z + 4 / 5) * (z - 1 / 2))) := by
        rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, inv_mul_cancel₀ h3]; ring
    _ = _ := by ring

private lemma pinvColL1Vec_exampleHankelOsc_apply (k : Fin 20) :
    pinvColL1Vec (by decide : 3 ≤ 20)
        (ltiHankelMatrix 5 20 exampleHankelOscA exampleHankelOscB exampleHankelOscC) k =
      |45 / 221 * (-4 / 5 : ℝ) ^ k.1 + 18 / 13 * (1 / 2 : ℝ) ^ k.1 +
          (-10 / 17) * (9 / 10 : ℝ) ^ k.1| +
      |(-140 / 221) * (-4 / 5 : ℝ) ^ k.1 + 5 / 26 * (1 / 2 : ℝ) ^ k.1 +
          15 / 34 * (9 / 10 : ℝ) ^ k.1| +
      |100 / 221 * (-4 / 5 : ℝ) ^ k.1 + (-25 / 13) * (1 / 2 : ℝ) ^ k.1 +
          25 / 17 * (9 / 10 : ℝ) ^ k.1| := by
  rw [pinvColL1Vec_ltiHankelMatrix_eq_controllability (by decide : 3 ≤ 5) (by decide : 3 ≤ 20)
    isMinimalRealization_exampleHankelOsc k, inv_eq_of_mul_eq_one exampleHankelOscC3_mul_inv]
  simp only [vecL1Norm_def, mulVec, dotProduct, Fin.sum_univ_three, exampleHankelOscC3Inv,
    exampleHankelOscA, exampleHankelOscB, diagonal_pow, diagonal_apply, Pi.pow_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
    add_zero, zero_add]

/-- For the oscillatory 3rd-order realization `G_osc(z) = 1 / ((z + 4/5)(z - 1/2)(z - 9/10))`,
the profile `p_osc` on `H_{5,20}` is not unimodal (`¬ IsUnimodalFin p_osc`), drops strictly below
`1` at `k = 9` (`0`-indexed `8`), rises strictly back above `1` at `k = 10` (`0`-indexed `9`),
and drops strictly below `1` again at `k = 11` (`0`-indexed `10`). -/
theorem exampleHankelOsc_not_unimodal_and_crossings :
    let p := pinvColL1Vec (by decide : 3 ≤ 20)
      (ltiHankelMatrix 5 20 exampleHankelOscA exampleHankelOscB exampleHankelOscC)
    ¬ IsUnimodalFin p ∧ p ⟨8, by decide⟩ < 1 ∧ 1 < p ⟨9, by decide⟩ ∧
      p ⟨10, by decide⟩ < 1 := by
  intro p
  have hp8 : p ⟨8, by decide⟩ < 1 := by
    dsimp only [p]; rw [pinvColL1Vec_exampleHankelOsc_apply]; norm_num
  have hp9 : 1 < p ⟨9, by decide⟩ := by
    dsimp only [p]; rw [pinvColL1Vec_exampleHankelOsc_apply]; norm_num
  have hp10 : p ⟨10, by decide⟩ < 1 := by
    dsimp only [p]; rw [pinvColL1Vec_exampleHankelOsc_apply]; norm_num
  have hp3 : 1 < p ⟨3, by decide⟩ := by
    dsimp only [p]; rw [pinvColL1Vec_exampleHankelOsc_apply]; norm_num
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, hp8, hp9, hp10⟩
  by_cases hle : m ≤ ⟨8, by decide⟩
  · have hanti := hm.anti_right hle (by decide : (⟨8, by decide⟩ : Fin 20) ≤ ⟨9, by decide⟩)
    linarith
  · push Not at hle
    have hmono := hm.mono_left (by decide : (⟨3, by decide⟩ : Fin 20) ≤ ⟨8, by decide⟩) hle.le
    linarith

end HankelExamples

/-! ### Section 2: Non-Square `3 × 6` Totally Positive Hankel Matrix -/

section RectHankelExample

/-- Diagonal state matrix `diag(1/10, 2/10, 3/10, 4/10)` for the `3 × 6` Hankel matrix. -/
noncomputable def exampleRectHankelA : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![1 / 10, 2 / 10, 3 / 10, 4 / 10]

/-- Definitional unfolding of `exampleRectHankelA`. -/
theorem exampleRectHankelA_def :
    exampleRectHankelA = diagonal ![1 / 10, 2 / 10, 3 / 10, 4 / 10] := by rfl

/-- All-ones vector `1_4` used for both `b` and `c` in the `3 × 6` Hankel matrix. -/
def exampleRectHankelOnes : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Definitional unfolding of `exampleRectHankelOnes`. -/
theorem exampleRectHankelOnes_def : exampleRectHankelOnes = ![1, 1, 1, 1] := by rfl

/-- The `3 × 6` Hankel matrix `H_{3,6}(diag(0.1, 0.2, 0.3, 0.4), 1_4, 1_4)`. -/
noncomputable def exampleRectHankelMatrix : Matrix (Fin 3) (Fin 6) ℝ :=
  ltiHankelMatrix 3 6 exampleRectHankelA exampleRectHankelOnes exampleRectHankelOnes

/-- Definitional unfolding of `exampleRectHankelMatrix`. -/
theorem exampleRectHankelMatrix_def :
    exampleRectHankelMatrix =
      ltiHankelMatrix 3 6 exampleRectHankelA exampleRectHankelOnes exampleRectHankelOnes := by rfl

private lemma exampleRectHankelOnes_eq : exampleRectHankelOnes = fun _ ↦ (1 : ℝ) := by
  ext i
  fin_cases i <;> rfl

private lemma isTotallyPositive_vandermonde_rectHankel (N : ℕ) :
    (vandermondeRect ![1 / 10, 2 / 10, 3 / 10, 4 / 10] :
      Matrix (Fin 4) (Fin N) ℝ).IsTotallyPositive := by
  refine Matrix.isTotallyPositive_vandermondeRect (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · fin_cases i <;> norm_num
  · (fin_cases i <;> fin_cases j <;> simp at hij ⊢); all_goals norm_num

/-- Total positivity (`STP_3`) of the `3 × 4` observability factor `O^3(A, c)`. -/
theorem isTotallyPositive_extObservability_exampleRectHankel :
    (extObservabilityMatrix 3 exampleRectHankelA exampleRectHankelOnes).IsTotallyPositive := by
  rw [extObservabilityMatrix_def, exampleRectHankelA, diagonal_transpose,
    exampleRectHankelOnes_eq, extControllabilityMatrix_diagonal_ones]
  exact (isTotallyPositive_vandermonde_rectHankel 3).transpose

/-- Total positivity (`STP_4`, hence `STP_3`) of the `4 × 6` controllability factor `C^6(A, b)`. -/
theorem isTotallyPositive_extControllability_exampleRectHankel :
    (extControllabilityMatrix 6 exampleRectHankelA exampleRectHankelOnes).IsTotallyPositive := by
  rw [exampleRectHankelA, exampleRectHankelOnes_eq, extControllabilityMatrix_diagonal_ones]
  exact isTotallyPositive_vandermonde_rectHankel 6

/-- Total positivity (`STP_3`) of the non-square `3 × 6` Hankel matrix `exampleRectHankelMatrix`. -/
theorem isTotallyPositive_exampleRectHankelMatrix :
    exampleRectHankelMatrix.IsTotallyPositive := by
  rw [exampleRectHankelMatrix_def, ltiHankelMatrix_def]
  exact Matrix.IsTotallyPositive.mul (by decide : min 3 6 ≤ 4)
    isTotallyPositive_extObservability_exampleRectHankel
    isTotallyPositive_extControllability_exampleRectHankel

private noncomputable def exampleRectHankelExplicit : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of ![![4, 1, 3 / 10, 1 / 10, 177 / 5000, 13 / 1000],
    ![1, 3 / 10, 1 / 10, 177 / 5000, 13 / 1000, 489 / 100000],
    ![3 / 10, 1 / 10, 177 / 5000, 13 / 1000, 489 / 100000, 187 / 100000]]

private lemma exampleRectHankelMatrix_eq_explicit :
    exampleRectHankelMatrix = exampleRectHankelExplicit := by
  ext i j
  rw [exampleRectHankelMatrix, ltiHankelMatrix_apply]
  simp only [exampleRectHankelA, exampleRectHankelOnes, exampleRectHankelExplicit, diagonal_pow,
    mulVec_diagonal, Pi.pow_apply, dotProduct, Fin.sum_univ_four, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

private noncomputable def exampleRectHankelDiffExplicit : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![-3, -7 / 10, -1 / 5],
    ![-7 / 10, -1 / 5, -323 / 5000],
    ![-1 / 5, -323 / 5000, -112 / 5000],
    ![-323 / 5000, -112 / 5000, -811 / 100000],
    ![-112 / 5000, -811 / 100000, -302 / 100000]]

private lemma rowForwardDiff_exampleRectHankelMatrix_eq :
    rowForwardDiff exampleRectHankelMatrixᵀ = exampleRectHankelDiffExplicit := by
  ext i j
  rw [exampleRectHankelMatrix_eq_explicit, rowForwardDiff_apply, transpose_apply, transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [exampleRectHankelExplicit, exampleRectHankelDiffExplicit] <;> norm_num

/-- Strict `3`-sign consistency (and hence `3`-sign consistency `SC_3`) of
`rowForwardDiff exampleRectHankelMatrixᵀ`. -/
theorem isStrictlySignConsistent_rowForwardDiff_exampleRectHankelMatrix :
    (rowForwardDiff exampleRectHankelMatrixᵀ).IsStrictlySignConsistent 3 := by
  rw [Matrix.isStrictlySignConsistent_fin_iff _ (by decide : 3 ≤ min (6 - 1) 3)]
  refine Or.inr fun I J ↦ ?_
  have hJ : (J : Fin 3 → Fin 3) = id := coe_orderEmbedding_fin_self J
  have hI01 : (I 0).1 < (I 1).1 := I.strictMono (by decide : (0 : Fin 3) < 1)
  have hI12 : (I 1).1 < (I 2).1 := I.strictMono (by decide : (1 : Fin 3) < 2)
  rw [rectCompoundMatrix_apply, rowForwardDiff_exampleRectHankelMatrix_eq]
  change ((exampleRectHankelDiffExplicit.submatrix I J).det) < 0
  rw [hJ, Matrix.det_fin_three]
  simp only [submatrix_apply, id_eq]
  rcases h0 : I 0 with ⟨i0, hi0⟩
  rcases h1 : I 1 with ⟨i1, hi1⟩
  rcases h2 : I 2 with ⟨i2, hi2⟩
  rw [h0] at hI01
  rw [h1] at hI01 hI12
  rw [h2] at hI12
  dsimp only at hI01 hI12
  interval_cases i0 <;> interval_cases i1 <;> interval_cases i2 <;>
    first | omega | (simp [exampleRectHankelDiffExplicit]; norm_num)

/-- `3`-sign consistency (`SC_3`) of `rowForwardDiff exampleRectHankelMatrixᵀ`. -/
theorem isSignConsistent_rowForwardDiff_exampleRectHankelMatrix :
    (rowForwardDiff exampleRectHankelMatrixᵀ).IsSignConsistent 3 :=
  isStrictlySignConsistent_rowForwardDiff_exampleRectHankelMatrix.isSignConsistent

/-- Full column rank `rk(Δ(Vᵀ)) = 3` for `exampleRectHankelMatrix`. -/
theorem rank_rowForwardDiff_exampleRectHankelMatrix :
    (rowForwardDiff exampleRectHankelMatrixᵀ).rank = 3 := by
  rw [Matrix.rank_eq_card_left_iff_rectCompoundMatrix_ne_zero _ (by decide : 3 ≤ 6 - 1)]
  intro hzero
  let I₀ : Fin 3 ↪o Fin (6 - 1) :=
    OrderEmbedding.ofStrictMono (Fin.castLE (by decide : 3 ≤ 6 - 1)) fun _ _ h ↦ h
  let J₀ : Fin 3 ↪o Fin 3 := (OrderIso.refl (Fin 3)).toOrderEmbedding
  have hneg := (Matrix.isStrictlySignConsistent_fin_iff _ (by decide : 3 ≤ min (6 - 1) 3)).mp
    isStrictlySignConsistent_rowForwardDiff_exampleRectHankelMatrix
  rcases hneg with hpos | hneg'
  · have hlt := hpos I₀ J₀
    rw [hzero] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  · have hlt := hneg' I₀ J₀
    rw [hzero] at hlt
    exact lt_irrefl (0 : ℝ) hlt

private noncomputable def exampleRectHankelLeadInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![31 / 4, -135 / 2, 125],
    ![-135 / 2, 645, -1250],
    ![125, -1250, 2500]]

private lemma exampleRectHankelLead_mul_inv :
    (exampleRectHankelMatrix.submatrix id (Fin.castLE (by decide : 3 ≤ 6))) *
      exampleRectHankelLeadInv = 1 := by
  rw [exampleRectHankelMatrix_eq_explicit]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, submatrix_apply, id_eq,
    exampleRectHankelExplicit, exampleRectHankelLeadInv, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact evaluation of `pinvColL1Vec` on `exampleRectHankelMatrix`. -/
theorem pinvColL1Vec_exampleRectHankelMatrix :
    pinvColL1Vec (by decide : 3 ≤ 6) exampleRectHankelMatrix =
      ![1, 1, 1, 371 / 400, 5251 / 10000, 2023 / 8000] := by
  ext k
  rw [pinvColL1Vec_apply, pinv_eq_of_mul_eq_one exampleRectHankelLead_mul_inv,
    exampleRectHankelMatrix_eq_explicit]
  simp only [vecL1Norm_def, mulVec, dotProduct, Fin.sum_univ_three, exampleRectHankelLeadInv,
    exampleRectHankelExplicit, Matrix.of_apply]
  fin_cases k <;> norm_num

/-- Unimodality of `pinvColL1Vec` on `exampleRectHankelMatrix`. -/
theorem isUnimodalFin_pinvColL1Vec_exampleRectHankelMatrix :
    IsUnimodalFin (pinvColL1Vec (by decide : 3 ≤ 6) exampleRectHankelMatrix) := by
  rw [pinvColL1Vec_exampleRectHankelMatrix]
  refine ⟨⟨2, by decide⟩, IsModeOfFin.of_adjacent (fun i hi hlt ↦ ?_) (fun j hj hle ↦ ?_)⟩
  · fin_cases i <;> simp at hlt hi ⊢
  · (fin_cases j <;> simp at hle hj ⊢); all_goals norm_num

end RectHankelExample

end Papers.arxiv_2503_19126
