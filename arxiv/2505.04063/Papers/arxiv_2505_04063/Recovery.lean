module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.TSVD

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local Optimality, Dual Certificate Impossibility, and Recovery Refutation (`arXiv:2505.04063v1`)

This module formalizes the deterministic recovery theory and establishes the Case-2 refutation
of the main exact-recovery claim of Zheng–Lou–Tian–Wang (`arXiv:2505.04063v1`):

* **First-order directional lower bounds**: `lemma_S6_lowerbound_l1` and
  `lemma_S6_lowerbound_nuclear` bound `‖E₀ - t • Z‖₁` and `‖L₀ + t • Z‖_*` linearly from below.
* **Dual certificate system (S.14) and tangent-normal estimate**: `IsDualCertS14` defines system
  `(S.14)` and `lemma_S7_part_g` proves the associated lower bound `(S.20)` on
  `λ a ‖L₀‖_F + b`.
* **Infeasibility for `E₀ ≠ 0` and deterministic local minimality**:
  `dualCertS14_impossible_of_ne_zero` proves that system `(S.14)` has no solution whenever
  `E₀ ≠ 0` and `r ≥ 1` under the stated parameter lower bound on `λ`; `theorem_S1_ptpo` proves
  the full deterministic local optimality result for all `(L₀, E₀)` admitting a solution to
  `(S.14)` (vacuously when `E₀ ≠ 0`, and via a uniform directional derivative lower bound on
  `[0, tBar]` when `E₀ = 0`); and `dualCertS14_nonvacuous_at_zero` exhibits a `128 × 128 × 1`
  rank-`1` realization at `E₀ = 0`.
* **Refutation and standing-hypothesis non-vacuity of the main recovery claim**:
  `theorem_1_refuted` proves `¬ IsLocalMinTNF lam L₀ E₀` whenever `E₀ ≠ 0`, `r ≥ 1`, and `lam`
  meets the lower bound of the stated interval, by perturbing `(L₀, E₀)` along a single nonzero
  entry of `E₀`. `theorem_1_standing_nonvacuous` explicitly constructs a `128 × 128 × 1` rank-`1`
  tensor pair `(L₀, E₀)` satisfying all standing and local hypotheses of the recovery theorem
  simultaneously with `¬ IsLocalMinTNF lam L₀ E₀`.

## Main declarations

* `lemma_S6_lowerbound_l1`, `lemma_S6_lowerbound_nuclear`
* `IsDualCertS14`, `isDualCertS14_def`, `lemma_S7_part_g`
* `dualCertS14_impossible_of_ne_zero`, `theorem_S1_ptpo`, `dualCertS14_nonvacuous_at_zero`
* `theorem_1_refuted`, `theorem_1_standing_nonvacuous`

## Source correspondence

Corresponds to `arxiv_manuscript.tex` (`arXiv:2505.04063v1`):
* `\label{lem:lowerbound_2term}` (eqs. `(ineq:lowerbound)`–`(eq:ab)`): `lemma_S6_lowerbound_l1`,
  `lemma_S6_lowerbound_nuclear`.
* `\label{con:ptcondition1}`, `\label{le:part_g}` (eq. `(eq:t4)`): `IsDualCertS14`,
  `isDualCertS14_def`, `lemma_S7_part_g`.
* `\label{thm:PtPo}` (eqs. `(con:ptcondition1)`–`(equ:LZE)`): `dualCertS14_impossible_of_ne_zero`,
  `theorem_S1_ptpo`, `dualCertS14_nonvacuous_at_zero`.
* `\label{thm:TRPCA1}` (eq. `(inequality:rankTRPCA)`): `theorem_1_refuted`,
  `theorem_1_standing_nonvacuous`.

## Formalization Notes

* `\label{thm:TRPCA1}` is false whenever `E₀ ≠ 0` (`γ > 0`, `m = 2 γ n₁ n₂ n₃ ≥ 1`) and `r ≥ 1`:
  perturbing along a single entry `(k₀, i₀, j₀) ∈ supp(E₀)` strictly decreases the TNF objective
  whenever `lam > (1 + √r) / ‖L₀‖_F`, while the theorem's interval enforces
  `lam > 2 √(6 r) / ‖L₀‖_F`.
* Dual certificate system `(con:ptcondition1)` (`IsDualCertS14`) has no solution when `E₀ ≠ 0` and
  `r ≥ 1` under the stated parameter lower bound (`dualCertS14_impossible_of_ne_zero`).
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix
open Matrix

/-! ### Private Support, Projection, and Parameter Helpers -/

section PrivateHelpers

private lemma projSupport_sub {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (A B : Tensor3 n₁ n₂ n₃) :
    projSupport Ω (A - B) = projSupport Ω A - projSupport Ω B := by
  ext k i j; simp only [projSupport_apply, Pi.sub_apply, Matrix.sub_apply]; split_ifs <;> ring

private lemma projSupport_smul {n₁ n₂ n₃ : ℕ}
    (Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)) (c : ℝ) (A : Tensor3 n₁ n₂ n₃) :
    projSupport Ω (c • A) = c • projSupport Ω A := by
  ext k i j
  simp only [projSupport_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma projSupport_self_tensorSupport {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) :
    projSupport (tensorSupport E) E = E := by
  ext k i j; rw [projSupport_apply]
  split_ifs with h
  · rfl
  · rw [mem_tensorSupport, not_not] at h; exact h.symm

private lemma projSupport_compl_tensorSupport {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) :
    projSupport (tensorSupport E)ᶜ E = 0 := by
  ext k i j; rw [projSupport_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs with h
  · rw [Finset.mem_compl, mem_tensorSupport, not_not] at h; exact h
  · rfl

private lemma projSupport_self_tensorSign {n₁ n₂ n₃ : ℕ} (E : Tensor3 n₁ n₂ n₃) :
    projSupport (tensorSupport E) (tensorSign E) = tensorSign E := by
  ext k i j; rw [projSupport_apply, tensorSign_apply]
  split_ifs with h hpos hneg <;> try rfl
  · rw [mem_tensorSupport, not_not] at h; linarith
  · rw [mem_tensorSupport, not_not] at h; linarith

private lemma projSupport_univ_eq {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    projSupport (Finset.univ : Finset (Fin n₃ × Fin n₁ × Fin n₂)) A = A := by
  ext k i j; simp [projSupport_apply]

private lemma projSupport_empty_eq {n₁ n₂ n₃ : ℕ} (A : Tensor3 n₁ n₂ n₃) :
    projSupport (∅ : Finset (Fin n₃ × Fin n₁ × Fin n₂)) A = 0 := by
  ext k i j; simp [projSupport_apply]

private lemma tensorSupport_zero {n₁ n₂ n₃ : ℕ} :
    tensorSupport (0 : Tensor3 n₁ n₂ n₃) = ∅ := by
  ext ⟨k, i, j⟩; simp [mem_tensorSupport]

private lemma tensorSign_zero {n₁ n₂ n₃ : ℕ} :
    tensorSign (0 : Tensor3 n₁ n₂ n₃) = 0 := by
  ext k i j; simp [tensorSign_apply]

private lemma projT_eq_zero_of_tMul_eq_zero {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃} {J : Tensor3 n₁ n₂ n₃}
    (hUJ : tMul (tTranspose U) J = 0) (hJV : tMul J V = 0) :
    projT U V J = 0 := by
  have h1 : tMul (tMul U (tTranspose U)) J = 0 := by rw [tMul_assoc, hUJ, tMul_zero]
  have h2 : tMul J (tMul V (tTranspose V)) = 0 := by rw [← tMul_assoc, hJV, zero_tMul]
  rw [projT_def, h1, h2, zero_tMul, add_zero, sub_zero]

private lemma projTPerp_self_tMul_tTranspose {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) :
    projTPerp U V (tMul U (tTranspose V)) = 0 := by
  rw [projTPerp_def, projT_self_tMul_tTranspose hU hV, sub_self]

private lemma projTPerp_sub {n₁ n₂ n₃ r : ℕ}
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) (A B : Tensor3 n₁ n₂ n₃) :
    projTPerp U V (A - B) = projTPerp U V A - projTPerp U V B := by
  simp only [projTPerp_def, projT_sub]; abel

private lemma projT_zero {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃) :
    projT U V 0 = 0 := by
  rw [projT_def, tMul_zero, zero_tMul, add_zero, sub_zero]

private lemma tensorNuclearNorm_projTPerp_le {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V) (Z : Tensor3 n₁ n₂ n₃) :
    tensorNuclearNorm (projTPerp U V Z) ≤ tensorNuclearNorm Z := by
  obtain ⟨G, hG, hGZ⟩ := exists_dual_witness_tensorNuclearNorm (projTPerp U V Z)
  calc tensorNuclearNorm (projTPerp U V Z)
      = tFrobInner G (projTPerp U V Z) := hGZ.symm
    _ = tFrobInner (projTPerp U V G) Z := (tFrobInner_projTPerp_left U V G Z).symm
    _ ≤ tensorSpectralNorm (projTPerp U V G) * tensorNuclearNorm Z :=
        tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm _ _
    _ ≤ tensorSpectralNorm G * tensorNuclearNorm Z :=
        mul_le_mul_of_nonneg_right (tensorSpectralNorm_projTPerp_le hU hV G)
          (tensorNuclearNorm_nonneg Z)
    _ ≤ 1 * tensorNuclearNorm Z := mul_le_mul_of_nonneg_right hG (tensorNuclearNorm_nonneg Z)
    _ = tensorNuclearNorm Z := one_mul _

private lemma tFrobInner_unitTensor_right {n₁ n₂ n₃ : ℕ}
    (A : Tensor3 n₁ n₂ n₃) (i₀ : Fin n₁) (j₀ : Fin n₂) (k₀ : Fin n₃) :
    tFrobInner A (unitTensor i₀ j₀ k₀) = A k₀ i₀ j₀ := by
  rw [tFrobInner_def, Finset.sum_eq_single k₀]
  · rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [unitTensor_apply]
      · intro j _ hj; simp [unitTensor_apply, hj]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [unitTensor_apply, hi]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro k _ hk
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [unitTensor_apply, hk]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma projSupport_unitTensor_of_mem {n₁ n₂ n₃ : ℕ}
    {Ω : Finset (Fin n₃ × Fin n₁ × Fin n₂)}
    {i₀ : Fin n₁} {j₀ : Fin n₂} {k₀ : Fin n₃} (hmem : (k₀, i₀, j₀) ∈ Ω) :
    projSupport Ω (unitTensor i₀ j₀ k₀) = unitTensor i₀ j₀ k₀ := by
  ext k i j; rw [projSupport_apply, unitTensor_apply]
  split_ifs with h1 h2 h2 <;> try rfl
  rcases h2 with ⟨rfl, rfl, rfl⟩; exact absurd hmem h1

private lemma tensorNuclearNorm_le_sqrt_mul_tFrobNorm_of_isSkinnyTSVD {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD L₀ U S V) :
    tensorNuclearNorm L₀ ≤ Real.sqrt (r : ℝ) * tFrobNorm L₀ := by
  rcases (isSkinnyTSVD_def _ _ _ _).mp hTSVD with ⟨hU, hV, -, -, -⟩
  calc tensorNuclearNorm L₀
      = tFrobInner (tMul U (tTranspose V)) L₀ :=
        (tFrobInner_tMul_tTranspose_eq_tensorNuclearNorm hTSVD).symm
    _ ≤ |tFrobInner (tMul U (tTranspose V)) L₀| := le_abs_self _
    _ ≤ tFrobNorm (tMul U (tTranspose V)) * tFrobNorm L₀ := abs_tFrobInner_le_tFrobNorm_mul _ _
    _ = Real.sqrt (r : ℝ) * tFrobNorm L₀ := by rw [tFrobNorm_tMul_tTranspose_eq_sqrt hU hV]

private lemma tFrobInner_smul_left {n₁ n₂ n₃ : ℕ} (c : ℝ) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (c • A) B = c * tFrobInner A B := by
  rw [← inner_toVec, toVec_smul, real_inner_smul_left, inner_toVec]

private lemma tFrobInner_smul_right {n₁ n₂ n₃ : ℕ} (c : ℝ) (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner A (c • B) = c * tFrobInner A B := by
  rw [tFrobInner_comm, tFrobInner_smul_left, tFrobInner_comm]

private lemma tFrobInner_neg_left {n₁ n₂ n₃ : ℕ} (A B : Tensor3 n₁ n₂ n₃) :
    tFrobInner (-A) B = -tFrobInner A B := by
  simpa using tFrobInner_smul_left (-1) A B

private lemma exists_nonzero_entry_of_ne_zero {n₁ n₂ n₃ : ℕ} {E : Tensor3 n₁ n₂ n₃} (hE : E ≠ 0) :
    ∃ (k₀ : Fin n₃) (i₀ : Fin n₁) (j₀ : Fin n₂), E k₀ i₀ j₀ ≠ 0 := by
  by_contra h; push Not at h; exact hE (by ext k i j; exact h k i j)

private lemma abs_tensorSign_eq_one {n₁ n₂ n₃ : ℕ} {E₀ : Tensor3 n₁ n₂ n₃}
    {k₀ : Fin n₃} {i₀ : Fin n₁} {j₀ : Fin n₂} (hE : E₀ k₀ i₀ j₀ ≠ 0) :
    |tensorSign E₀ k₀ i₀ j₀| = 1 ∧ tensorSign E₀ k₀ i₀ j₀ * tensorSign E₀ k₀ i₀ j₀ = 1 := by
  rw [tensorSign_apply]
  rcases lt_trichotomy (E₀ k₀ i₀ j₀) 0 with hneg | hzero | hpos
  · have hnot : ¬ 0 < E₀ k₀ i₀ j₀ := not_lt.mpr hneg.le; simp [hnot, hneg]
  · exact absurd hzero hE
  · simp [hpos]

private lemma tensorL1Norm_sub_smul_unitTensor {n₁ n₂ n₃ : ℕ}
    {E₀ : Tensor3 n₁ n₂ n₃} {k₀ : Fin n₃} {i₀ : Fin n₁} {j₀ : Fin n₂}
    (hE : E₀ k₀ i₀ j₀ ≠ 0) {t : ℝ} (htE : t ≤ |E₀ k₀ i₀ j₀|) :
    tensorL1Norm (E₀ - t • (tensorSign E₀ k₀ i₀ j₀ • unitTensor i₀ j₀ k₀)) =
      tensorL1Norm E₀ - t := by
  set s : ℝ := tensorSign E₀ k₀ i₀ j₀
  have hsingle :
      tensorL1Norm (E₀ - t • (s • unitTensor i₀ j₀ k₀)) - tensorL1Norm E₀ =
        |E₀ k₀ i₀ j₀ - t * s| - |E₀ k₀ i₀ j₀| := by
    simp only [tensorL1Norm_def, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp [Pi.sub_apply, Matrix.sub_apply, unitTensor_apply]
        · intro j _ hj; simp [Pi.sub_apply, Matrix.sub_apply, unitTensor_apply, hj]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [Pi.sub_apply, Matrix.sub_apply, unitTensor_apply, hi]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro k _ hk
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [Pi.sub_apply, Matrix.sub_apply, unitTensor_apply, hk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hterm : |E₀ k₀ i₀ j₀ - t * s| - |E₀ k₀ i₀ j₀| = -t := by
    dsimp [s]; rw [tensorSign_apply]
    rcases lt_trichotomy (E₀ k₀ i₀ j₀) 0 with hneg | hzero | hpos
    · have hnot : ¬ 0 < E₀ k₀ i₀ j₀ := not_lt.mpr hneg.le
      simp only [hnot, hneg, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]
      rw [abs_of_neg hneg] at htE
      rw [abs_of_nonpos (by linarith), abs_of_neg hneg]; ring
    · exact absurd hzero hE
    · simp only [hpos, ↓reduceIte, mul_one]
      rw [abs_of_pos hpos] at htE
      rw [abs_of_nonneg (by linarith), abs_of_pos hpos]; ring
  linarith

private lemma param_lower_bound_facts {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ : Tensor3 n₁ n₂ n₃} {γ lam : ℝ}
    (hγ0 : 0 ≤ γ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hwell : 2 * Real.sqrt 6 <
      (n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀)
    (hr1 : 1 ≤ r)
    (hlam : 2 * Real.sqrt (6 * r) * ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) /
      ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ -
        2 * Real.sqrt 6) ≤ lam) :
    0 < (n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 ∧
    0 < tFrobNorm L₀ ∧
    0 < lam ∧
    2 * Real.sqrt (6 * r) < lam * tFrobNorm L₀ ∧
    (3 / 2 : ℝ) < lam * (tFrobNorm L₀ - ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)⁻¹) ∧
    Real.sqrt (r : ℝ) < lam * (tFrobNorm L₀ / 2 - ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)⁻¹) := by
  have hn1pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn2pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hn3pos : (0 : ℝ) < n₃ := Nat.cast_pos.mpr (NeZero.pos n₃)
  set N : ℝ := (n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2
  have hNpos : 0 < N := by positivity
  have hsqrt12_le : Real.sqrt (1 - 2 * γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hdenom : 0 < N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ - 2 * Real.sqrt 6 := sub_pos.mpr hwell
  have hLpos : 0 < tFrobNorm L₀ := by
    by_contra hle
    have h0 : tFrobNorm L₀ = 0 := le_antisymm (not_lt.mp hle) (tFrobNorm_nonneg L₀)
    rw [h0, mul_zero] at hwell
    linarith [show (0 : ℝ) < 2 * Real.sqrt 6 by positivity]
  have hsqrt6_gt2 : 2 < 2 * Real.sqrt 6 := by
    have hsq : (2 : ℝ) ^ 2 < (2 * Real.sqrt 6) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr1)
  have h6r_pos : 0 < 2 * Real.sqrt (6 * r) := by positivity
  have hmul_le : N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ ≤ N * tFrobNorm L₀ := by
    simpa [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt12_le hNpos.le) hLpos.le
  have hden_lt_NL2 :
      N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ - 2 * Real.sqrt 6 < N * tFrobNorm L₀ - 2 := by
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos (mul_pos h6r_pos hNpos) hdenom) hlam
  have hlam_L : 2 * Real.sqrt (6 * r) < lam * tFrobNorm L₀ := by
    have h1 : 2 * Real.sqrt (6 * r) * (N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ - 2 * Real.sqrt 6) <
        2 * Real.sqrt (6 * r) * (N * tFrobNorm L₀) :=
      mul_lt_mul_of_pos_left (by linarith) h6r_pos
    have h3 : 2 * Real.sqrt (6 * r) <
        2 * Real.sqrt (6 * r) * N /
          (N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ - 2 * Real.sqrt 6) * tFrobNorm L₀ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hdenom]; linarith
    exact h3.trans_le (mul_le_mul_of_nonneg_right hlam hLpos.le)
  have h6r_ge : 2 * Real.sqrt 6 ≤ 2 * Real.sqrt (6 * r) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      linarith)) (by norm_num)
  have hlam_sub1 : (3 / 2 : ℝ) < lam * (tFrobNorm L₀ - N⁻¹) := by
    have hsubpos : 0 < tFrobNorm L₀ - N⁻¹ := by
      rw [sub_pos, inv_lt_iff_one_lt_mul₀ hNpos]; linarith
    have h1 : 2 * Real.sqrt (6 * r) <
        2 * Real.sqrt (6 * r) * N /
          (N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ - 2 * Real.sqrt 6) * (tFrobNorm L₀ - N⁻¹) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hdenom]
      have hmul : 2 * Real.sqrt (6 * r) * N * (tFrobNorm L₀ - N⁻¹) =
          2 * Real.sqrt (6 * r) * (N * tFrobNorm L₀ - 1) := by field_simp [hNpos.ne']
      rw [hmul]
      exact mul_lt_mul_of_pos_left (by linarith) h6r_pos
    have h2 := mul_le_mul_of_nonneg_right hlam hsubpos.le
    linarith [hsqrt6_gt2, h6r_ge, h1, h2]
  have hlam_sub2 : Real.sqrt (r : ℝ) < lam * (tFrobNorm L₀ / 2 - N⁻¹) := by
    have hsubpos : 0 < tFrobNorm L₀ / 2 - N⁻¹ := by
      have : N * (tFrobNorm L₀ / 2 - N⁻¹) = (N * tFrobNorm L₀ - 2) / 2 := by
        field_simp [hNpos.ne']
      nlinarith
    have h1 : Real.sqrt (6 * r) <
        2 * Real.sqrt (6 * r) * N /
          (N * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ - 2 * Real.sqrt 6) *
            (tFrobNorm L₀ / 2 - N⁻¹) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hdenom]
      have hmul : 2 * Real.sqrt (6 * r) * N * (tFrobNorm L₀ / 2 - N⁻¹) =
          Real.sqrt (6 * r) * (N * tFrobNorm L₀ - 2) := by field_simp [hNpos.ne']
      rw [hmul]
      exact mul_lt_mul_of_pos_left hden_lt_NL2 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hlam hsubpos.le
    have hr_lt : Real.sqrt (r : ℝ) < Real.sqrt (6 * r) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg r) (by linarith)
    exact hr_lt.trans (h1.trans_le h2)
  exact ⟨hNpos, hLpos, hlam_pos, hlam_L, hlam_sub1, hlam_sub2⟩

end PrivateHelpers

/-! ### Lemmas S.6 and S.7 (`lem:lowerbound_2term`, `le:part_g`) -/

section SubgradientLowerBounds

/-- First-order directional lower bound for the tensor `ℓ₁` norm (`lem:lowerbound_2term`):
for any `E₀ Z : Tensor3 n₁ n₂ n₃` and `t ≥ 0`,
`‖E₀ - t • Z‖₁ ≥ ‖E₀‖₁ + (-⟨sgn(E₀), Z⟩ + ‖P_{Ω^c}(Z)‖₁) * t`, where `Ω = supp(E₀)`. -/
theorem lemma_S6_lowerbound_l1 {n₁ n₂ n₃ : ℕ} (E₀ Z : Tensor3 n₁ n₂ n₃)
    {t : ℝ} (ht : 0 ≤ t) :
    tensorL1Norm E₀ +
        (-tFrobInner (tensorSign E₀) Z + tensorL1Norm (projSupport (tensorSupport E₀)ᶜ Z)) * t ≤
      tensorL1Norm (E₀ - t • Z) := by
  set Ω := tensorSupport E₀
  have h1 : projSupport Ω (E₀ - t • Z) = E₀ - t • projSupport Ω Z := by
    rw [projSupport_sub, projSupport_self_tensorSupport, projSupport_smul]
  have h2 : projSupport Ωᶜ (E₀ - t • Z) = -(t • projSupport Ωᶜ Z) := by
    rw [projSupport_sub, projSupport_compl_tensorSupport, projSupport_smul, zero_sub]
  have hl1 : tensorL1Norm (E₀ - t • Z) =
      tensorL1Norm (E₀ - t • projSupport Ω Z) + t * tensorL1Norm (projSupport Ωᶜ Z) := by
    rw [tensorL1Norm_projSupport_add_compl Ω (E₀ - t • Z), h1, h2, tensorL1Norm_neg,
      tensorL1Norm_smul, abs_of_nonneg ht]
  have hsub := tensorL1Norm_sub_ge_tensorSign E₀ (t • projSupport Ω Z)
  have hinn : tFrobInner (tensorSign E₀) (t • projSupport Ω Z) =
      t * tFrobInner (tensorSign E₀) Z := by
    rw [tFrobInner_smul_right, ← tFrobInner_projSupport_left, projSupport_self_tensorSign]
  linarith

/-- First-order directional lower bound for the tensor nuclear norm (`lem:lowerbound_2term`):
for any `L₀` with skinny t-SVD `IsSkinnyTSVD L₀ U S V`, any `Z : Tensor3 n₁ n₂ n₃`, and any `t`,
`‖L₀ + t • Z‖_* ≥ ‖L₀‖_* + (⟨U * V*, Z⟩ + ‖P_{T^⊥}(Z)‖_*) * t`. -/
theorem lemma_S6_lowerbound_nuclear {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD L₀ U S V) (Z : Tensor3 n₁ n₂ n₃) (t : ℝ) :
    tensorNuclearNorm L₀ +
        (tFrobInner (tMul U (tTranspose V)) Z + tensorNuclearNorm (projTPerp U V Z)) * t ≤
      tensorNuclearNorm (L₀ + t • Z) := by
  obtain ⟨J, hUJ, hJV, -, hJZ, hQspec, hQL⟩ := exists_dual_witness_projTPerp hTSVD Z
  have hJperp : projTPerp U V J = J := by
    rw [projTPerp_def, projT_eq_zero_of_tMul_eq_zero hUJ hJV, sub_zero]
  have hJinn : tFrobInner J Z = tensorNuclearNorm (projTPerp U V Z) := by
    calc tFrobInner J Z
        = tFrobInner (projTPerp U V J) Z := by rw [hJperp]
      _ = tFrobInner J (projTPerp U V Z) := tFrobInner_projTPerp_left U V J Z
      _ = tensorNuclearNorm (projTPerp U V Z) := hJZ
  have hdual := tensorNuclearNorm_ge_of_dual hQspec hQL (L₀ + t • Z)
  rw [add_sub_cancel_left, tFrobInner_smul_right, tFrobInner_add_left, hJinn] at hdual
  linarith

/-- Dual certificate condition `(S.14)` (`con:ptcondition1`) for `(L₀, E₀, U, V, lam, Y)`. -/
def IsDualCertS14 {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (L₀ E₀ : Tensor3 n₁ n₂ n₃) (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃)
    (lam : ℝ) (Y : Tensor3 n₁ n₂ n₃) : Prop :=
  tFrobNorm (projT U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀ - tMul U (tTranspose V))) ≤
      lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) ∧
    tensorSpectralNorm (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀)) ≤ 1 / 2 ∧
    tInfNorm (projSupport (tensorSupport E₀)ᶜ Y) ≤ (lam / 2) * tFrobNorm L₀ ∧
    projSupport (tensorSupport E₀) Y = 0

/-- Definitional expansion of `IsDualCertS14`. -/
lemma isDualCertS14_def {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    (L₀ E₀ : Tensor3 n₁ n₂ n₃) (U : Tensor3 n₁ r n₃) (V : Tensor3 n₂ r n₃)
    (lam : ℝ) (Y : Tensor3 n₁ n₂ n₃) :
    IsDualCertS14 L₀ E₀ U V lam Y ↔
      tFrobNorm (projT U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀ - tMul U (tTranspose V))) ≤
          lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) ∧
        tensorSpectralNorm (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀)) ≤ 1 / 2 ∧
        tInfNorm (projSupport (tensorSupport E₀)ᶜ Y) ≤ (lam / 2) * tFrobNorm L₀ ∧
        projSupport (tensorSupport E₀) Y = 0 :=
  Iff.rfl

/-- Lower bound `(S.20)` on `λ a ‖L₀‖_F + b` (`le:part_g`) derived from a dual certificate `Y`
satisfying `IsDualCertS14`. -/
theorem lemma_S7_part_g {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ E₀ Z Y : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃} {lam : ℝ}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V)
    (hY : IsDualCertS14 L₀ E₀ U V lam Y) :
    (1 / 2 : ℝ) * tensorNuclearNorm (projTPerp U V Z) +
        (lam * tFrobNorm L₀ / 2) * tensorL1Norm (projSupport (tensorSupport E₀)ᶜ Z) -
        (lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)) * tFrobNorm (projT U V Z) ≤
      lam * (-tFrobInner (tensorSign E₀) Z + tensorL1Norm (projSupport (tensorSupport E₀)ᶜ Z)) *
          tFrobNorm L₀ +
        (tFrobInner (tMul U (tTranspose V)) Z + tensorNuclearNorm (projTPerp U V Z)) := by
  rw [isDualCertS14_def] at hY
  rcases hY with ⟨hT, hTperp, hInf, hSupp⟩
  set Ω := tensorSupport E₀
  set W := Y + (lam * tFrobNorm L₀) • tensorSign E₀ - tMul U (tTranspose V)
  have hW_perp : projTPerp U V W = projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀) := by
    dsimp [W]; rw [projTPerp_sub, projTPerp_self_tMul_tTranspose hU hV, sub_zero]
  have hWZ : tFrobInner W Z =
      tFrobInner (projT U V W) (projT U V Z) +
        tFrobInner (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀))
          (projTPerp U V Z) := by
    conv_lhs => rw [← projT_add_projTPerp U V W, ← projT_add_projTPerp U V Z]
    rw [tFrobInner_add_left, tFrobInner_add_right, tFrobInner_add_right,
      tFrobInner_projT_projTPerp hU hV,
      tFrobInner_comm (projTPerp U V W) (projT U V Z),
      tFrobInner_projT_projTPerp hU hV, hW_perp]
    ring
  have hYZ_eq : tFrobInner Y Z = tFrobInner (projSupport Ωᶜ Y) (projSupport Ωᶜ Z) := by
    conv_lhs => rw [← projSupport_add_compl Ω Y, ← projSupport_add_compl Ω Z]
    rw [hSupp, zero_add, tFrobInner_add_right, tFrobInner_comm (projSupport Ωᶜ Y),
      tFrobInner_projSupport_compl, zero_add]
  have hYZ_lb : -((lam / 2) * tFrobNorm L₀ * tensorL1Norm (projSupport Ωᶜ Z)) ≤
      tFrobInner Y Z := by
    rw [hYZ_eq]
    have habs : |tFrobInner (projSupport Ωᶜ Y) (projSupport Ωᶜ Z)| ≤
        (lam / 2) * tFrobNorm L₀ * tensorL1Norm (projSupport Ωᶜ Z) :=
      (abs_tFrobInner_le_tInfNorm_mul_tensorL1Norm _ _).trans
        (mul_le_mul_of_nonneg_right hInf (tensorL1Norm_nonneg _))
    linarith [neg_le_abs (tFrobInner (projSupport Ωᶜ Y) (projSupport Ωᶜ Z))]
  have hT_ub : tFrobInner (projT U V W) (projT U V Z) ≤
      (lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)) * tFrobNorm (projT U V Z) :=
    ((le_abs_self _).trans (abs_tFrobInner_le_tFrobNorm_mul _ _)).trans
      (mul_le_mul_of_nonneg_right hT (tFrobNorm_nonneg _))
  have hTperp_ub :
      tFrobInner (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀))
          (projTPerp U V Z) ≤
        (1 / 2 : ℝ) * tensorNuclearNorm (projTPerp U V Z) :=
    (tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm _ _).trans
      (mul_le_mul_of_nonneg_right hTperp (tensorNuclearNorm_nonneg _))
  have hid :
      -(lam * tFrobNorm L₀) * tFrobInner (tensorSign E₀) Z + tFrobInner (tMul U (tTranspose V)) Z =
        tFrobInner Y Z - tFrobInner W Z := by
    dsimp [W]
    rw [tFrobInner_sub_left, tFrobInner_add_left, tFrobInner_smul_left]
    ring
  linarith

end SubgradientLowerBounds

/-! ### Impossibility of `(S.14)` for `E₀ ≠ 0` and Local Minimality (`thm:PtPo`) -/

section TheoremS1

/-- Whenever `E₀ ≠ 0` and `r ≥ 1`, under the lower bound of `(con:ptcondition1)` there is no
dual certificate `Y` satisfying `IsDualCertS14 L₀ E₀ U V lam Y`. -/
theorem dualCertS14_impossible_of_ne_zero {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ E₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD L₀ U S V) (hE : E₀ ≠ 0) {γ lam : ℝ}
    (hγ0 : 0 ≤ γ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hwell : 2 * Real.sqrt 6 <
      (n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀)
    (hr1 : 1 ≤ r)
    (hlam : 2 * Real.sqrt (6 * r) * ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) /
      ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ -
        2 * Real.sqrt 6) ≤ lam) :
    ¬ ∃ Y : Tensor3 n₁ n₂ n₃, IsDualCertS14 L₀ E₀ U V lam Y := by
  rintro ⟨Y, hY⟩
  rcases (isDualCertS14_def _ _ _ _ _ _).mp hY with ⟨hT, hTperp, -, hSupp⟩
  rcases (isSkinnyTSVD_def _ _ _ _).mp hTSVD with ⟨hU, hV, -, -, -⟩
  obtain ⟨k₀, i₀, j₀, hEk⟩ := exists_nonzero_entry_of_ne_zero hE
  obtain ⟨hs_abs, hs_sq⟩ := abs_tensorSign_eq_one hEk
  set e : Tensor3 n₁ n₂ n₃ := tensorSign E₀ k₀ i₀ j₀ • unitTensor i₀ j₀ k₀
  have he_frob : tFrobNorm e = 1 := by
    rw [tFrobNorm_smul, hs_abs, one_mul, tFrobNorm_def, tFrobNormSq_def,
      tFrobInner_unitTensor_right, unitTensor_apply]
    simp
  have he_nuc : tensorNuclearNorm e ≤ 1 := by
    rw [tensorNuclearNorm_smul, hs_abs, one_mul]
    exact tensorNuclearNorm_unitTensor_le_one i₀ j₀ k₀
  have hYe : tFrobInner Y e = 0 := by
    have he_proj : projSupport (tensorSupport E₀) e = e := by
      dsimp [e]; rw [projSupport_smul, projSupport_unitTensor_of_mem (mem_tensorSupport.mpr hEk)]
    rw [← he_proj, ← tFrobInner_projSupport_left, hSupp, tFrobInner_zero_left]
  have hsgn_e : tFrobInner (tensorSign E₀) e = 1 := by
    dsimp [e]; rw [tFrobInner_smul_right, tFrobInner_unitTensor_right]; exact hs_sq
  have hUV_e : tFrobInner (tMul U (tTranspose V)) e ≤ 1 := by
    calc tFrobInner (tMul U (tTranspose V)) e
        ≤ tensorSpectralNorm (tMul U (tTranspose V)) * tensorNuclearNorm e :=
          tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm _ _
      _ ≤ 1 * 1 := mul_le_mul (tensorSpectralNorm_tMul_isTOrthonormalCols_le_one hU hV) he_nuc
            (tensorNuclearNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set W := Y + (lam * tFrobNorm L₀) • tensorSign E₀ - tMul U (tTranspose V)
  have hW_lb : lam * tFrobNorm L₀ - 1 ≤ tFrobInner W e := by
    have hWeq : tFrobInner W e =
        tFrobInner Y e + (lam * tFrobNorm L₀) * tFrobInner (tensorSign E₀) e -
          tFrobInner (tMul U (tTranspose V)) e := by
      dsimp [W]; rw [tFrobInner_sub_left, tFrobInner_add_left, tFrobInner_smul_left]
    rw [hWeq, hYe, hsgn_e]; linarith
  have hW_perp : projTPerp U V W = projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀) := by
    dsimp [W]; rw [projTPerp_sub, projTPerp_self_tMul_tTranspose hU hV, sub_zero]
  have hW_ub : tFrobInner W e ≤ lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) + 1 / 2 := by
    have hsplit : tFrobInner W e =
        tFrobInner (projT U V W) (projT U V e) +
          tFrobInner (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀))
            (projTPerp U V e) := by
      conv_lhs => rw [← projT_add_projTPerp U V W]
      rw [tFrobInner_add_left]
      congr 1
      · conv_lhs => rw [← projT_projT hU hV W]
        exact tFrobInner_projT_left U V (projT U V W) e
      · rw [hW_perp]
        conv_lhs => rw [← projTPerp_projTPerp hU hV (Y + (lam * tFrobNorm L₀) • tensorSign E₀)]
        exact tFrobInner_projTPerp_left U V _ e
    have h1 : tFrobInner (projT U V W) (projT U V e) ≤ lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) := by
      calc tFrobInner (projT U V W) (projT U V e)
          ≤ tFrobNorm (projT U V W) * tFrobNorm (projT U V e) :=
            (le_abs_self _).trans (abs_tFrobInner_le_tFrobNorm_mul _ _)
        _ ≤ (lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)) * 1 :=
            mul_le_mul hT ((tFrobNorm_projT_le hU hV e).trans_eq he_frob)
              (tFrobNorm_nonneg _) ((tFrobNorm_nonneg _).trans hT)
        _ = lam / ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) := mul_one _
    have h2 :
        tFrobInner (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀))
            (projTPerp U V e) ≤ 1 / 2 := by
      calc tFrobInner (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀))
              (projTPerp U V e)
          ≤ tensorSpectralNorm (projTPerp U V (Y + (lam * tFrobNorm L₀) • tensorSign E₀)) *
              tensorNuclearNorm (projTPerp U V e) :=
            tFrobInner_le_tensorSpectralNorm_mul_tensorNuclearNorm _ _
        _ ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul hTperp ((tensorNuclearNorm_projTPerp_le hU hV e).trans he_nuc)
              (tensorNuclearNorm_nonneg _) (by norm_num)
        _ = 1 / 2 := mul_one _
    linarith
  have hfacts := param_lower_bound_facts hγ0 hn₁ hn₂ hwell hr1 hlam
  have hprod_le : lam * (tFrobNorm L₀ - ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)⁻¹) ≤ 3 / 2 := by
    rw [mul_sub, ← div_eq_mul_inv]
    linarith
  linarith [hfacts.2.2.2.2.1]

private lemma cube_sub_abs_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {M : ℝ}
    (hxM : x ≤ M) (hyM : y ≤ M) :
    |x ^ 3 - y ^ 3| ≤ |x - y| * (3 * M ^ 2) := by
  have hfac : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  rw [hfac, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity)]
  nlinarith

private lemma tFrobNorm_add_smul_bounds {n₁ n₂ n₃ : ℕ}
    (L₀ W : Tensor3 n₁ n₂ n₃) (hW : tFrobNorm W = 1) {t : ℝ}
    (ht0 : 0 ≤ t) (htL : t ≤ tFrobNorm L₀ / 2) :
    tFrobNorm L₀ / 2 ≤ tFrobNorm (L₀ + t • W) ∧
      tFrobNorm (L₀ + t • W) ≤ (3 / 2 : ℝ) * tFrobNorm L₀ ∧
      |tFrobNorm (L₀ + t • W) - tFrobNorm L₀| ≤ t := by
  have h1 := tFrobNorm_add_le L₀ (t • W)
  rw [tFrobNorm_smul, hW, mul_one, abs_of_nonneg ht0] at h1
  have h2 : tFrobNorm L₀ ≤ tFrobNorm (L₀ + t • W) + tFrobNorm (-(t • W)) := by
    simpa [add_assoc] using tFrobNorm_add_le (L₀ + t • W) (-(t • W))
  rw [tFrobNorm_neg, tFrobNorm_smul, hW, mul_one, abs_of_nonneg ht0] at h2
  exact ⟨by linarith, by linarith, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

private lemma hasDerivAt_inv_tFrobNorm_line {n₁ n₂ n₃ : ℕ}
    (L₀ W : Tensor3 n₁ n₂ n₃) {t : ℝ} (hpos : 0 < tFrobNorm (L₀ + t • W)) :
    HasDerivAt (fun s : ℝ ↦ (tFrobNorm (L₀ + s • W))⁻¹)
      (-(tFrobInner (L₀ + t • W) W / tFrobNorm (L₀ + t • W) ^ 3)) t := by
  set x : ℝ → Tensor3Vec n₁ n₂ n₃ := fun s ↦ toVec L₀ + s • toVec W
  have hx_ne : x t ≠ 0 := by
    intro h0
    have hfn : tFrobNorm (L₀ + t • W) = 0 := by
      rw [← norm_toVec, toVec_add, toVec_smul]; change ‖x t‖ = 0; rw [h0, norm_zero]
    linarith
  have hx_deriv : HasDerivAt x (toVec W) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • toVec W) ((1 : ℝ) • toVec W) t :=
      (hasDerivAt_id t).smul_const (toVec W)
    simpa only [one_smul] using h1.const_add (toVec L₀)
  have hcomp := (hasFDerivAt_inv_norm hx_ne).comp_hasDerivAt t hx_deriv
  have hfun : (fun s : ℝ ↦ (tFrobNorm (L₀ + s • W))⁻¹) = fun s : ℝ ↦ ‖x s‖⁻¹ := by
    ext s; rw [← norm_toVec, toVec_add, toVec_smul]
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_smul_left, starRingEnd_apply,
    star_trivial]
  have hnorm : ‖x t‖ = tFrobNorm (L₀ + t • W) := by rw [← norm_toVec, toVec_add, toVec_smul]
  have hinn : ⟪x t, toVec W⟫_ℝ = tFrobInner (L₀ + t • W) W := by
    dsimp [x]; rw [← toVec_smul, ← toVec_add, inner_toVec]
  rw [hnorm, hinn]; ring

private lemma monotoneOn_tnf_line {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {V : Tensor3 n₂ r n₃}
    (hU : IsTOrthonormalCols U) (hV : IsTOrthonormalCols V)
    {lam δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hLpos : 0 < tFrobNorm L₀)
    (hNucL : tensorNuclearNorm L₀ ≤ Real.sqrt (r : ℝ) * tFrobNorm L₀)
    (hlam_nn : 0 ≤ lam) :
    ∃ tBar : ℝ, 0 < tBar ∧ tBar ≤ tFrobNorm L₀ / 2 ∧
      ∀ W : Tensor3 n₁ n₂ n₃, tFrobNorm W = 1 →
        (lam * tensorL1Norm W * tFrobNorm L₀ +
            (tFrobInner (tMul U (tTranspose V)) W + tensorNuclearNorm (projTPerp U V W)) -
            Real.sqrt (r : ℝ) ≥ δ₀) →
        ∀ t : ℝ, 0 ≤ t → t ≤ tBar →
          tensorNuclearNorm L₀ / tFrobNorm L₀ ≤
            (tensorNuclearNorm L₀ +
              (tFrobInner (tMul U (tTranspose V)) W + tensorNuclearNorm (projTPerp U V W)) * t) /
                tFrobNorm (L₀ + t • W) +
              lam * (tensorL1Norm W * t) := by
  set B : ℝ := Real.sqrt (r : ℝ) + Real.sqrt (min n₁ n₂ : ℝ)
  set K : ℝ :=
    lam * Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * (3 * ((3 / 2 : ℝ) * tFrobNorm L₀) ^ 2) +
      B * (3 * tFrobNorm L₀) + Real.sqrt (r : ℝ) * tFrobNorm L₀ +
      B * ((3 / 2 : ℝ) * tFrobNorm L₀) + 1
  have hKpos : 0 < K := by positivity
  set tBar : ℝ := min (tFrobNorm L₀ / 2) ((δ₀ * tFrobNorm L₀ ^ 2) / (2 * K))
  have htBar_pos : 0 < tBar := lt_min (half_pos hLpos) (div_pos (by positivity) (by positivity))
  refine ⟨tBar, htBar_pos, min_le_left _ _, fun W hW hδW t ht0 htBar ↦ ?_⟩
  set a : ℝ := tensorL1Norm W
  set b : ℝ := tFrobInner (tMul U (tTranspose V)) W + tensorNuclearNorm (projTPerp U V W)
  have ha_nn : 0 ≤ a := tensorL1Norm_nonneg W
  have ha_ub : a ≤ Real.sqrt ((n₁ : ℝ) * n₂ * n₃) := by
    simpa [a, hW, mul_one] using tensorL1Norm_le_sqrt_mul_tFrobNorm W
  have hb_abs : |b| ≤ B := by
    have h1 : |tFrobInner (tMul U (tTranspose V)) W| ≤ Real.sqrt (r : ℝ) := by
      calc |tFrobInner (tMul U (tTranspose V)) W|
          ≤ tFrobNorm (tMul U (tTranspose V)) * tFrobNorm W := abs_tFrobInner_le_tFrobNorm_mul _ _
        _ = Real.sqrt (r : ℝ) := by rw [tFrobNorm_tMul_tTranspose_eq_sqrt hU hV, hW, mul_one]
    have h2 : |tensorNuclearNorm (projTPerp U V W)| ≤ Real.sqrt (min n₁ n₂ : ℝ) := by
      rw [abs_of_nonneg (tensorNuclearNorm_nonneg _)]
      calc tensorNuclearNorm (projTPerp U V W)
          ≤ Real.sqrt (min n₁ n₂ : ℝ) * tFrobNorm (projTPerp U V W) :=
            tensorNuclearNorm_le_sqrt_min_mul_tFrobNorm _
        _ ≤ Real.sqrt (min n₁ n₂ : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ((tFrobNorm_projTPerp_le hU hV W).trans_eq hW)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt (min n₁ n₂ : ℝ) := mul_one _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hWW : tFrobInner W W = 1 := by rw [← tFrobNormSq_def, ← sq_tFrobNorm, hW, one_pow]
  let g : ℝ → ℝ := fun s ↦
    lam * a * tFrobNorm (L₀ + s • W) ^ 3 + b * tFrobNorm (L₀ + s • W) ^ 2 -
      (tensorNuclearNorm L₀ + b * s) * tFrobInner (L₀ + s • W) W
  have hg0 : δ₀ * tFrobNorm L₀ ^ 2 ≤ g 0 := by
    have h0eq : g 0 = lam * a * tFrobNorm L₀ ^ 3 + b * tFrobNorm L₀ ^ 2 -
        tensorNuclearNorm L₀ * tFrobInner L₀ W := by simp [g]
    have hinn_abs : |tFrobInner L₀ W| ≤ tFrobNorm L₀ := by
      simpa [hW, mul_one] using abs_tFrobInner_le_tFrobNorm_mul L₀ W
    have hnuc_inn : tensorNuclearNorm L₀ * tFrobInner L₀ W ≤
        Real.sqrt (r : ℝ) * tFrobNorm L₀ ^ 2 := by
      calc tensorNuclearNorm L₀ * tFrobInner L₀ W
          ≤ tensorNuclearNorm L₀ * |tFrobInner L₀ W| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (tensorNuclearNorm_nonneg L₀)
        _ ≤ (Real.sqrt (r : ℝ) * tFrobNorm L₀) * tFrobNorm L₀ :=
            mul_le_mul hNucL hinn_abs (abs_nonneg _) (by positivity)
        _ = Real.sqrt (r : ℝ) * tFrobNorm L₀ ^ 2 := by ring
    have h1 := mul_le_mul_of_nonneg_left hδW (sq_nonneg (tFrobNorm L₀))
    linarith
  have hs_pos_and_g : ∀ s ∈ Set.Icc (0 : ℝ) tBar, 0 < tFrobNorm (L₀ + s • W) ∧ 0 ≤ g s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs_bar : s ≤ tBar := hs.2
    have hsL : s ≤ tFrobNorm L₀ / 2 := hs_bar.trans (min_le_left _ _)
    obtain ⟨hxs_ge, hxs_le, hdiff_abs⟩ := tFrobNorm_add_smul_bounds L₀ W hW hs0 hsL
    have hs_pos : 0 < tFrobNorm (L₀ + s • W) := lt_of_lt_of_le (half_pos hLpos) hxs_ge
    have ht1 : |lam * a * tFrobNorm (L₀ + s • W) ^ 3 - lam * a * tFrobNorm L₀ ^ 3| ≤
        lam * Real.sqrt ((n₁ : ℝ) * n₂ * n₃) * (3 * ((3 / 2 : ℝ) * tFrobNorm L₀) ^ 2) * s := by
      rw [show lam * a * tFrobNorm (L₀ + s • W) ^ 3 - lam * a * tFrobNorm L₀ ^ 3 =
          (lam * a) * (tFrobNorm (L₀ + s • W) ^ 3 - tFrobNorm L₀ ^ 3) by ring, abs_mul,
        abs_of_nonneg (mul_nonneg hlam_nn ha_nn)]
      calc (lam * a) * |tFrobNorm (L₀ + s • W) ^ 3 - tFrobNorm L₀ ^ 3|
          ≤ (lam * Real.sqrt ((n₁ : ℝ) * n₂ * n₃)) *
              (|tFrobNorm (L₀ + s • W) - tFrobNorm L₀| *
                (3 * ((3 / 2 : ℝ) * tFrobNorm L₀) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_ub hlam_nn)
              (cube_sub_abs_le (tFrobNorm_nonneg _) hLpos.le hxs_le (by linarith))
              (abs_nonneg _) (by positivity)
        _ ≤ (lam * Real.sqrt ((n₁ : ℝ) * n₂ * n₃)) *
              (s * (3 * ((3 / 2 : ℝ) * tFrobNorm L₀) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdiff_abs (by positivity)) (by positivity)
        _ = lam * Real.sqrt ((n₁ : ℝ) * n₂ * n₃) *
              (3 * ((3 / 2 : ℝ) * tFrobNorm L₀) ^ 2) * s := by ring
    have ht2 : |b * tFrobNorm (L₀ + s • W) ^ 2 - b * tFrobNorm L₀ ^ 2| ≤
        B * (3 * tFrobNorm L₀) * s := by
      rw [show b * tFrobNorm (L₀ + s • W) ^ 2 - b * tFrobNorm L₀ ^ 2 =
          b * ((tFrobNorm (L₀ + s • W) - tFrobNorm L₀) *
            (tFrobNorm (L₀ + s • W) + tFrobNorm L₀)) by ring, abs_mul, abs_mul]
      have hsum_abs : |tFrobNorm (L₀ + s • W) + tFrobNorm L₀| ≤ 3 * tFrobNorm L₀ := by
        rw [abs_of_nonneg (add_nonneg (tFrobNorm_nonneg _) hLpos.le)]; linarith
      calc |b| * (|tFrobNorm (L₀ + s • W) - tFrobNorm L₀| *
              |tFrobNorm (L₀ + s • W) + tFrobNorm L₀|)
          ≤ B * (s * (3 * tFrobNorm L₀)) :=
            mul_le_mul hb_abs (mul_le_mul hdiff_abs hsum_abs (abs_nonneg _) hs0)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ = B * (3 * tFrobNorm L₀) * s := by ring
    have ht3 : |(tensorNuclearNorm L₀ + b * s) * tFrobInner (L₀ + s • W) W -
          tensorNuclearNorm L₀ * tFrobInner L₀ W| ≤
        (Real.sqrt (r : ℝ) * tFrobNorm L₀ + B * ((3 / 2 : ℝ) * tFrobNorm L₀)) * s := by
      have hinn_s : tFrobInner (L₀ + s • W) W = tFrobInner L₀ W + s := by
        rw [tFrobInner_add_left, tFrobInner_smul_left, hWW, mul_one]
      have hdiff3 : (tensorNuclearNorm L₀ + b * s) * tFrobInner (L₀ + s • W) W -
          tensorNuclearNorm L₀ * tFrobInner L₀ W =
          (tensorNuclearNorm L₀ + b * (tFrobInner L₀ W + s)) * s := by rw [hinn_s]; ring
      have hlin_abs : |tFrobInner L₀ W + s| ≤ (3 / 2 : ℝ) * tFrobNorm L₀ := by
        have hinn_abs : |tFrobInner L₀ W| ≤ tFrobNorm L₀ := by
          simpa [hW, mul_one] using abs_tFrobInner_le_tFrobNorm_mul L₀ W
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hs0]; linarith)
      rw [hdiff3, abs_mul, abs_of_nonneg hs0]
      refine mul_le_mul_of_nonneg_right ?_ hs0
      calc |tensorNuclearNorm L₀ + b * (tFrobInner L₀ W + s)|
          ≤ tensorNuclearNorm L₀ + |b| * |tFrobInner L₀ W + s| := by
            simpa [abs_of_nonneg (tensorNuclearNorm_nonneg _), abs_mul] using
              abs_add_le (tensorNuclearNorm L₀) (b * (tFrobInner L₀ W + s))
        _ ≤ Real.sqrt (r : ℝ) * tFrobNorm L₀ + B * ((3 / 2 : ℝ) * tFrobNorm L₀) :=
            add_le_add hNucL (mul_le_mul hb_abs hlin_abs (abs_nonneg _) (by positivity))
    have hgdiff : |g s - g 0| ≤ K * s := by
      have hgs : g s - g 0 =
          ((lam * a * tFrobNorm (L₀ + s • W) ^ 3 - lam * a * tFrobNorm L₀ ^ 3) +
            (b * tFrobNorm (L₀ + s • W) ^ 2 - b * tFrobNorm L₀ ^ 2)) -
            ((tensorNuclearNorm L₀ + b * s) * tFrobInner (L₀ + s • W) W -
              tensorNuclearNorm L₀ * tFrobInner L₀ W) := by simp [g]; ring
      have htri1 := abs_sub
        ((lam * a * tFrobNorm (L₀ + s • W) ^ 3 - lam * a * tFrobNorm L₀ ^ 3) +
          (b * tFrobNorm (L₀ + s • W) ^ 2 - b * tFrobNorm L₀ ^ 2))
        ((tensorNuclearNorm L₀ + b * s) * tFrobInner (L₀ + s • W) W -
          tensorNuclearNorm L₀ * tFrobInner L₀ W)
      have htri2 := abs_add_le
        (lam * a * tFrobNorm (L₀ + s • W) ^ 3 - lam * a * tFrobNorm L₀ ^ 3)
        (b * tFrobNorm (L₀ + s • W) ^ 2 - b * tFrobNorm L₀ ^ 2)
      rw [hgs]
      dsimp [K] at *
      linarith
    have hKs : K * s ≤ δ₀ * tFrobNorm L₀ ^ 2 / 2 := by
      calc K * s ≤ K * tBar := mul_le_mul_of_nonneg_left hs_bar hKpos.le
        _ ≤ K * ((δ₀ * tFrobNorm L₀ ^ 2) / (2 * K)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hKpos.le
        _ = δ₀ * tFrobNorm L₀ ^ 2 / 2 := by field_simp [hKpos.ne']
    have hpos_half : 0 ≤ δ₀ * tFrobNorm L₀ ^ 2 / 2 := by positivity
    exact ⟨hs_pos, by linarith [neg_le_abs (g s - g 0)]⟩
  let f : ℝ → ℝ := fun s ↦
    (tensorNuclearNorm L₀ + b * s) / tFrobNorm (L₀ + s • W) + lam * (a * s)
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) tBar,
      HasDerivAt f (g s / tFrobNorm (L₀ + s • W) ^ 3) s := by
    intro s hs
    have hs_pos : 0 < tFrobNorm (L₀ + s • W) := (hs_pos_and_g s hs).1
    have hinv := hasDerivAt_inv_tFrobNorm_line L₀ W hs_pos
    have hnum : HasDerivAt (fun u : ℝ ↦ tensorNuclearNorm L₀ + b * u) b s := by
      simpa using ((hasDerivAt_id s).const_mul b).const_add (tensorNuclearNorm L₀)
    have hlin : HasDerivAt (fun u : ℝ ↦ lam * (a * u)) (lam * a) s := by
      simpa using (((hasDerivAt_id s).const_mul a).const_mul lam)
    have hfun : f = fun u : ℝ ↦
        (tensorNuclearNorm L₀ + b * u) * (tFrobNorm (L₀ + u • W))⁻¹ + lam * (a * u) := by
      ext u; simp [f, div_eq_mul_inv]
    rw [hfun]
    refine ((hnum.mul hinv).add hlin).congr_deriv ?_
    dsimp [g]; field_simp [hs_pos.ne']; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 tBar)
    (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hsI := interior_subset hs
      rw [(hf_deriv s hsI).deriv]
      exact div_nonneg (hs_pos_and_g s hsI).2 (pow_nonneg (hs_pos_and_g s hsI).1.le 3))
  have hle := hmono ⟨le_rfl, htBar_pos.le⟩ ⟨ht0, htBar⟩ ht0
  have hf0 : f 0 = tensorNuclearNorm L₀ / tFrobNorm L₀ := by simp [f]
  simpa [f, hf0, a, b] using hle

/-- Deterministic sufficient condition for local minimality of `(L₀, E₀)` under the TNF model
(`thm:PtPo`). When `E₀ ≠ 0`, the dual certificate hypothesis is vacuous by
`dualCertS14_impossible_of_ne_zero`; when `E₀ = 0`, `IsDualCertS14` yields a uniform positive
directional derivative on `[0, tBar]` along every unit direction `W`. -/
theorem theorem_S1_ptpo {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ E₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD L₀ U S V) (hr1 : 1 ≤ r) {γ lam : ℝ}
    (hγ0 : 0 ≤ γ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hwell : 2 * Real.sqrt 6 <
      (n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀)
    (hlam : 2 * Real.sqrt (6 * r) * ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) /
      ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ -
        2 * Real.sqrt 6) < lam)
    (hY : ∃ Y : Tensor3 n₁ n₂ n₃, IsDualCertS14 L₀ E₀ U V lam Y) :
    IsLocalMinTNF lam L₀ E₀ := by
  by_cases hE : E₀ = 0
  · subst hE
    rcases hY with ⟨Y, hY⟩
    rcases (isSkinnyTSVD_def _ _ _ _).mp hTSVD with ⟨hU, hV, -, -, -⟩
    rcases param_lower_bound_facts hγ0 hn₁ hn₂ hwell hr1 hlam.le with
      ⟨hNpos, hLpos, hlam_pos, -, -, hlam_sub2⟩
    set δ₀ : ℝ := lam * (tFrobNorm L₀ / 2 - ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)⁻¹) - Real.sqrt (r : ℝ)
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hlam_sub2
    have hNucL := tensorNuclearNorm_le_sqrt_mul_tFrobNorm_of_isSkinnyTSVD hTSVD
    obtain ⟨tBar, htBar_pos, htBar_half, hline⟩ :=
      monotoneOn_tnf_line hU hV hδ₀ hLpos hNucL hlam_pos.le
    rw [isLocalMinTNF_def]
    refine ⟨tBar, htBar_pos, fun Z hZ ↦ ?_⟩
    by_cases hZ0 : Z = 0
    · subst hZ0; simp
    · have htpos : 0 < tFrobNorm Z := by
        rw [← norm_toVec, norm_pos_iff]
        intro h0; apply hZ0; simpa using congrArg ofVec h0
      set t : ℝ := tFrobNorm Z
      set W : Tensor3 n₁ n₂ n₃ := t⁻¹ • Z
      have hW : tFrobNorm W = 1 := by
        rw [tFrobNorm_smul, abs_of_pos (inv_pos.mpr htpos), inv_mul_cancel₀ htpos.ne']
      have hZW : t • W = Z := by
        dsimp [W]; rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
      have hδW :
          lam * tensorL1Norm W * tFrobNorm L₀ +
              (tFrobInner (tMul U (tTranspose V)) W + tensorNuclearNorm (projTPerp U V W)) -
              Real.sqrt (r : ℝ) ≥ δ₀ := by
        have hpart := lemma_S7_part_g (Z := W) hU hV hY
        simp only [tensorSupport_zero, Finset.compl_empty, projSupport_univ_eq, tensorSign_zero,
          tFrobInner_zero_left, neg_zero, zero_add] at hpart
        rw [div_eq_mul_inv lam ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2)] at hpart
        have hW_l1 : 1 ≤ tensorL1Norm W := by simpa [hW] using tFrobNorm_le_tensorL1Norm W
        have hPT_le : tFrobNorm (projT U V W) ≤ 1 := (tFrobNorm_projT_le hU hV W).trans_eq hW
        have h_nuc_nn : 0 ≤ (1 / 2 : ℝ) * tensorNuclearNorm (projTPerp U V W) :=
          mul_nonneg (by norm_num) (tensorNuclearNorm_nonneg _)
        have h1 := mul_le_mul_of_nonneg_left hW_l1 (show 0 ≤ lam * tFrobNorm L₀ / 2 by positivity)
        have h2 := mul_le_mul_of_nonneg_left hPT_le (div_nonneg hlam_pos.le hNpos.le)
        rw [div_eq_mul_inv] at h2
        dsimp [δ₀]; linarith
      have hmono := hline W hW hδW t htpos.le hZ
      have hL_pos_t : 0 < tFrobNorm (L₀ + t • W) :=
        lt_of_lt_of_le (half_pos hLpos)
          (tFrobNorm_add_smul_bounds L₀ W hW htpos.le (hZ.trans htBar_half)).1
      have hl1 := lemma_S6_lowerbound_l1 (0 : Tensor3 n₁ n₂ n₃) W htpos.le
      simp only [tensorSign_zero, tFrobInner_zero_left, neg_zero, zero_add, tensorSupport_zero,
        Finset.compl_empty, projSupport_univ_eq, tensorL1Norm_zero] at hl1
      have hdiv := div_le_div_of_nonneg_right (lemma_S6_lowerbound_nuclear hTSVD W t) hL_pos_t.le
      have hlam_l1 := mul_le_mul_of_nonneg_left hl1 hlam_pos.le
      rw [tnfObjective_def, tnfObjective_def, tnfNorm_def, tnfNorm_def, tensorL1Norm_zero,
        mul_zero, add_zero, ← hZW]
      linarith
  · exact absurd hY (dualCertS14_impossible_of_ne_zero hTSVD hE hγ0 hn₁ hn₂ hwell hr1 hlam.le)

end TheoremS1

/-! ### Shared `128 × 128 × 1` Rank-`1` Construction and Non-Vacuity / Refutation (`thm:TRPCA1`) -/

section RefutationAndNonVacuity

private noncomputable def sampleU : Tensor3 128 1 1 :=
  fun _ ↦ Matrix.of fun _ _ ↦ (Real.sqrt 128)⁻¹

private noncomputable def sampleS : Tensor3 1 1 1 :=
  fun _ ↦ Matrix.of fun _ _ ↦ (10 : ℝ)

private noncomputable def sampleL : Tensor3 128 128 1 :=
  fun _ ↦ Matrix.of fun _ _ ↦ (10 / 128 : ℝ)

private def sampleE : Tensor3 128 128 1 :=
  unitTensor 0 0 0 - unitTensor 1 1 0

private lemma isTOrthonormalCols_sampleU : IsTOrthonormalCols sampleU := by
  rw [isTOrthonormalCols_iff]
  ext k i j; fin_cases k; fin_cases i; fin_cases j
  simp only [sampleU, tMul_entry, tTranspose_apply, Matrix.transpose_apply, Matrix.of_apply,
    tIdentity_apply, Fin.sum_univ_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma sampleL_eq_tMul :
    sampleL = tMul (tMul sampleU sampleS) (tTranspose sampleU) := by
  ext k i j; fin_cases k
  simp only [sampleL, sampleU, sampleS, tMul_entry, tTranspose_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.sum_univ_one]
  rw [mul_assoc, mul_comm (10 : ℝ), ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma isSkinnyTSVD_sampleL :
    IsSkinnyTSVD sampleL sampleU sampleS sampleU := by
  rw [isSkinnyTSVD_def]
  refine ⟨isTOrthonormalCols_sampleU, isTOrthonormalCols_sampleU, ?_, ?_, sampleL_eq_tMul⟩
  · intro k i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro ξ j
    rw [Fin.eq_zero ξ, Fin.eq_zero j, tFftReal_apply_zero]
    simp [sampleS]

private lemma tubalRank_sampleL : tubalRank sampleL = 1 := by
  refine le_antisymm ?_ ?_
  · calc tubalRank sampleL
        = tubalRank (tMul (tMul sampleU sampleS) (tTranspose sampleU)) := by rw [← sampleL_eq_tMul]
      _ ≤ min (tubalRank (tMul sampleU sampleS)) (tubalRank (tTranspose sampleU)) :=
          tubalRank_tMul_le _ _
      _ ≤ tubalRank (tMul sampleU sampleS) := min_le_left _ _
      _ ≤ min (tubalRank sampleU) (tubalRank sampleS) := tubalRank_tMul_le _ _
      _ ≤ tubalRank sampleU := min_le_left _ _
      _ ≤ min 128 1 := tubalRank_le_min _
      _ = 1 := by norm_num
  · by_contra hlt
    have h0 : tubalRank sampleL = 0 := by omega
    have hrk0 : (tFftReal sampleL 0).rank = 0 :=
      Nat.eq_zero_of_le_zero ((rank_tFftReal_le_tubalRank sampleL 0).trans_eq h0)
    rw [Matrix.rank, Submodule.finrank_eq_zero] at hrk0
    have hmem : (tFftReal sampleL 0).mulVecLin (Pi.single 0 1) ∈ (⊥ : Submodule ℂ _) := by
      rw [← hrk0]; exact LinearMap.mem_range_self _ _
    rw [Submodule.mem_bot] at hmem
    have h00 := congrFun hmem 0
    simp [tFftReal_apply_zero, sampleL] at h00

private lemma tFrobNorm_sampleL : tFrobNorm sampleL = 10 := by
  rw [tFrobNorm_def, tFrobNormSq_def, tFrobInner_def]
  have hsum : ∑ k : Fin 1, ∑ i : Fin 128, ∑ j : Fin 128,
      sampleL k i j * sampleL k i j = 100 := by
    simp only [sampleL, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [hsum, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sampleU_colBasis_norm (i : Fin 128) :
    tFrobNorm (tMul (tTranspose sampleU) (colBasis i)) = (Real.sqrt 128)⁻¹ := by
  rw [tFrobNorm_def, tFrobNormSq_def, tFrobInner_def]
  have hval : tMul (tTranspose sampleU) (colBasis i) 0 0 0 = (Real.sqrt 128)⁻¹ := by
    rw [tMul_entry, Fin.sum_univ_one]
    simp only [sub_self, tTranspose_apply, Matrix.transpose_apply, sampleU, Matrix.of_apply,
      colBasis_apply, true_and, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_ite_eq' Finset.univ i (fun _ ↦ (Real.sqrt 128)⁻¹)).trans (by simp)
  simp only [Fin.sum_univ_one, hval]
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), Real.sqrt_inv]

private lemma satisfiesIncoherence_sampleU :
    SatisfiesIncoherence sampleU sampleU 1 := by
  rw [satisfiesIncoherence_def]
  have hcol : ∀ i : Fin 128,
      tFrobNorm (tMul (tTranspose sampleU) (colBasis i)) ≤
        Real.sqrt (1 * ((1 : ℕ) : ℝ) / (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) := fun i ↦ by
    rw [sampleU_colBasis_norm i]
    norm_num [Real.sqrt_inv]
  refine ⟨by norm_num, hcol, hcol, ?_⟩
  refine (tInfNorm_le_iff (Real.sqrt_nonneg _)).mpr fun k i j ↦ ?_
  rw [Fin.eq_zero k]
  have hval : tMul sampleU (tTranspose sampleU) 0 i j = (128 : ℝ)⁻¹ := by
    rw [tMul_entry, Fin.sum_univ_one]
    simp only [Fin.sum_univ_one, sampleU, tTranspose_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [hval, Real.norm_of_nonneg (by positivity)]
  have hrhs : Real.sqrt (1 * ((1 : ℕ) : ℝ) / (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) *
      ((1 : ℕ) : ℝ) ^ 2)) = (128 : ℝ)⁻¹ := by
    rw [show (1 * ((1 : ℕ) : ℝ) / (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2)) =
        ((128 : ℝ)⁻¹) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [hrhs]

private lemma log_128_lt_five : Real.log ((128 : ℝ) * 1) < 5 := by
  have h128 : (128 : ℝ) * 1 = (2 : ℝ) ^ (7 : ℕ) := by norm_num
  rw [h128, Real.log_pow]
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  norm_num at *
  linarith

private lemma sample_interval_checks {γ : ℝ} (hγ_le : γ ≤ 1 / 8) :
    2 * Real.sqrt 6 <
      ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) *
        tFrobNorm sampleL ∧
    Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) <
      (1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) ∧
    max
      (2 * Real.sqrt (6 * ((1 : ℕ) : ℝ)) *
        (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) /
        (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) *
          tFrobNorm sampleL - 2 * Real.sqrt 6))
      (Real.sqrt (Real.log (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) /
        (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2))) < 2 ∧
    (2 : ℝ) <
      ((1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) -
        Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
        ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have hFrob : tFrobNorm sampleL = 10 := tFrobNorm_sampleL
  have hsqrt6_lt5 : 2 * Real.sqrt 6 < 5 := by
    have hsq : (2 * Real.sqrt 6) ^ 2 < (5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hsqrt12_ge : (3 / 4 : ℝ) ≤ Real.sqrt (1 - 2 * γ) := by
    have hsq : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
      rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hsq ▸ Real.sqrt_le_sqrt (by linarith)
  have hsqrt64 : Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) = 8 := by
    rw [show (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hwell1 :
      2 * Real.sqrt 6 <
        ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) *
          tFrobNorm sampleL := by
    rw [hFrob]; push_cast; nlinarith [hsqrt6_lt5, hsqrt12_ge]
  have hwell2 :
      Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) <
        (1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) := by
    rw [hsqrt64]; norm_num
  have hlow1 :
      2 * Real.sqrt (6 * ((1 : ℕ) : ℝ)) *
        (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) /
        (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) *
          tFrobNorm sampleL - 2 * Real.sqrt 6) < 2 := by
    rw [div_lt_iff₀ (sub_pos.mpr hwell1), hFrob]
    push_cast
    rw [mul_one]
    nlinarith [hsqrt6_lt5, hsqrt12_ge]
  have hlow2 :
      Real.sqrt (Real.log (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) /
        (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2)) < 2 := by
    have hlog_pos : 0 ≤ Real.log ((128 : ℝ) * 1) := Real.log_nonneg (by norm_num)
    have hdiv_lt : Real.log ((128 : ℝ) * 1) / ((128 : ℝ) * (1 : ℝ) ^ 2) < 4 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith [log_128_lt_five]
    have h2eq : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast; rw [h2eq]
    exact Real.sqrt_lt_sqrt (div_nonneg hlog_pos (by norm_num)) hdiv_lt
  have hupp :
      (2 : ℝ) <
        ((1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) -
          Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
          ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hsqrt64]; push_cast; rw [Real.one_rpow]; norm_num
  exact ⟨hwell1, hwell2, max_lt hlow1 hlow2, hupp⟩

/-- Concrete `128 × 128 × 1` rank-`1` realization at `E₀ = 0` showing that `IsDualCertS14` and
all hypotheses of `theorem_S1_ptpo` (including full incoherence and open-interval bounds) are
jointly inhabited and yield `IsLocalMinTNF 2 L₀ 0`. -/
theorem dualCertS14_nonvacuous_at_zero :
    ∃ (L₀ : Tensor3 128 128 1) (U : Tensor3 128 1 1) (S : Tensor3 1 1 1) (V : Tensor3 128 1 1)
      (Y : Tensor3 128 128 1),
      tubalRank L₀ = 1 ∧
      IsSkinnyTSVD L₀ U S V ∧
      SatisfiesIncoherence U V 1 ∧
      2 * Real.sqrt 6 <
        ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * 0) *
          tFrobNorm L₀ ∧
      Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) <
        (1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) ∧
      max
        (2 * Real.sqrt (6 * ((1 : ℕ) : ℝ)) *
          (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) /
          (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * 0) *
            tFrobNorm L₀ - 2 * Real.sqrt 6))
        (Real.sqrt (Real.log (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) /
          (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2))) < 2 ∧
      (2 : ℝ) <
        ((1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * 1 * ((1 : ℕ) : ℝ))) -
          Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
          ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ∧
      IsDualCertS14 L₀ 0 U V 2 Y ∧
      IsLocalMinTNF 2 L₀ 0 := by
  rcases sample_interval_checks (γ := 0) (by norm_num) with ⟨hwell1, hwell2, hlow, hupp⟩
  have hcert :
      IsDualCertS14 sampleL 0 sampleU sampleU 2 (tMul sampleU (tTranspose sampleU)) := by
    rw [isDualCertS14_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [tensorSign_zero, smul_zero, add_zero, sub_self, projT_zero, tFrobNorm_zero]
      positivity
    · simp only [tensorSign_zero, smul_zero, add_zero,
        projTPerp_self_tMul_tTranspose isTOrthonormalCols_sampleU isTOrthonormalCols_sampleU,
        tensorSpectralNorm_zero]
      norm_num
    · simp only [tensorSupport_zero, Finset.compl_empty, projSupport_univ_eq]
      have hinf := ((satisfiesIncoherence_def _ _ _).mp satisfiesIncoherence_sampleU).2.2.2
      have hle : Real.sqrt (1 * ((1 : ℕ) : ℝ) / (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) *
          ((1 : ℕ) : ℝ) ^ 2)) ≤ (2 / 2 : ℝ) * tFrobNorm sampleL := by
        rw [tFrobNorm_sampleL,
          show (1 * ((1 : ℕ) : ℝ) / (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2)) =
            ((128 : ℝ)⁻¹) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
        norm_num
      exact hinf.trans hle
    · simp only [tensorSupport_zero, projSupport_empty_eq]
  have hmin : IsLocalMinTNF 2 sampleL 0 :=
    theorem_S1_ptpo isSkinnyTSVD_sampleL (le_refl 1) le_rfl (by norm_num) (by norm_num)
      hwell1 (lt_of_le_of_lt (le_max_left _ _) hlow)
      ⟨tMul sampleU (tTranspose sampleU), hcert⟩
  exact ⟨sampleL, sampleU, sampleS, sampleU, tMul sampleU (tTranspose sampleU),
    tubalRank_sampleL, isSkinnyTSVD_sampleL, satisfiesIncoherence_sampleU,
    hwell1, hwell2, hlow, hupp, hcert, hmin⟩

/-- Case-2 refutation of the TNF exact-recovery theorem (`thm:TRPCA1`): for any tensor `L₀` with
skinny t-SVD `IsSkinnyTSVD L₀ U S V` of rank bound `r ≥ 1`, any nonzero sparse component `E₀ ≠ 0`,
and any `lam` meeting the lower bound of the stated interval, `(L₀, E₀)` is NOT a local
minimizer of the TNF model `(6)`. Perturbing `(L₀, E₀)` along a single nonzero entry `(k₀, i₀, j₀)`
of `E₀` decreases `‖E₀ - Z‖₁` linearly at rate `1` while increasing `‖L₀‖_{TNF}` at rate at most
`(1 + √r) / ‖L₀‖_F < lam`. -/
theorem theorem_1_refuted {n₁ n₂ n₃ r : ℕ} [NeZero n₃]
    {L₀ E₀ : Tensor3 n₁ n₂ n₃} {U : Tensor3 n₁ r n₃} {S : Tensor3 r r n₃} {V : Tensor3 n₂ r n₃}
    (hTSVD : IsSkinnyTSVD L₀ U S V) (hr1 : 1 ≤ r) (hE : E₀ ≠ 0) {γ lam : ℝ}
    (hγ0 : 0 ≤ γ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hwell : 2 * Real.sqrt 6 <
      (n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀)
    (hlam : 2 * Real.sqrt (6 * r) * ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2) /
      ((n₁ : ℝ) * n₂ * (n₃ : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) * tFrobNorm L₀ -
        2 * Real.sqrt 6) ≤ lam) :
    ¬ IsLocalMinTNF lam L₀ E₀ := by
  intro hMin
  rcases (isLocalMinTNF_def _ _ _).mp hMin with ⟨tBar, htBar, hopt⟩
  rcases param_lower_bound_facts hγ0 hn₁ hn₂ hwell hr1 hlam with
    ⟨-, hLpos, hlam_pos, hlam_L, -, -⟩
  have hNucL := tensorNuclearNorm_le_sqrt_mul_tFrobNorm_of_isSkinnyTSVD hTSVD
  have h1r_lt : 1 + Real.sqrt (r : ℝ) < lam * tFrobNorm L₀ := by
    have hr1' : (1 : ℝ) ≤ Real.sqrt (r : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r by exact_mod_cast hr1)
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hr1)
    have hsq : Real.sqrt (r : ℝ) < Real.sqrt (6 * r) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg r) (by linarith)
    linarith
  obtain ⟨k₀, i₀, j₀, hEk⟩ := exists_nonzero_entry_of_ne_zero hE
  obtain ⟨hs_abs, -⟩ := abs_tensorSign_eq_one hEk
  set gap : ℝ := lam * tFrobNorm L₀ - (1 + Real.sqrt (r : ℝ))
  have hgap : 0 < gap := sub_pos.mpr h1r_lt
  set t : ℝ := min (min tBar |E₀ k₀ i₀ j₀|) (gap / (2 * lam))
  have htpos : 0 < t :=
    lt_min (lt_min htBar (abs_pos.mpr hEk)) (div_pos hgap (mul_pos (by norm_num) hlam_pos))
  have ht_bar : t ≤ tBar := (min_le_left _ _).trans (min_le_left _ _)
  have ht_E : t ≤ |E₀ k₀ i₀ j₀| := (min_le_left _ _).trans (min_le_right _ _)
  have ht_gap : t ≤ gap / (2 * lam) := min_le_right _ _
  have ht_L : t < tFrobNorm L₀ := by
    have h1 : gap / (2 * lam) < tFrobNorm L₀ / 2 := by
      rw [div_lt_div_iff₀ (mul_pos (by norm_num) hlam_pos) (by norm_num)]
      have : 0 < 1 + Real.sqrt (r : ℝ) := by positivity
      dsimp [gap]; nlinarith
    linarith [ht_gap, h1, hLpos]
  have hLsub_pos : 0 < tFrobNorm L₀ - t := sub_pos.mpr ht_L
  set W : Tensor3 n₁ n₂ n₃ := tensorSign E₀ k₀ i₀ j₀ • unitTensor i₀ j₀ k₀
  set Z : Tensor3 n₁ n₂ n₃ := t • W
  have hZ_frob : tFrobNorm Z = t := by
    have hW_frob : tFrobNorm W = 1 := by
      rw [tFrobNorm_smul, hs_abs, one_mul, tFrobNorm_def, tFrobNormSq_def,
        tFrobInner_unitTensor_right, unitTensor_apply]
      simp
    rw [tFrobNorm_smul, hW_frob, mul_one, abs_of_pos htpos]
  have hZ_nuc : tensorNuclearNorm Z ≤ t := by
    have hW_nuc : tensorNuclearNorm W ≤ 1 := by
      rw [tensorNuclearNorm_smul, hs_abs, one_mul]
      exact tensorNuclearNorm_unitTensor_le_one i₀ j₀ k₀
    rw [tensorNuclearNorm_smul, abs_of_pos htpos]
    simpa using mul_le_mul_of_nonneg_left hW_nuc htpos.le
  have hl1_eq := tensorL1Norm_sub_smul_unitTensor hEk ht_E
  have hL_lb : tFrobNorm L₀ - t ≤ tFrobNorm (L₀ + Z) := by
    have htri : tFrobNorm L₀ ≤ tFrobNorm (L₀ + Z) + tFrobNorm (-Z) := by
      simpa [add_assoc] using tFrobNorm_add_le (L₀ + Z) (-Z)
    rw [tFrobNorm_neg, hZ_frob] at htri; linarith
  have hnuc_ub : tensorNuclearNorm (L₀ + Z) ≤ tensorNuclearNorm L₀ + t :=
    (tensorNuclearNorm_add_le L₀ Z).trans (add_le_add_right hZ_nuc (tensorNuclearNorm L₀))
  have htnf_diff :
      tnfNorm (L₀ + Z) - tnfNorm L₀ ≤ t * (1 + Real.sqrt (r : ℝ)) / (tFrobNorm L₀ - t) := by
    rw [tnfNorm_def, tnfNorm_def]
    have hdiv1 : tensorNuclearNorm (L₀ + Z) / tFrobNorm (L₀ + Z) ≤
        (tensorNuclearNorm L₀ + t) / (tFrobNorm L₀ - t) :=
      div_le_div₀ (add_nonneg (tensorNuclearNorm_nonneg L₀) htpos.le) hnuc_ub hLsub_pos hL_lb
    have hsub_eq :
        (tensorNuclearNorm L₀ + t) / (tFrobNorm L₀ - t) - tensorNuclearNorm L₀ / tFrobNorm L₀ =
          t * (tFrobNorm L₀ + tensorNuclearNorm L₀) / (tFrobNorm L₀ * (tFrobNorm L₀ - t)) := by
      field_simp [hLpos.ne', hLsub_pos.ne']; ring
    have hbound :
        t * (tFrobNorm L₀ + tensorNuclearNorm L₀) / (tFrobNorm L₀ * (tFrobNorm L₀ - t)) ≤
          t * (1 + Real.sqrt (r : ℝ)) / (tFrobNorm L₀ - t) := by
      rw [show t * (1 + Real.sqrt (r : ℝ)) / (tFrobNorm L₀ - t) =
          t * (tFrobNorm L₀ + Real.sqrt (r : ℝ) * tFrobNorm L₀) /
            (tFrobNorm L₀ * (tFrobNorm L₀ - t)) by field_simp [hLpos.ne', hLsub_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (mul_nonneg hLpos.le hLsub_pos.le)
      exact mul_le_mul_of_nonneg_left (add_le_add_right hNucL (tFrobNorm L₀)) htpos.le
    linarith
  have hrate_lt : (1 + Real.sqrt (r : ℝ)) / (tFrobNorm L₀ - t) < lam := by
    rw [div_lt_iff₀ hLsub_pos]
    have h2lam : lam * t ≤ gap / 2 := by
      calc lam * t ≤ lam * (gap / (2 * lam)) := mul_le_mul_of_nonneg_left ht_gap hlam_pos.le
        _ = gap / 2 := by field_simp [hlam_pos.ne']
    dsimp [gap] at h2lam; linarith
  have hstrict : tnfObjective lam (L₀ + Z) (E₀ - Z) < tnfObjective lam L₀ E₀ := by
    rw [tnfObjective_def, tnfObjective_def, hl1_eq]
    have hmul := mul_lt_mul_of_pos_left hrate_lt htpos
    rw [mul_div_assoc'] at hmul; linarith
  have hle := hopt Z (by rw [hZ_frob]; exact ht_bar)
  linarith

/-- Explicit `128 × 128 × 1` standing-hypothesis realization of Theorem 1 (`thm:TRPCA1`): exhibits
a rank-`1` tensor `L₀` (`tubalRank L₀ = 1`, `SatisfiesIncoherence U V 1`) and a nonzero sparse
tensor `E₀ ≠ 0` (`m = 2 = 2 γ n₁ n₂ n₃` with symmetric `±1` entries), parameters `μ = 1`,
`γ = 1 / 128 ^ 2`, `lam = 2`, `c_r = 1`, `c_γ = 1`, proving every standing and local hypothesis
(including eq. `(inequality:rankTRPCA)`, interval well-definedness, and strict membership of `lam`
in the open interval) holds simultaneously alongside `¬ IsLocalMinTNF lam L₀ E₀`. -/
theorem theorem_1_standing_nonvacuous :
    ∃ (L₀ E₀ : Tensor3 128 128 1) (U : Tensor3 128 1 1) (S : Tensor3 1 1 1) (V : Tensor3 128 1 1)
      (μ γ lam c_r c_γ : ℝ),
      0 < μ ∧ 0 < c_r ∧ 0 < c_γ ∧ 0 ≤ γ ∧ γ < 1 / 2 ∧
      tubalRank L₀ = 1 ∧
      IsSkinnyTSVD L₀ U S V ∧
      SatisfiesIncoherence U V μ ∧
      E₀ ≠ 0 ∧
      (tensorSupport E₀).card = 2 ∧
      ((tensorSupport E₀).card : ℝ) = 2 * γ * (128 : ℝ) * 128 * 1 ∧
      (Finset.univ.filter fun p : Fin 1 × Fin 128 × Fin 128 ↦ 0 < E₀ p.1 p.2.1 p.2.2).card =
        1 ∧
      (Finset.univ.filter fun p : Fin 1 × Fin 128 × Fin 128 ↦ E₀ p.1 p.2.1 p.2.2 < 0).card =
        1 ∧
      (1 : ℝ) ≤ min (128 : ℝ) (c_r * 128 * 1 / (μ * (Real.log ((128 : ℝ) * 1)) ^ 2)) ∧
      γ ≤ 1 / 2 - c_γ * μ * 1 * Real.log ((128 : ℝ) * 1) / ((128 : ℝ) * 1) ∧
      2 * Real.sqrt 6 <
        ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) *
          tFrobNorm L₀ ∧
      Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) <
        (1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * μ * ((1 : ℕ) : ℝ))) ∧
      max
        (2 * Real.sqrt (6 * ((1 : ℕ) : ℝ)) *
          (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) /
          (((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * Real.sqrt (1 - 2 * γ) *
            tFrobNorm L₀ - 2 * Real.sqrt 6))
        (Real.sqrt (Real.log (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) /
          (((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2))) < lam ∧
      lam <
        ((1 / 4 : ℝ) * Real.sqrt (((128 : ℕ) : ℝ) / (2 * μ * ((1 : ℕ) : ℝ))) -
          Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ))) *
          ((128 : ℕ) : ℝ) * ((128 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ∧
      ¬ IsLocalMinTNF lam L₀ E₀ := by
  classical
  let γ₀ : ℝ := 1 / 128 ^ 2
  have hγ0_nn : 0 ≤ γ₀ := by dsimp [γ₀]; positivity
  have hγ0_half : γ₀ < 1 / 2 := by dsimp [γ₀]; norm_num
  rcases sample_interval_checks (γ := γ₀) (by dsimp [γ₀]; norm_num) with
    ⟨hwell1, hwell2, hlow, hupp⟩
  have hEne : sampleE ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [sampleE, unitTensor_apply] at h00
  have hsupp : tensorSupport sampleE = {(0, 0, 0), (0, 1, 1)} := by
    ext ⟨k, i, j⟩; fin_cases k; rw [mem_tensorSupport]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, sampleE,
      Pi.sub_apply, Matrix.sub_apply, unitTensor_apply]
    by_cases h1 : i = 0 ∧ j = 0 <;> by_cases h2 : i = 1 ∧ j = 1
    · exfalso; have : (0 : Fin 128) = 1 := h1.1.symm.trans h2.1; simp at this
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]
  have hcard2 : (tensorSupport sampleE).card = 2 := by rw [hsupp, Finset.card_pair (by decide)]
  have hpos_set :
      (Finset.univ.filter fun p : Fin 1 × Fin 128 × Fin 128 ↦ 0 < sampleE p.1 p.2.1 p.2.2) =
        {(0, 0, 0)} := by
    ext ⟨k, i, j⟩; fin_cases k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      sampleE, Pi.sub_apply, Matrix.sub_apply, unitTensor_apply]
    by_cases h1 : i = 0 ∧ j = 0 <;> by_cases h2 : i = 1 ∧ j = 1
    · exfalso; have : (0 : Fin 128) = 1 := h1.1.symm.trans h2.1; simp at this
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]
  have hneg_set :
      (Finset.univ.filter fun p : Fin 1 × Fin 128 × Fin 128 ↦ sampleE p.1 p.2.1 p.2.2 < 0) =
        {(0, 1, 1)} := by
    ext ⟨k, i, j⟩; fin_cases k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      sampleE, Pi.sub_apply, Matrix.sub_apply, unitTensor_apply]
    by_cases h1 : i = 0 ∧ j = 0 <;> by_cases h2 : i = 1 ∧ j = 1
    · exfalso; have : (0 : Fin 128) = 1 := h1.1.symm.trans h2.1; simp at this
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]
  have hrank_ineq :
      (1 : ℝ) ≤ min (128 : ℝ) (1 * 128 * 1 / (1 * (Real.log ((128 : ℝ) * 1)) ^ 2)) := by
    refine le_min (by norm_num) ?_
    have hlog_nn : 0 ≤ Real.log ((128 : ℝ) * 1) := Real.log_nonneg (by norm_num)
    have hlog_sq : (Real.log ((128 : ℝ) * 1)) ^ 2 < 25 := by nlinarith [log_128_lt_five]
    have hlog_pos : 0 < (Real.log ((128 : ℝ) * 1)) ^ 2 :=
      sq_pos_of_pos (Real.log_pos (by norm_num))
    rw [one_mul, mul_one, one_mul]
    rw [mul_one] at hlog_sq hlog_pos
    rw [one_le_div hlog_pos]
    linarith
  have hgamma_ineq : γ₀ ≤ 1 / 2 - 1 * 1 * 1 * Real.log ((128 : ℝ) * 1) / ((128 : ℝ) * 1) := by
    have hdiv : Real.log ((128 : ℝ) * 1) / ((128 : ℝ) * 1) < 5 / 128 := by
      have h5 := log_128_lt_five
      rw [mul_one] at h5 ⊢
      rw [div_lt_iff₀ (by norm_num)]
      linarith
    dsimp [γ₀]
    linarith
  have hnot_min : ¬ IsLocalMinTNF 2 sampleL sampleE :=
    theorem_1_refuted isSkinnyTSVD_sampleL (le_refl 1) hEne hγ0_nn (by norm_num)
      (by norm_num) hwell1 (le_trans (le_max_left _ _) hlow.le)
  exact ⟨sampleL, sampleE, sampleU, sampleS, sampleU, 1, γ₀, 2, 1, 1,
    by norm_num, by norm_num, by norm_num, hγ0_nn, hγ0_half,
    tubalRank_sampleL, isSkinnyTSVD_sampleL, satisfiesIncoherence_sampleU, hEne,
    hcard2, by rw [hcard2]; dsimp [γ₀]; norm_num, by rw [hpos_set, Finset.card_singleton],
    by rw [hneg_set, Finset.card_singleton], hrank_ineq, hgamma_ineq, hwell1, hwell2,
    hlow, hupp, hnot_min⟩

end RefutationAndNonVacuity

end Papers.arxiv_2505_04063
