module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2508_12938.TwoQubitCHSH

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Jordan Two-Projector Decomposition and Algebraic Commuting CHSH Bound

This module formalizes two foundational components of Appendix Section 3 (`eqn45`, `eqn83`) of
Bhattacharyya–Chatterjee–Agrawal–Deb (`arXiv:2508.12938v1`):

1. **Commuting CHSH bound (`≤ 2`)**: for any four Hermitian involutions where either Alice's pair
   or Bob's pair commutes, `generalCHSH A0 A1 B2 B3 ^ 2 = 4 • 1` and `|Re Tr(ρ * CHSH)| ≤ 2`.
2. **Finite-dimensional Jordan two-projector decomposition (`eqn45`)**: any two Hermitian projectors
   `P, Q : Matrix d d 𝕜` are simultaneously unitarily block-diagonalizable into `1 × 1` commuting
   blocks and `2 × 2` blocks `(angleProj 𝕜 0, angleProj 𝕜 (φ i))` with `φ i ∈ (0, π)`.

## Main declarations

- `Papers.«arxiv-2508.12938».generalCHSH_sq_of_commute`,
  `Papers.«arxiv-2508.12938».l2_opNorm_generalCHSH_le_two_of_commute`,
  `Papers.«arxiv-2508.12938».abs_re_trace_mul_generalCHSH_le_two_of_commute`.
- `Papers.«arxiv-2508.12938».jordanBlockMat0`, `Papers.«arxiv-2508.12938».jordanBlockMat1`,
  `Papers.«arxiv-2508.12938».jordan_two_projector_decomp`.

## Source correspondence

- Appendix Section 3 (`eqn45`, `eqn83`): `jordan_two_projector_decomp`,
  `abs_re_trace_mul_generalCHSH_le_two_of_commute`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938

/-! ### 1. Algebraic commuting CHSH bound (`|Re Tr(ρ CHSH)| ≤ 2`) -/

section CommutingCHSH

/-- Square identity `CHSH^2 = 4 • 1` when either Alice's or Bob's observables commute. -/
theorem generalCHSH_sq_of_commute {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {A0 A1 : Matrix dA dA 𝕜} {B2 B3 : Matrix dB dB 𝕜}
    (hA0 : A0 * A0 = 1) (hA1 : A1 * A1 = 1) (hB2 : B2 * B2 = 1) (hB3 : B3 * B3 = 1)
    (hcomm : A0 * A1 = A1 * A0 ∨ B2 * B3 = B3 * B2) :
    generalCHSH A0 A1 B2 B3 * generalCHSH A0 A1 B2 B3 =
      (4 : ℝ) • (1 : Matrix (dA × dB) (dA × dB) 𝕜) := by
  have h1 : generalCHSH A0 A1 B2 B3 = A1 ⊗ₖ (B2 - B3) - A0 ⊗ₖ (B2 + B3) := by
    rw [generalCHSH_def]; ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]; ring
  have hBsub : (B2 - B3) * (B2 - B3) = 2 • (1 : Matrix dB dB 𝕜) - (B2 * B3 + B3 * B2) := by
    rw [sub_mul, mul_sub, mul_sub, hB2, hB3, two_smul]; abel
  have hBadd : (B2 + B3) * (B2 + B3) = 2 • (1 : Matrix dB dB 𝕜) + (B2 * B3 + B3 * B2) := by
    rw [add_mul, mul_add, mul_add, hB2, hB3, two_smul]; abel
  have hBmix1 : (B2 - B3) * (B2 + B3) = B2 * B3 - B3 * B2 := by
    rw [sub_mul, mul_add, mul_add, hB2, hB3]; abel
  have hBmix2 : (B2 + B3) * (B2 - B3) = -(B2 * B3 - B3 * B2) := by
    rw [add_mul, mul_sub, mul_sub, hB2, hB3]; abel
  have hsum : (1 : Matrix dA dA 𝕜) ⊗ₖ ((B2 - B3) ^ 2) +
      (1 : Matrix dA dA 𝕜) ⊗ₖ ((B2 + B3) ^ 2) =
      (4 : ℝ) • (1 : Matrix (dA × dB) (dA × dB) 𝕜) := by
    rw [sq, hBsub, sq, hBadd]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, RCLike.real_smul_eq_coe_mul, two_smul]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;>
      simp only [ha, hb, Prod.mk.injEq, and_self, and_false, false_and, ↓reduceIte,
        one_mul, mul_one, zero_mul, mul_zero, add_zero] <;>
      push_cast <;> ring
  have hcross : (A1 * A0) ⊗ₖ ((B2 - B3) * (B2 + B3)) +
      (A0 * A1) ⊗ₖ ((B2 + B3) * (B2 - B3)) = 0 := by
    rw [hBmix1, hBmix2]
    rcases hcomm with hA | hB
    · rw [hA]; ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]; ring
    · rw [hB, sub_self, neg_zero, Matrix.kronecker_zero, Matrix.kronecker_zero, add_zero]
  rw [h1, sub_mul, mul_sub, mul_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA0, hA1]
  have hre : (1 : Matrix dA dA 𝕜) ⊗ₖ ((B2 - B3) * (B2 - B3)) -
      (A1 * A0) ⊗ₖ ((B2 - B3) * (B2 + B3)) -
      ((A0 * A1) ⊗ₖ ((B2 + B3) * (B2 - B3)) - (1 : Matrix dA dA 𝕜) ⊗ₖ ((B2 + B3) * (B2 + B3))) =
      ((1 : Matrix dA dA 𝕜) ⊗ₖ ((B2 - B3) ^ 2) + (1 : Matrix dA dA 𝕜) ⊗ₖ ((B2 + B3) ^ 2)) -
      ((A1 * A0) ⊗ₖ ((B2 - B3) * (B2 + B3)) + (A0 * A1) ⊗ₖ ((B2 + B3) * (B2 - B3))) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [sq, Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [hre, hsum, hcross, sub_zero]

section CommOpNorm

open scoped Matrix.Norms.L2Operator

/-- Spectral norm bound `‖CHSH‖_op ≤ 2` when either Alice's or Bob's observables commute. -/
theorem l2_opNorm_generalCHSH_le_two_of_commute {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dA] [Nonempty dB]
    {A0 A1 : Matrix dA dA 𝕜} {B2 B3 : Matrix dB dB 𝕜}
    (hA0h : A0.IsHermitian) (hA1h : A1.IsHermitian) (hB2h : B2.IsHermitian)
    (hB3h : B3.IsHermitian) (hA0 : A0 * A0 = 1) (hA1 : A1 * A1 = 1) (hB2 : B2 * B2 = 1)
    (hB3 : B3 * B3 = 1) (hcomm : A0 * A1 = A1 * A0 ∨ B2 * B3 = B3 * B2) :
    ‖generalCHSH A0 A1 B2 B3‖ ≤ 2 := by
  let M := generalCHSH A0 A1 B2 B3
  have hM : M.IsHermitian := isHermitian_generalCHSH hA0h hA1h hB2h hB3h
  have hMsq : Mᴴ * M = (4 : ℝ) • (1 : Matrix (dA × dB) (dA × dB) 𝕜) := by
    rw [hM.eq]; exact generalCHSH_sq_of_commute hA0 hA1 hB2 hB3 hcomm
  have hmem := (Matrix.isGreatest_spectrum_conjTranspose_mul_self M).1
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hMsq, ← sub_smul] at hmem
  have hsq : ‖M‖ ^ 2 = 4 := by
    by_contra hne
    have hne' : ‖M‖ ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hne
    exact hmem (isUnit_iff_exists_inv.mpr ⟨((‖M‖ ^ 2 - 4)⁻¹ : ℝ) • 1,
      by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hne', one_smul]⟩)
  nlinarith [norm_nonneg M]

/-- Classical CHSH bound `|Re Tr(ρ CHSH)| ≤ 2` when either party's observables commute. -/
theorem abs_re_trace_mul_generalCHSH_le_two_of_commute {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] {A0 A1 : Matrix dA dA 𝕜}
    {B2 B3 : Matrix dB dB 𝕜} (hA0h : A0.IsHermitian) (hA1h : A1.IsHermitian)
    (hB2h : B2.IsHermitian) (hB3h : B3.IsHermitian) (hA0 : A0 * A0 = 1) (hA1 : A1 * A1 = 1)
    (hB2 : B2 * B2 = 1) (hB3 : B3 * B3 = 1) (hcomm : A0 * A1 = A1 * A0 ∨ B2 * B3 = B3 * B2)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    |RCLike.re (ρ * generalCHSH A0 A1 B2 B3).trace| ≤ 2 := by
  have hne : Nonempty (dA × dB) := hρ.nonempty
  let _ : Nonempty dA := ⟨hne.some.1⟩
  let _ : Nonempty dB := ⟨hne.some.2⟩
  have htr : ρ.traceNorm = 1 := by rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]
  have hop := l2_opNorm_generalCHSH_le_two_of_commute hA0h hA1h hB2h hB3h hA0 hA1 hB2 hB3 hcomm
  rw [abs_le]; constructor
  · have h1 := re_trace_mul_le_l2_opNorm_mul_traceNorm (-generalCHSH A0 A1 B2 B3) ρ
    rw [Matrix.trace_mul_comm, Matrix.mul_neg, Matrix.trace_neg, map_neg, norm_neg, htr,
      mul_one] at h1
    linarith
  · have h1 := re_trace_mul_le_l2_opNorm_mul_traceNorm (generalCHSH A0 A1 B2 B3) ρ
    rw [Matrix.trace_mul_comm, htr, mul_one] at h1
    exact h1.trans hop

end CommOpNorm

end CommutingCHSH

/-! ### 2. Finite-dimensional Jordan two-projector decomposition (`eqn45`) -/

section JordanDecomposition

/-- Block matrix entry for the first projector in a Jordan decomposition: `1 × 1` scalar
`0`/`1` on `Sum.inl k` and `Q(0)` on `Sum.inr i`. -/
def jordanBlockMat0 (𝕜 : Type*) [RCLike 𝕜] {k₁ k₂ : ℕ} (p₁ : Fin k₁ → Bool)
    (b : Fin k₁ ⊕ Fin k₂) :
    Matrix (Fin (if b.isLeft then 1 else 2)) (Fin (if b.isLeft then 1 else 2)) 𝕜 :=
  match b with
  | .inl k => if p₁ k then 1 else 0
  | .inr _ => angleProj 𝕜 0

/-- Block matrix entry for the second projector in a Jordan decomposition: `1 × 1` scalar
`0`/`1` on `Sum.inl k` and `Q(φ i)` on `Sum.inr i`. -/
def jordanBlockMat1 (𝕜 : Type*) [RCLike 𝕜] {k₁ k₂ : ℕ} (q₁ : Fin k₁ → Bool) (φ : Fin k₂ → ℝ)
    (b : Fin k₁ ⊕ Fin k₂) :
    Matrix (Fin (if b.isLeft then 1 else 2)) (Fin (if b.isLeft then 1 else 2)) 𝕜 :=
  match b with
  | .inl k => if q₁ k then 1 else 0
  | .inr i => angleProj 𝕜 (φ i)

theorem jordanBlockMat0_inl {𝕜 : Type*} [RCLike 𝕜] {k₁ k₂ : ℕ} (p₁ : Fin k₁ → Bool) (k : Fin k₁) :
    jordanBlockMat0 𝕜 (k₂ := k₂) p₁ (.inl k) = if p₁ k then 1 else 0 := by rfl

theorem jordanBlockMat0_inr {𝕜 : Type*} [RCLike 𝕜] {k₁ k₂ : ℕ} (p₁ : Fin k₁ → Bool) (i : Fin k₂) :
    jordanBlockMat0 𝕜 p₁ (.inr i) = angleProj 𝕜 0 := by rfl

theorem jordanBlockMat1_inl {𝕜 : Type*} [RCLike 𝕜] {k₁ k₂ : ℕ} (q₁ : Fin k₁ → Bool) (φ : Fin k₂ → ℝ)
    (k : Fin k₁) : jordanBlockMat1 𝕜 q₁ φ (.inl k) = if q₁ k then 1 else 0 := by rfl

theorem jordanBlockMat1_inr {𝕜 : Type*} [RCLike 𝕜] {k₁ k₂ : ℕ} (q₁ : Fin k₁ → Bool) (φ : Fin k₂ → ℝ)
    (i : Fin k₂) : jordanBlockMat1 𝕜 q₁ φ (.inr i) = angleProj 𝕜 (φ i) := by rfl

private def jordanSumOp {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (TP TQ : E →ₗ[𝕜] E) (W : Submodule 𝕜 E) (hP : ∀ x ∈ W, TP x ∈ W)
    (hQ : ∀ x ∈ W, TQ x ∈ W) : W →ₗ[𝕜] W :=
  (TP + TQ).restrict (fun x hx ↦ W.add_mem (hP x hx) (hQ x hx))

private lemma jordan_block_step {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (TP TQ : E →ₗ[𝕜] E) (hTPs : TP.IsSymmetric) (hTQs : TQ.IsSymmetric)
    (hTP2 : ∀ x, TP (TP x) = TP x) (hTQ2 : ∀ x, TQ (TQ x) = TQ x)
    (W : Submodule 𝕜 E) (hP : ∀ x ∈ W, TP x ∈ W) (hQ : ∀ x ∈ W, TQ x ∈ W)
    (hpos : 0 < Module.finrank 𝕜 W) :
    (∃ (u : E) (p q : Bool), u ∈ W ∧ ‖u‖ = 1 ∧
        TP u = (if p then (1 : 𝕜) else 0) • u ∧ TQ u = (if q then (1 : 𝕜) else 0) • u) ∨
      (∃ (e0 e1 : E) (φ : ℝ), e0 ∈ W ∧ e1 ∈ W ∧ ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ ⟪e0, e1⟫_𝕜 = 0 ∧
        φ ∈ Set.Ioo 0 Real.pi ∧
        TP e0 = e0 ∧ TP e1 = 0 ∧
        TQ e0 = ((Real.cos (φ / 2) ^ 2 : ℝ) : 𝕜) • e0 +
          ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : 𝕜) • e1 ∧
        TQ e1 = ((Real.cos (φ / 2) * Real.sin (φ / 2) : ℝ) : 𝕜) • e0 +
          ((Real.sin (φ / 2) ^ 2 : ℝ) : 𝕜) • e1) := by
  obtain ⟨v, μ, hvW, hv_norm, hSv⟩ : ∃ (v : E) (μ : ℝ),
      v ∈ W ∧ ‖v‖ = 1 ∧ TP v + TQ v = (μ : 𝕜) • v := by
    let S := jordanSumOp TP TQ W hP hQ
    have hSs : S.IsSymmetric := (hTPs.add hTQs).restrict_invariant _
    let b := hSs.eigenvectorBasis (rfl : Module.finrank 𝕜 W = Module.finrank 𝕜 W)
    let i0 : Fin (Module.finrank 𝕜 W) := ⟨0, hpos⟩
    exact ⟨(b i0).1, hSs.eigenvalues rfl i0, (b i0).2, b.orthonormal.1 i0,
      congrArg Subtype.val (hSs.apply_eigenvectorBasis rfl i0)⟩
  have hPnorm : ⟪TP v, TP v⟫_𝕜 = ⟪v, TP v⟫_𝕜 := by
    calc ⟪TP v, TP v⟫_𝕜 = ⟪v, TP (TP v)⟫_𝕜 := hTPs v (TP v)
    _ = ⟪v, TP v⟫_𝕜 := by rw [hTP2]
  have hQnorm : ⟪TQ v, TQ v⟫_𝕜 = ⟪v, TQ v⟫_𝕜 := by
    calc ⟪TQ v, TQ v⟫_𝕜 = ⟪v, TQ (TQ v)⟫_𝕜 := hTQs v (TQ v)
    _ = ⟪v, TQ v⟫_𝕜 := by rw [hTQ2]
  have hμ_sum : ‖TP v‖ ^ 2 + ‖TQ v‖ ^ 2 = μ := by
    have h1 : RCLike.re ⟪v, TP v + TQ v⟫_𝕜 = μ := by
      rw [hSv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp
    rw [inner_add_right, map_add, ← hPnorm, ← hQnorm,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simpa [RCLike.ofReal_re] using h1
  have hproj_diff (T : E →ₗ[𝕜] E) (hTs : T.IsSymmetric) (hT2 : ∀ x, T (T x) = T x) :
      ‖v - T v‖ ^ 2 = 1 - ‖T v‖ ^ 2 := by
    have hTn : ⟪T v, T v⟫_𝕜 = ⟪v, T v⟫_𝕜 := by rw [hTs v (T v), hT2]
    have hTv : ⟪T v, v⟫_𝕜 = ⟪T v, T v⟫_𝕜 := by rw [hTs v v, ← hTn]
    have h1 : ⟪v - T v, v - T v⟫_𝕜 = ⟪v, v⟫_𝕜 - ⟪T v, T v⟫_𝕜 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hTv, hTn]; ring
    have h2 := congrArg RCLike.re h1
    rw [inner_self_eq_norm_sq_to_K, map_sub, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, hv_norm] at h2
    simp only [← RCLike.ofReal_pow, RCLike.ofReal_re, one_pow, map_one, RCLike.one_re] at h2
    exact h2
  have hP_diff := hproj_diff TP hTPs hTP2
  have hQ_diff := hproj_diff TQ hTQs hTQ2
  have hP_le : ‖TP v‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v - TP v‖]
  have hQ_le : ‖TQ v‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖v - TQ v‖]
  have hμ_ge : 0 ≤ μ := by nlinarith [sq_nonneg ‖TP v‖, sq_nonneg ‖TQ v‖]
  have hμ_le : μ ≤ 2 := by linarith
  by_cases hμ0 : μ = 0
  · rw [hμ0] at hμ_sum
    have hP0 : ‖TP v‖ = 0 := by nlinarith [sq_nonneg ‖TP v‖, sq_nonneg ‖TQ v‖]
    have hQ0 : ‖TQ v‖ = 0 := by nlinarith [sq_nonneg ‖TP v‖, sq_nonneg ‖TQ v‖]
    left; exact ⟨v, false, false, hvW, hv_norm, by simp [norm_eq_zero.mp hP0],
      by simp [norm_eq_zero.mp hQ0]⟩
  by_cases hμ2 : μ = 2
  · rw [hμ2] at hμ_sum
    have hPv1 : ‖v - TP v‖ ^ 2 = 0 := by linarith
    have hQv1 : ‖v - TQ v‖ ^ 2 = 0 := by linarith
    have hPv : TP v = v := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hPv1))).symm
    have hQv : TQ v = v := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hQv1))).symm
    left; exact ⟨v, true, true, hvW, hv_norm, by simp [hPv], by simp [hQv]⟩
  by_cases hμ1 : μ = 1
  · have hsum1 : TP v + TQ v = v := by rw [hμ1] at hSv; simpa using hSv
    by_cases hTP0 : TP v = 0
    · left; refine ⟨v, false, true, hvW, hv_norm, by simp [hTP0], ?_⟩
      simpa [hTP0] using hsum1
    · let u : E := ((‖TP v‖⁻¹ : ℝ) : 𝕜) • TP v
      have huW : u ∈ W := W.smul_mem _ (hP v hvW)
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hTP0)]
      have hTPu : TP u = u := by simp [u, map_smul, hTP2]
      have hTQu : TQ u = 0 := by
        have hTQPv : TQ (TP v) = 0 := by
          have := congrArg TQ hsum1
          rw [map_add, hTQ2, add_comm] at this
          exact add_eq_left.mp this
        simp [u, map_smul, hTQPv]
      left; exact ⟨u, true, false, huW, hu_norm, by simp [hTPu], by simp [hTQu]⟩
  · have hμ_gt0 : 0 < μ := lt_of_le_of_ne hμ_ge (Ne.symm hμ0)
    have hμ_lt2 : μ < 2 := lt_of_le_of_ne hμ_le hμ2
    have hTPQv : TP (TQ v) = ((μ - 1 : ℝ) : 𝕜) • TP v := by
      have h1 := congrArg TP hSv
      rw [map_add, hTP2, map_smul] at h1
      calc
        TP (TQ v) = (μ : 𝕜) • TP v - TP v := eq_sub_of_add_eq' h1
        _ = ((μ - 1 : ℝ) : 𝕜) • TP v := by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    have hTQPv : TQ (TP v) = ((μ - 1 : ℝ) : 𝕜) • TQ v := by
      have h1 := congrArg TQ hSv
      rw [map_add, hTQ2, map_smul] at h1
      calc
        TQ (TP v) = (μ : 𝕜) • TQ v - TQ v := eq_sub_of_add_eq h1
        _ = ((μ - 1 : ℝ) : 𝕜) • TQ v := by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
    have hinner1 : ⟪TP v, TQ v⟫_𝕜 = ((μ - 1 : ℝ) : 𝕜) * ⟪TP v, TP v⟫_𝕜 := by
      calc
        ⟪TP v, TQ v⟫_𝕜 = ⟪v, TP (TQ v)⟫_𝕜 := hTPs v (TQ v)
        _ = ((μ - 1 : ℝ) : 𝕜) * ⟪v, TP v⟫_𝕜 := by rw [hTPQv, inner_smul_right]
        _ = ((μ - 1 : ℝ) : 𝕜) * ⟪TP v, TP v⟫_𝕜 := by rw [← hPnorm]
    have hinner2 : ⟪TP v, TQ v⟫_𝕜 = ((μ - 1 : ℝ) : 𝕜) * ⟪TQ v, TQ v⟫_𝕜 := by
      calc
        ⟪TP v, TQ v⟫_𝕜 = ⟪TQ (TP v), v⟫_𝕜 := (hTQs (TP v) v).symm
        _ = ((μ - 1 : ℝ) : 𝕜) * ⟪TQ v, v⟫_𝕜 := by
          rw [hTQPv, inner_smul_left]; simp [RCLike.conj_ofReal]
        _ = ((μ - 1 : ℝ) : 𝕜) * ⟪TQ v, TQ v⟫_𝕜 := by rw [hTQs v v, ← hQnorm]
    have hnorms_eq : ‖TP v‖ ^ 2 = ‖TQ v‖ ^ 2 := by
      have h3 := congrArg RCLike.re (hinner1.symm.trans hinner2)
      simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        RCLike.ofReal_re] at h3
      exact mul_left_cancel₀ (sub_ne_zero.mpr hμ1) h3
    have hTP_sq : ‖TP v‖ ^ 2 = μ / 2 := by linarith
    have hTP0 : TP v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hTP_sq; linarith
    let w : E := v - TP v
    have hw_orth : ⟪TP v, w⟫_𝕜 = 0 := by
      rw [inner_sub_right, ← hTP2 v, hTPs (TP v) v, hTP2 v, sub_self]
    have hw_sq : ‖w‖ ^ 2 = (2 - μ) / 2 := by change ‖v - TP v‖ ^ 2 = _; linarith
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_sq; linarith
    let s : ℝ := if 1 < μ then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_mul : s * (μ - 1) = |μ - 1| := by
      dsimp [s]; split_ifs with h
      · rw [one_mul, abs_of_pos (sub_pos.mpr h)]
      · have hlt : μ - 1 < 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hμ1)
        rw [abs_of_neg hlt]; ring
    let e0 : E := ((‖TP v‖⁻¹ : ℝ) : 𝕜) • TP v
    let e1 : E := ((s * ‖w‖⁻¹ : ℝ) : 𝕜) • w
    let c : ℝ := |μ - 1|
    have hc_pos : 0 < c := abs_pos.mpr (sub_ne_zero.mpr hμ1)
    have hc_lt1 : c < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    let φ : ℝ := 2 * Real.arccos c
    have hφ_mem : φ ∈ Set.Ioo 0 Real.pi := by
      refine ⟨?_, ?_⟩
      · have : 0 < Real.arccos c := by
          rw [← Real.arccos_one]
          exact Real.strictAntiOn_arccos ⟨by linarith, hc_lt1.le⟩ ⟨by norm_num, le_rfl⟩ hc_lt1
        dsimp [φ]; linarith
      · have := Real.arccos_lt_pi_div_two.mpr hc_pos
        dsimp [φ]; linarith
    have hcos : Real.cos (φ / 2) = c := by
      rw [show φ / 2 = Real.arccos c by dsimp [φ]; ring]
      exact Real.cos_arccos (by linarith) hc_lt1.le
    have hsin : Real.sin (φ / 2) = Real.sqrt (μ * (2 - μ)) := by
      rw [show φ / 2 = Real.arccos c by dsimp [φ]; ring, Real.sin_arccos]
      congr 1; dsimp [c]; rw [sq_abs]; ring
    have hTPnorm : ‖TP v‖ = Real.sqrt (μ / 2) := by
      rw [← hTP_sq, Real.sqrt_sq (norm_nonneg _)]
    have hwnorm : ‖w‖ = Real.sqrt ((2 - μ) / 2) := by
      rw [← hw_sq, Real.sqrt_sq (norm_nonneg _)]
    have hTQ_v : TQ v = ((μ - 1 : ℝ) : 𝕜) • TP v + (μ : 𝕜) • w := by
      have h1 : TQ v = (μ : 𝕜) • v - TP v := eq_sub_of_add_eq' hSv
      have hv_sp : (μ : 𝕜) • v = (μ : 𝕜) • TP v + (μ : 𝕜) • w := by
        rw [← smul_add, add_sub_cancel]
      rw [h1, hv_sp]
      calc
        (μ : 𝕜) • TP v + (μ : 𝕜) • w - TP v = ((μ : 𝕜) - 1) • TP v + (μ : 𝕜) • w := by
          rw [sub_smul, one_smul]; abel
        _ = ((μ - 1 : ℝ) : 𝕜) • TP v + (μ : 𝕜) • w := by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one]
    have hTQ_u0 : TQ (TP v) = (((μ - 1) ^ 2 : ℝ) : 𝕜) • TP v +
        (((μ - 1) * μ : ℝ) : 𝕜) • w := by
      rw [hTQPv, hTQ_v, smul_add, smul_smul, smul_smul]
      congr 1 <;> [push_cast; push_cast] <;> ring_nf
    have hTQ_w : TQ w = (((2 - μ) * (μ - 1) : ℝ) : 𝕜) • TP v +
        (((2 - μ) * μ : ℝ) : 𝕜) • w := by
      have h1 : TQ w = TQ v - TQ (TP v) := by dsimp [w]; rw [map_sub]
      rw [h1, hTQ_v, hTQ_u0]
      have h_sub : ∀ (a₁ b₁ a₂ b₂ : 𝕜),
          (a₁ • TP v + b₁ • w) - (a₂ • TP v + b₂ • w) =
            (a₁ - a₂) • TP v + (b₁ - b₂) • w := fun a₁ b₁ a₂ b₂ ↦ by
        rw [sub_smul, sub_smul]; abel
      rw [h_sub]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have hTPnorm_pos : 0 < ‖TP v‖ := norm_pos_iff.mpr hTP0
    have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have he0_norm : ‖e0‖ = 1 := by simp [e0, norm_smul, inv_mul_cancel₀ hTPnorm_pos.ne']
    have he1_norm : ‖e1‖ = 1 := by
      simp [e1, norm_smul, show |s| = 1 from by rw [← Real.sqrt_sq_eq_abs, hs_sq, Real.sqrt_one],
        inv_mul_cancel₀ hwnorm_pos.ne']
    have he01_orth : ⟪e0, e1⟫_𝕜 = 0 := by
      simp [e0, e1, inner_smul_left, inner_smul_right, hw_orth]
    have hTPe0 : TP e0 = e0 := by simp [e0, map_smul, hTP2]
    have hTPe1 : TP e1 = 0 := by simp [e1, w, map_smul, map_sub, hTP2]
    have hu_rec : TP v = (‖TP v‖ : 𝕜) • e0 := by
      simp only [e0, smul_smul]
      have hsc : (‖TP v‖ : 𝕜) * ((‖TP v‖⁻¹ : ℝ) : 𝕜) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hTPnorm_pos.ne'
      rw [hsc, one_smul]
    have hw_rec : w = ((s * ‖w‖ : ℝ) : 𝕜) • e1 := by
      simp only [e1, smul_smul]
      have hsc : ((s * ‖w‖ : ℝ) : 𝕜) * ((s * ‖w‖⁻¹ : ℝ) : 𝕜) = 1 := by
        exact_mod_cast (by
          calc (s * ‖w‖) * (s * ‖w‖⁻¹) = s ^ 2 * (‖w‖ * ‖w‖⁻¹) := by ring
          _ = 1 := by rw [hs_sq, mul_inv_cancel₀ hwnorm_pos.ne', mul_one])
      rw [hsc, one_smul]
    have hc_sq : Real.cos (φ / 2) ^ 2 = (μ - 1) ^ 2 := by rw [hcos]; dsimp [c]; rw [sq_abs]
    have hs_sq' : Real.sin (φ / 2) ^ 2 = μ * (2 - μ) := by
      rw [hsin, Real.sq_sqrt (by nlinarith)]
    have h2m_pos : 0 < 2 - μ := sub_pos.mpr hμ_lt2
    have hprod_nn : 0 ≤ μ * (2 - μ) := mul_nonneg hμ_gt0.le h2m_pos.le
    have hcs_e0 : ‖TP v‖⁻¹ * ((μ - 1) * μ) * (s * ‖w‖) =
        Real.cos (φ / 2) * Real.sin (φ / 2) := by
      have h2m : Real.sqrt ((2 - μ) / 2) / Real.sqrt (μ / 2) = Real.sqrt (μ * (2 - μ)) / μ := by
        rw [← Real.sqrt_div (div_nonneg h2m_pos.le zero_le_two),
          show ((2 - μ) / 2) / (μ / 2) = (μ * (2 - μ)) / μ ^ 2 by field_simp [hμ_gt0.ne'],
          Real.sqrt_div hprod_nn, Real.sqrt_sq hμ_gt0.le]
      calc ‖TP v‖⁻¹ * ((μ - 1) * μ) * (s * ‖w‖)
          = (s * (μ - 1)) * μ * (Real.sqrt ((2 - μ) / 2) / Real.sqrt (μ / 2)) := by
            rw [hTPnorm, hwnorm]; ring
        _ = c * μ * (Real.sqrt (μ * (2 - μ)) / μ) := by rw [hs_mul, h2m]
        _ = Real.cos (φ / 2) * Real.sin (φ / 2) := by
            rw [hcos, hsin, mul_assoc, mul_div_cancel₀ _ hμ_gt0.ne']
    have hcs_e1 : (s * ‖w‖⁻¹) * ((2 - μ) * (μ - 1)) * ‖TP v‖ =
        Real.cos (φ / 2) * Real.sin (φ / 2) := by
      have hm2 : Real.sqrt (μ / 2) / Real.sqrt ((2 - μ) / 2) =
          Real.sqrt (μ * (2 - μ)) / (2 - μ) := by
        rw [← Real.sqrt_div (div_nonneg hμ_gt0.le zero_le_two),
          show (μ / 2) / ((2 - μ) / 2) = (μ * (2 - μ)) / (2 - μ) ^ 2 by field_simp [h2m_pos.ne'],
          Real.sqrt_div hprod_nn, Real.sqrt_sq h2m_pos.le]
      calc (s * ‖w‖⁻¹) * ((2 - μ) * (μ - 1)) * ‖TP v‖
          = (s * (μ - 1)) * (2 - μ) * (Real.sqrt (μ / 2) / Real.sqrt ((2 - μ) / 2)) := by
            rw [hTPnorm, hwnorm]; ring
        _ = c * (2 - μ) * (Real.sqrt (μ * (2 - μ)) / (2 - μ)) := by rw [hs_mul, hm2]
        _ = Real.cos (φ / 2) * Real.sin (φ / 2) := by
            rw [hcos, hsin, mul_assoc, mul_div_cancel₀ _ h2m_pos.ne']
    right; refine ⟨e0, e1, φ, W.smul_mem _ (hP v hvW), W.smul_mem _ (W.sub_mem hvW (hP v hvW)),
      he0_norm, he1_norm, he01_orth, hφ_mem, hTPe0, hTPe1, ?_, ?_⟩
    · have hTQ_u0' : TQ (TP v) = (((μ - 1) ^ 2 * ‖TP v‖ : ℝ) : 𝕜) • e0 +
          (((μ - 1) * μ * (s * ‖w‖) : ℝ) : 𝕜) • e1 := by
        conv_lhs => rw [hTQ_u0, hu_rec, hw_rec]
        simp only [smul_smul, ← RCLike.ofReal_mul]
      have hmap : TQ e0 = ((‖TP v‖⁻¹ : ℝ) : 𝕜) • TQ (TP v) := map_smul TQ _ _
      simp only [hmap, hTQ_u0', smul_add, smul_smul]
      refine congrArg₂ (· + ·) (congrArg (· • e0) ?_) (congrArg (· • e1) ?_)
      · exact_mod_cast (by rw [hc_sq]; field_simp [hTPnorm_pos.ne'])
      · exact_mod_cast (by rw [← hcs_e0]; ring)
    · have hTQ_w' : TQ w = (((2 - μ) * (μ - 1) * ‖TP v‖ : ℝ) : 𝕜) • e0 +
          (((2 - μ) * μ * (s * ‖w‖) : ℝ) : 𝕜) • e1 := by
        conv_lhs => rw [hTQ_w, hu_rec, hw_rec]
        simp only [smul_smul, ← RCLike.ofReal_mul]
      have hmap : TQ e1 = ((s * ‖w‖⁻¹ : ℝ) : 𝕜) • TQ w := map_smul TQ _ _
      simp only [hmap, hTQ_w', smul_add, smul_smul]
      refine congrArg₂ (· + ·) (congrArg (· • e0) ?_) (congrArg (· • e1) ?_)
      · exact_mod_cast (by rw [← hcs_e1]; ring)
      · exact_mod_cast (by
          rw [hs_sq']
          calc (s * ‖w‖⁻¹) * ((2 - μ) * μ * (s * ‖w‖))
              = s ^ 2 * (‖w‖⁻¹ * ‖w‖) * (μ * (2 - μ)) := by ring
            _ = μ * (2 - μ) := by rw [hs_sq, inv_mul_cancel₀ hwnorm_pos.ne', mul_one, one_mul])

private lemma jordan_subspace_decomp_aux {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (TP TQ : E →ₗ[𝕜] E) (hTPs : TP.IsSymmetric) (hTQs : TQ.IsSymmetric)
    (hTP2 : ∀ x, TP (TP x) = TP x) (hTQ2 : ∀ x, TQ (TQ x) = TQ x) :
    ∀ n : ℕ, ∀ W : Submodule 𝕜 E, Module.finrank 𝕜 W = n →
      (∀ x ∈ W, TP x ∈ W) → (∀ x ∈ W, TQ x ∈ W) →
      ∃ (k₁ k₂ : ℕ) (p₁ q₁ : Fin k₁ → Bool) (φ : Fin k₂ → ℝ)
        (v₁ : Fin k₁ → E) (v₂ : Fin k₂ → Fin 2 → E),
        k₁ + 2 * k₂ = n ∧ (∀ i, φ i ∈ Set.Ioo 0 Real.pi) ∧
        (∀ i, v₁ i ∈ W) ∧ (∀ i j, v₂ i j ∈ W) ∧
        Orthonormal 𝕜 (Sum.elim v₁ (fun p : Fin k₂ × Fin 2 ↦ v₂ p.1 p.2)) ∧
        (∀ i, TP (v₁ i) = (if p₁ i then (1 : 𝕜) else 0) • v₁ i ∧
          TQ (v₁ i) = (if q₁ i then (1 : 𝕜) else 0) • v₁ i) ∧
        (∀ i, TP (v₂ i 0) = v₂ i 0 ∧ TP (v₂ i 1) = 0 ∧
          TQ (v₂ i 0) = ((Real.cos (φ i / 2) ^ 2 : ℝ) : 𝕜) • v₂ i 0 +
            ((Real.cos (φ i / 2) * Real.sin (φ i / 2) : ℝ) : 𝕜) • v₂ i 1 ∧
          TQ (v₂ i 1) = ((Real.cos (φ i / 2) * Real.sin (φ i / 2) : ℝ) : 𝕜) • v₂ i 0 +
            ((Real.sin (φ i / 2) ^ 2 : ℝ) : 𝕜) • v₂ i 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W hdim hP hQ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, rfl,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      refine ⟨?_, ?_⟩
      · rintro (_ | ⟨i, _⟩) <;> exact Fin.elim0 ‹_›
      · rintro (_ | ⟨i, _⟩) <;> exact Fin.elim0 ‹_›
    · have hpos : 0 < Module.finrank 𝕜 W := hdim.symm ▸ hn
      rcases jordan_block_step TP TQ hTPs hTQs hTP2 hTQ2 W hP hQ hpos with
        ⟨u, p, q, huW, hu_norm, hTPu, hTQu⟩ |
        ⟨e0, e1, φ₀, he0W, he1W, he0_norm, he1_norm, he01_orth, hφ₀, hTPe0, hTPe1, hTQe0, hTQe1⟩
      · let K : Submodule 𝕜 E := 𝕜 ∙ u
        let W' : Submodule 𝕜 E := Kᗮ ⊓ W
        have hKW : K ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)
        have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
        have hKdim : Module.finrank 𝕜 K = 1 := finrank_span_singleton hu_ne
        have hW'dim : Module.finrank 𝕜 W' = n - 1 := by
          have hsum_dim : Module.finrank 𝕜 K + Module.finrank 𝕜 W' = Module.finrank 𝕜 W :=
            Submodule.finrank_add_inf_finrank_orthogonal hKW
          omega
        have hW'P : ∀ x ∈ W', TP x ∈ W' := by
          rintro x ⟨hxK, hxW⟩
          refine ⟨fun y hy ↦ ?_, hP x hxW⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          rw [inner_smul_left, ← hTPs u x, hTPu, inner_smul_left]
          have hux : ⟪u, x⟫_𝕜 = 0 := hxK u (Submodule.mem_span_singleton_self u)
          simp [hux]
        have hW'Q : ∀ x ∈ W', TQ x ∈ W' := by
          rintro x ⟨hxK, hxW⟩
          refine ⟨fun y hy ↦ ?_, hQ x hxW⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          rw [inner_smul_left, ← hTQs u x, hTQu, inner_smul_left]
          have hux : ⟪u, x⟫_𝕜 = 0 := hxK u (Submodule.mem_span_singleton_self u)
          simp [hux]
        obtain ⟨k₁, k₂, p₁, q₁, φ, v₁, v₂, hcard, hφ, hv₁W', hv₂W', horth, hact1, hact2⟩ :=
          ih (n - 1) (Nat.sub_lt hn one_pos) W' hW'dim hW'P hW'Q
        refine ⟨k₁ + 1, k₂, Fin.cons p p₁, Fin.cons q q₁, φ, Fin.cons u v₁, v₂,
          by omega, hφ, ?_, fun i j ↦ (hv₂W' i j).2, ?_, ?_, hact2⟩
        · intro i; refine Fin.cases huW (fun j ↦ (hv₁W' j).2) i
        · refine ⟨?_, ?_⟩
          · rintro (i | ⟨i, j⟩)
            · refine Fin.cases hu_norm (fun k ↦ horth.1 (.inl k)) i
            · exact horth.1 (.inr (i, j))
          · rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) hne
            · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
                rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨k', rfl⟩
              · exact absurd rfl hne
              · simp only [Sum.elim_inl, Fin.cons_zero, Fin.cons_succ]
                exact (hv₁W' k').1 u (Submodule.mem_span_singleton_self u)
              · simp only [Sum.elim_inl, Fin.cons_zero, Fin.cons_succ]
                rw [← inner_conj_symm, (hv₁W' k).1 u (Submodule.mem_span_singleton_self u),
                  map_zero]
              · simp only [Sum.elim_inl, Fin.cons_succ]
                exact @horth.2 (.inl k) (.inl k') (by simpa [Fin.succ_inj] using hne)
            · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
                exact (hv₂W' i' j').1 u (Submodule.mem_span_singleton_self u)
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_succ]
                exact @horth.2 (.inl k) (.inr (i', j')) (by simp)
            · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨k', rfl⟩
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
                rw [← inner_conj_symm, (hv₂W' i j).1 u (Submodule.mem_span_singleton_self u),
                  map_zero]
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_succ]
                exact @horth.2 (.inr (i, j)) (.inl k') (by simp)
            · exact @horth.2 (.inr (i, j)) (.inr (i', j')) (by simpa using hne)
        · intro i; refine Fin.cases ⟨hTPu, hTQu⟩ hact1 i
      · let pair : Fin 2 → E := ![e0, e1]
        have hpair_orth : Orthonormal 𝕜 pair := by
          refine ⟨fun j ↦ ?_, fun j j' hj ↦ ?_⟩
          · fin_cases j <;> [exact he0_norm; exact he1_norm]
          · fin_cases j <;> fin_cases j'
            · exact absurd rfl hj
            · exact he01_orth
            · change ⟪e1, e0⟫_𝕜 = 0; rw [← inner_conj_symm, he01_orth, map_zero]
            · exact absurd rfl hj
        let K : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range pair)
        let W' : Submodule 𝕜 E := Kᗮ ⊓ W
        have hKW : K ≤ W := Submodule.span_le.mpr (by
          rintro x ⟨j, rfl⟩; fin_cases j <;> [exact he0W; exact he1W])
        have hKdim : Module.finrank 𝕜 K = 2 := by
          rw [finrank_span_eq_card hpair_orth.linearIndependent, Fintype.card_fin]
        have hsum_dim : Module.finrank 𝕜 K + Module.finrank 𝕜 W' = Module.finrank 𝕜 W :=
          Submodule.finrank_add_inf_finrank_orthogonal hKW
        have hW'dim : Module.finrank 𝕜 W' = n - 2 := by omega
        have hW'P : ∀ x ∈ W', TP x ∈ W' := by
          rintro x ⟨hxK, hxW⟩
          have h0 : ⟪e0, x⟫_𝕜 = 0 := hxK e0 (Submodule.subset_span ⟨0, rfl⟩)
          refine ⟨fun y hy ↦ Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy, hP x hxW⟩
          rintro _ ⟨j, rfl⟩; rw [← hTPs (pair j) x]
          fin_cases j <;> simp [pair, hTPe0, hTPe1, h0]
        have hW'Q : ∀ x ∈ W', TQ x ∈ W' := by
          rintro x ⟨hxK, hxW⟩
          have h0 : ⟪e0, x⟫_𝕜 = 0 := hxK e0 (Submodule.subset_span ⟨0, rfl⟩)
          have h1 : ⟪e1, x⟫_𝕜 = 0 := hxK e1 (Submodule.subset_span ⟨1, rfl⟩)
          refine ⟨fun y hy ↦ Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy, hQ x hxW⟩
          rintro _ ⟨j, rfl⟩; rw [← hTQs (pair j) x]
          fin_cases j <;> simp [pair, hTQe0, hTQe1, inner_add_left, inner_smul_left, h0, h1]
        obtain ⟨k₁, k₂, p₁, q₁, φ, v₁, v₂, hcard, hφ, hv₁W', hv₂W', horth, hact1, hact2⟩ :=
          ih (n - 2) (Nat.sub_lt hn (by norm_num)) W' hW'dim hW'P hW'Q
        refine ⟨k₁, k₂ + 1, p₁, q₁, Fin.cons φ₀ φ, v₁, Fin.cons pair v₂,
          by omega, Fin.cases hφ₀ hφ, fun i ↦ (hv₁W' i).2, ?_, ?_, hact1, ?_⟩
        · intro i j; refine Fin.cases (by fin_cases j <;> [exact he0W; exact he1W])
            (fun i' ↦ (hv₂W' i' j).2) i
        · refine ⟨?_, ?_⟩
          · rintro (i | ⟨i, j⟩)
            · exact horth.1 (.inl i)
            · refine Fin.cases (hpair_orth.1 j) (fun i' ↦ horth.1 (.inr (i', j))) i
          · rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) hne
            · exact @horth.2 (.inl i) (.inl i') (by simpa using hne)
            · rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨k', rfl⟩
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
                rw [← inner_conj_symm, (hv₁W' i).1 (pair j') (Submodule.subset_span ⟨j', rfl⟩),
                  map_zero]
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_succ]
                exact @horth.2 (.inl i) (.inr (k', j')) (by simp)
            · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
                exact (hv₁W' i').1 (pair j) (Submodule.subset_span ⟨j, rfl⟩)
              · simp only [Sum.elim_inl, Sum.elim_inr, Fin.cons_succ]
                exact @horth.2 (.inr (k, j)) (.inl i') (by simp)
            · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
                rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨k', rfl⟩
              · simp only [Sum.elim_inr, Fin.cons_zero]
                exact hpair_orth.2 (by simpa using hne)
              · simp only [Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]
                exact (hv₂W' k' j').1 (pair j) (Submodule.subset_span ⟨j, rfl⟩)
              · simp only [Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]
                rw [← inner_conj_symm, (hv₂W' k j).1 (pair j') (Submodule.subset_span ⟨j', rfl⟩),
                  map_zero]
              · simp only [Sum.elim_inr, Fin.cons_succ]
                exact @horth.2 (.inr (k, j)) (.inr (k', j')) (by simpa [Fin.succ_inj] using hne)
        · intro i; refine Fin.cases ⟨hTPe0, hTPe1, hTQe0, hTQe1⟩ hact2 i

private lemma forall_fin_inl {k₁ k₂ : ℕ} {k : Fin k₁}
    {P : Fin (if (@Sum.inl (Fin k₁) (Fin k₂) k).isLeft then 1 else 2) → Prop}
    (h0 : P 0) : ∀ j, P j
  | ⟨0, _⟩ => h0
  | ⟨n + 1, h⟩ => by have h' : n + 1 < 1 := h; omega

private lemma forall_fin_inr {k₁ k₂ : ℕ} {i : Fin k₂}
    {P : Fin (if (@Sum.inr (Fin k₁) (Fin k₂) i).isLeft then 1 else 2) → Prop}
    (h0 : P 0) (h1 : P 1) : ∀ j, P j
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, h⟩ => by have h' : n + 2 < 2 := h; omega

/-- **Jordan two-projector decomposition (`eqn45`)**: any two Hermitian projectors `P, Q` on a
finite-dimensional space `d` are simultaneously unitarily block-diagonalizable into `1 × 1`
commuting blocks and `2 × 2` angle-projector blocks `(Q(0), Q(φ_i))` with `φ_i ∈ (0, π)`. -/
theorem jordan_two_projector_decomp {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {P Q : Matrix d d 𝕜} (hPh : P.IsHermitian) (hP2 : P * P = P)
    (hQh : Q.IsHermitian) (hQ2 : Q * Q = Q) :
    ∃ (k₁ k₂ : ℕ) (p₁ q₁ : Fin k₁ → Bool) (φ : Fin k₂ → ℝ)
      (U : Matrix d (Σ b : Fin k₁ ⊕ Fin k₂, Fin (if b.isLeft then 1 else 2)) 𝕜),
      k₁ + 2 * k₂ = Fintype.card d ∧ (∀ i, φ i ∈ Set.Ioo 0 Real.pi) ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * P * U = Matrix.blockDiagonal' (jordanBlockMat0 𝕜 p₁) ∧
      Uᴴ * Q * U = Matrix.blockDiagonal' (jordanBlockMat1 𝕜 q₁ φ) := by
  let E := EuclideanSpace 𝕜 d
  let TP := P.toEuclideanLin; let TQ := Q.toEuclideanLin
  have hTPs : TP.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hPh
  have hTQs : TQ.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQh
  have hTP2 : ∀ x : E, TP (TP x) = TP x := fun x ↦ by
    simp [TP, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hP2]
  have hTQ2 : ∀ x : E, TQ (TQ x) = TQ x := fun x ↦ by
    simp [TQ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQ2]
  have hdimE : Module.finrank 𝕜 (⊤ : Submodule 𝕜 E) = Fintype.card d := by
    rw [finrank_top, finrank_euclideanSpace]
  obtain ⟨k₁, k₂, p₁, q₁, φ, v₁, v₂, hcard, hφ, _, _, horth, hact1, hact2⟩ :=
    jordan_subspace_decomp_aux TP TQ hTPs hTQs hTP2 hTQ2 (Fintype.card d) ⊤
      hdimE (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
  let ι := Σ b : Fin k₁ ⊕ Fin k₂, Fin (if b.isLeft then 1 else 2)
  let v : ι → E := fun idx ↦ match idx with | ⟨.inl k, _⟩ => v₁ k | ⟨.inr i, j⟩ => v₂ i j
  have hv_orth : Orthonormal 𝕜 v := by
    let e : ι ≃ Fin k₁ ⊕ (Fin k₂ × Fin 2) :=
      { toFun := fun ⟨b, j⟩ ↦ match b with | .inl k => .inl k | .inr i => .inr (i, j)
        invFun := fun s ↦ match s with | .inl k => ⟨.inl k, 0⟩ | .inr p => ⟨.inr p.1, p.2⟩
        left_inv := by rintro ⟨k | i, j⟩ <;> [fin_cases j; skip] <;> rfl
        right_inv := by rintro (k | ⟨i, j⟩) <;> rfl }
    have hv_eq : v = Sum.elim v₁ (fun p : Fin k₂ × Fin 2 ↦ v₂ p.1 p.2) ∘ e := by
      ext ⟨k | i, j⟩ <;> rfl
    rw [hv_eq]; exact horth.comp _ e.injective
  have hv_self (idx : ι) : ⟪v idx, v idx⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv_orth.1 idx]; simp
  have hv_ne (x y : ι) (hxy : x.1 ≠ y.1) : ⟪v x, v y⟫_𝕜 = 0 :=
    hv_orth.2 (fun h ↦ hxy (congrArg Sigma.fst h))
  have hv_inr01 (i : Fin k₂) : ⟪v ⟨.inr i, 0⟩, v ⟨.inr i, 1⟩⟫_𝕜 = 0 :=
    @hv_orth.2 ⟨.inr i, 0⟩ ⟨.inr i, 1⟩ fun h ↦
      Nat.zero_ne_one (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
  have hv_inr10 (i : Fin k₂) : ⟪v ⟨.inr i, 1⟩, v ⟨.inr i, 0⟩⟫_𝕜 = 0 :=
    @hv_orth.2 ⟨.inr i, 1⟩ ⟨.inr i, 0⟩ fun h ↦
      Nat.one_ne_zero (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
  let U : Matrix d ι 𝕜 := Matrix.of fun a idx ↦ v idx a
  have hU_mul : Uᴴ * U = 1 := by
    ext idx₁ idx₂
    have hinner : (Uᴴ * U) idx₁ idx₂ = ⟪v idx₁, v idx₂⟫_𝕜 := by
      change (Uᴴ * U) idx₁ idx₂ = (v idx₂).ofLp ⬝ᵥ star (v idx₁).ofLp
      simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct,
        Pi.star_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hinner, Matrix.one_apply]
    by_cases h : idx₁ = idx₂
    · subst h; simp only [↓reduceIte]; exact hv_self idx₁
    · simp only [h, ↓reduceIte]; exact @hv_orth.2 idx₁ idx₂ h
  have hcard_eq : Fintype.card d = Fintype.card ι := by
    rw [Fintype.card_sigma]; simp [← hcard, mul_comm]
  have hUU : U * Uᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard_eq).symm).mp hU_mul
  have hconj (M : Matrix d d 𝕜) (idx₁ idx₂ : ι) :
      (Uᴴ * M * U) idx₁ idx₂ = ⟪v idx₁, M.toEuclideanLin (v idx₂)⟫_𝕜 := by
    change (Uᴴ * M * U) idx₁ idx₂ = (M *ᵥ (v idx₂).ofLp) ⬝ᵥ star (v idx₁).ofLp
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.mulVec,
      dotProduct, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ by ring
  have hv_inl (k : Fin k₁) : v ⟨.inl k, 0⟩ = v₁ k := rfl
  have hv_inr0 (i : Fin k₂) : v ⟨.inr i, 0⟩ = v₂ i 0 := rfl
  have hv_inr1 (i : Fin k₂) : v ⟨.inr i, 1⟩ = v₂ i 1 := rfl
  have hv_orth_inr_ne (x : ι) (i : Fin k₂) (hx : x.1 ≠ .inr i) {a b : 𝕜} :
      ⟪v x, a • v₂ i 0 + b • v₂ i 1⟫_𝕜 = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, ← hv_inr0 i, ← hv_inr1 i,
      hv_ne x ⟨.inr i, 0⟩ hx, hv_ne x ⟨.inr i, 1⟩ hx, mul_zero, mul_zero, add_zero]
  refine ⟨k₁, k₂, p₁, q₁, φ, U, hcard, hφ, hU_mul, hUU, ?_, ?_⟩
  · ext ⟨b₁, j₁⟩ ⟨b₂, j₂⟩; rw [hconj P]; change ⟪v ⟨b₁, j₁⟩, TP (v ⟨b₂, j₂⟩)⟫_𝕜 = _
    rcases b₁ with k₁' | i₁' <;> rcases b₂ with k₂' | i₂'
    · revert j₁ j₂; refine forall_fin_inl (forall_fin_inl ?_); by_cases h : k₁' = k₂'
      · subst h; rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat0_inl, hv_inl, (hact1 k₁').1,
          inner_smul_right, ← hv_inl, hv_self ⟨.inl k₁', 0⟩]; split_ifs <;> simp
      · have hne : (@Sum.inl (Fin k₁) (Fin k₂) k₁') ≠ .inl k₂' := fun heq ↦ h (Sum.inl.inj heq)
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inl k₂', (hact1 k₂').1, inner_smul_right,
          ← hv_inl k₂', hv_ne ⟨.inl k₁', 0⟩ ⟨.inl k₂', 0⟩ hne, mul_zero]
    · revert j₁ j₂; refine forall_fin_inl (forall_fin_inr ?_ ?_)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inr0, (hact2 i₂').1, ← hv_inr0]
        exact hv_ne ⟨.inl k₁', 0⟩ ⟨.inr i₂', 0⟩ (by simp)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inr1, (hact2 i₂').2.1,
          inner_zero_right]
    · revert j₁ j₂; refine forall_fin_inr (forall_fin_inl ?_) (forall_fin_inl ?_)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inl, (hact1 k₂').1,
          inner_smul_right, ← hv_inl, hv_ne ⟨.inr i₁', 0⟩ ⟨.inl k₂', 0⟩ (by simp), mul_zero]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inl, (hact1 k₂').1,
          inner_smul_right, ← hv_inl, hv_ne ⟨.inr i₁', 1⟩ ⟨.inl k₂', 0⟩ (by simp), mul_zero]
    · revert j₁ j₂; by_cases h : i₁' = i₂'
      · subst h; refine forall_fin_inr (forall_fin_inr ?_ ?_) (forall_fin_inr ?_ ?_)
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat0_inr, hv_inr0, (hact2 i₁').1,
            ← hv_inr0, hv_self ⟨.inr i₁', 0⟩]
          change (1 : 𝕜) = angleProj 𝕜 0 0 0; simp [angleProj_apply_00]
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat0_inr, hv_inr1, (hact2 i₁').2.1,
            inner_zero_right]; change (0 : 𝕜) = angleProj 𝕜 0 0 1; simp [angleProj_apply_01]
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat0_inr, hv_inr0, (hact2 i₁').1,
            ← hv_inr0, hv_inr10]; change (0 : 𝕜) = angleProj 𝕜 0 1 0; simp [angleProj_apply_10]
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat0_inr, hv_inr1, (hact2 i₁').2.1,
            inner_zero_right]; change (0 : 𝕜) = angleProj 𝕜 0 1 1; simp [angleProj_apply_11]
      · have hne : (@Sum.inr (Fin k₁) (Fin k₂) i₁') ≠ .inr i₂' := fun heq ↦ h (Sum.inr.inj heq)
        refine forall_fin_inr (forall_fin_inr ?_ ?_) (forall_fin_inr ?_ ?_)
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr0 i₂', (hact2 i₂').1, ← hv_inr0 i₂']
          exact hv_ne ⟨.inr i₁', 0⟩ ⟨.inr i₂', 0⟩ hne
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr1 i₂', (hact2 i₂').2.1,
            inner_zero_right]
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr0 i₂', (hact2 i₂').1, ← hv_inr0 i₂']
          exact hv_ne ⟨.inr i₁', 1⟩ ⟨.inr i₂', 0⟩ hne
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr1 i₂', (hact2 i₂').2.1,
            inner_zero_right]
  · ext ⟨b₁, j₁⟩ ⟨b₂, j₂⟩; rw [hconj Q]; change ⟪v ⟨b₁, j₁⟩, TQ (v ⟨b₂, j₂⟩)⟫_𝕜 = _
    rcases b₁ with k₁' | i₁' <;> rcases b₂ with k₂' | i₂'
    · revert j₁ j₂; refine forall_fin_inl (forall_fin_inl ?_); by_cases h : k₁' = k₂'
      · subst h; rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat1_inl, hv_inl, (hact1 k₁').2,
          inner_smul_right, ← hv_inl, hv_self ⟨.inl k₁', 0⟩]; split_ifs <;> simp
      · have hne : (@Sum.inl (Fin k₁) (Fin k₂) k₁') ≠ .inl k₂' := fun heq ↦ h (Sum.inl.inj heq)
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inl k₂', (hact1 k₂').2, inner_smul_right,
          ← hv_inl k₂', hv_ne ⟨.inl k₁', 0⟩ ⟨.inl k₂', 0⟩ hne, mul_zero]
    · revert j₁ j₂; refine forall_fin_inl (forall_fin_inr ?_ ?_)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inr0, (hact2 i₂').2.2.1]
        exact hv_orth_inr_ne ⟨.inl k₁', 0⟩ i₂' (by simp)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inr1, (hact2 i₂').2.2.2]
        exact hv_orth_inr_ne ⟨.inl k₁', 0⟩ i₂' (by simp)
    · revert j₁ j₂; refine forall_fin_inr (forall_fin_inl ?_) (forall_fin_inl ?_)
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inl, (hact1 k₂').2,
          inner_smul_right, ← hv_inl, hv_ne ⟨.inr i₁', 0⟩ ⟨.inl k₂', 0⟩ (by simp), mul_zero]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (by simp), hv_inl, (hact1 k₂').2,
          inner_smul_right, ← hv_inl, hv_ne ⟨.inr i₁', 1⟩ ⟨.inl k₂', 0⟩ (by simp), mul_zero]
    · revert j₁ j₂; by_cases h : i₁' = i₂'
      · subst h; refine forall_fin_inr (forall_fin_inr ?_ ?_) (forall_fin_inr ?_ ?_)
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat1_inr, hv_inr0, (hact2 i₁').2.2.1,
            inner_add_right, inner_smul_right, inner_smul_right, ← hv_inr0, ← hv_inr1,
            hv_self ⟨.inr i₁', 0⟩, hv_inr01, mul_one, mul_zero, add_zero]
          change _ = angleProj 𝕜 (φ i₁') 0 0; exact (angleProj_apply_00 (φ i₁')).symm
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat1_inr, hv_inr1, (hact2 i₁').2.2.2,
            inner_add_right, inner_smul_right, inner_smul_right, ← hv_inr0, ← hv_inr1,
            hv_self ⟨.inr i₁', 0⟩, hv_inr01, mul_one, mul_zero, add_zero]
          change _ = angleProj 𝕜 (φ i₁') 0 1; exact (angleProj_apply_01 (φ i₁')).symm
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat1_inr, hv_inr0, (hact2 i₁').2.2.1,
            inner_add_right, inner_smul_right, inner_smul_right, ← hv_inr0, ← hv_inr1,
            hv_inr10, hv_self ⟨.inr i₁', 1⟩, mul_zero, mul_one, zero_add]
          change _ = angleProj 𝕜 (φ i₁') 1 0; exact (angleProj_apply_10 (φ i₁')).symm
        · rw [Matrix.blockDiagonal'_apply_eq, jordanBlockMat1_inr, hv_inr1, (hact2 i₁').2.2.2,
            inner_add_right, inner_smul_right, inner_smul_right, ← hv_inr0, ← hv_inr1,
            hv_inr10, hv_self ⟨.inr i₁', 1⟩, mul_zero, mul_one, zero_add]
          change _ = angleProj 𝕜 (φ i₁') 1 1; exact (angleProj_apply_11 (φ i₁')).symm
      · have hne : (@Sum.inr (Fin k₁) (Fin k₂) i₁') ≠ .inr i₂' := fun heq ↦ h (Sum.inr.inj heq)
        refine forall_fin_inr (forall_fin_inr ?_ ?_) (forall_fin_inr ?_ ?_)
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr0 i₂', (hact2 i₂').2.2.1]
          exact hv_orth_inr_ne ⟨.inr i₁', 0⟩ i₂' hne
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr1 i₂', (hact2 i₂').2.2.2]
          exact hv_orth_inr_ne ⟨.inr i₁', 0⟩ i₂' hne
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr0 i₂', (hact2 i₂').2.2.1]
          exact hv_orth_inr_ne ⟨.inr i₁', 1⟩ i₂' hne
        · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, hv_inr1 i₂', (hact2 i₂').2.2.2]
          exact hv_orth_inr_ne ⟨.inr i₁', 1⟩ i₂' hne

end JordanDecomposition

end Papers.arxiv_2508_12938

end
