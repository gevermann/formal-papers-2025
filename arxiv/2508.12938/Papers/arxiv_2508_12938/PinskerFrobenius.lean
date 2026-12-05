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

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2508_12938.TwoQubitSymmetry

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Modified Pinsker Inequality, Frobenius Bridge, Schur-Complement SDPs, and Self-Duality

Appendix Sections 4–5 and Frobenius/dual-norm results of Appendix Section 6 of `arXiv:2508.12938v1`:
Theorem 1 (`eqn1069`), Jensen bound (`eqnD.6`), Frobenius Pinsker bridge, Schur-complement SDPs
(`eqn4.3`–`eqn4.6`, `eqn5.26`–`eqn5.30`), Theorem 4 (`eqn5.74n`), and Lemma 10 (`eqn1935`).
-/

public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Kronecker Matrix
namespace Papers.arxiv_2508_12938
section ModifiedPinsker
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
/-- Any Hermitian idempotent `Q` defines a binary projective measurement `![Q, 1 - Q]`. -/
theorem isBinaryProjMeas_pair {Q : Matrix d d 𝕜} (hQh : Q.IsHermitian) (hQ2 : Q * Q = Q) :
    IsBinaryProjMeas ![Q, 1 - Q] := (isBinaryProjMeas_iff _).mpr ⟨fun i ↦ by
  fin_cases i <;> [exact hQh; exact Matrix.isHermitian_one.sub hQh], fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hQ2, Matrix.mul_sub, Matrix.sub_mul],
  by simp [Fin.sum_univ_two]⟩
private lemma binary_pinching_add_sub_unitary {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P)
    (ρ : Matrix d d 𝕜) : let U := dichotomicObs (P 0) (P 1)
    pinchingChannel P ρ = (2⁻¹ : ℝ) • (ρ + U * ρ * U) ∧
      ρ - pinchingChannel P ρ = (2⁻¹ : ℝ) • (ρ - U * ρ * U) := by
  intro U; have hsum : P 0 + P 1 = 1 := by simpa [Fin.sum_univ_two] using hP.sum_eq_one
  have hρ_exp : ρ = P 0 * ρ * P 0 + P 0 * ρ * P 1 + P 1 * ρ * P 0 + P 1 * ρ * P 1 := by
    conv_lhs => rw [← Matrix.one_mul ρ, ← Matrix.mul_one (1 * ρ), ← hsum]
    simp only [Matrix.add_mul, Matrix.mul_add]; abel
  have hU_exp : U * ρ * U = P 0 * ρ * P 0 - P 0 * ρ * P 1 - P 1 * ρ * P 0 + P 1 * ρ * P 1 := by
    dsimp [U]; simp only [dichotomicObs_def, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hΛ : pinchingChannel P ρ = P 0 * ρ * P 0 + P 1 * ρ * P 1 := by
    rw [pinchingChannel_def, Fin.sum_univ_two]
  exact ⟨by rw [show ρ + U * ρ * U = (2 : ℝ) • pinchingChannel P ρ by
      rw [congrArg₂ (· + ·) hρ_exp hU_exp, hΛ, two_smul]; abel, smul_smul]; norm_num,
    by rw [show ρ - U * ρ * U = (2 : ℝ) • (ρ - pinchingChannel P ρ) by
      rw [congrArg₂ (· - ·) hρ_exp hU_exp, congrArg₂ (· - ·) hρ_exp hΛ, two_smul]
      abel, smul_smul]; norm_num⟩
/-- For binary projective `P` and density matrix `ρ`, `‖ρ - Λ[ρ]‖₁ ≤ 1` (`eqn3.4`). -/
theorem traceNorm_sub_pinchingChannel_le_one {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) : (ρ - pinchingChannel P ρ).traceNorm ≤ 1 := by
  let U := dichotomicObs (P 0) (P 1)
  have hUh : U.IsHermitian := isHermitian_dichotomicObs (hP.isHermitian 0) (hP.isHermitian 1)
  let Uu : Matrix.unitaryGroup d 𝕜 := ⟨U, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hUh.eq]
    exact dichotomicObs_sq_eq_one (by simpa using hP.orth 0 0)
      (by simpa [Fin.sum_univ_two] using hP.sum_eq_one)⟩
  have hρ_tr : ρ.traceNorm = 1 := by rw [hρ.posSemidef.traceNorm_eq_re_trace, hρ.re_trace]
  have hUρU_tr : (U * ρ * U).traceNorm = 1 := by
    simpa [Uu, hρ_tr] using Eq.trans (Matrix.traceNorm_mul_unitary ((Uu : Matrix d d 𝕜) * ρ) Uu)
      (Matrix.traceNorm_unitary_mul Uu ρ)
  rw [(binary_pinching_add_sub_unitary hP ρ).2, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    Matrix.traceNorm_smul, show ‖((2⁻¹ : ℝ) : 𝕜)‖ = (2⁻¹ : ℝ) by simp, sub_eq_add_neg]
  have htri := Matrix.traceNorm_add_le ρ (-(U * ρ * U))
  rw [Matrix.traceNorm_neg, hρ_tr, hUρU_tr] at htri; linarith
/-- **Theorem 1 (Modified Pinsker inequality, `eqn1069`)**: `1 - h((1 - ‖ρ - Λ[ρ]‖₁)/2) ≤ D`. -/
theorem theorem1_modified_pinsker {P : Fin 2 → Matrix d d 𝕜} (hP : IsBinaryProjMeas P)
    {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    1 - binEntropyBits ((1 - (ρ - pinchingChannel P ρ).traceNorm) / 2) ≤
      relativeEntropyBits ρ (pinchingChannel P ρ) := by
  let σ := pinchingChannel P ρ; let Δ := ρ - σ; let δ := Δ.traceNorm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hσ_psd := posSemidef_pinchingChannel hP.isHermitian hρ.posSemidef
  have hker := ker_pinchingChannel_le hP.isHermitian hP.sum_eq_one hρ.posSemidef
  have hΔh := hρ.isHermitian.sub (isHermitian_pinchingChannel hP.isHermitian hρ.isHermitian)
  have hcΔ (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ Δ) := Δ.finite_real_spectrum.continuousOn g
  let f3 : Fin 3 → ℝ → ℝ := ![fun x ↦ if 0 < x then 1 else 0, fun x ↦ if x < 0 then 1 else 0,
    fun x ↦ if x = 0 then 1 else 0]; let Q3 : Fin 3 → Matrix d d 𝕜 := fun i ↦ cfc (f3 i) Δ
  have hQh (i : Fin 3) : (Q3 i).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr .cfc
  have hQorth (i j : Fin 3) : Q3 i * Q3 j = if i = j then Q3 i else 0 := by
    dsimp [Q3]; rw [← cfc_mul (f3 i) (f3 j) Δ (hcΔ _) (hcΔ _)]; split_ifs with hij
    · subst hij; congr 1; ext x; fin_cases i <;> dsimp [f3] <;> split_ifs <;> ring
    · rw [show (fun x ↦ f3 i x * f3 j x) = (0 : ℝ → ℝ) by ext x; change f3 i x * f3 j x = 0; (
        fin_cases i <;> fin_cases j <;> simp at hij <;> dsimp [f3] <;> split_ifs <;>
          linarith), cfc_zero]
  have hQsum : ∑ i : Fin 3, Q3 i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [Q3]; rw [← cfc_add Δ (f3 0) (f3 1) (hcΔ _) (hcΔ _),
      ← cfc_add Δ (fun x ↦ f3 0 x + f3 1 x) (f3 2) (hcΔ _) (hcΔ _),
      show (fun x : ℝ ↦ (f3 0 x + f3 1 x) + f3 2 x) = fun _ ↦ 1 by ext x; dsimp [f3]; (
        rcases lt_trichotomy 0 x with h | h | h <;>
          [simp [h, not_lt.mpr h.le, h.ne']; simp [← h]; simp [h, not_lt.mpr h.le, h.ne]]),
      cfc_const_one ℝ Δ hΔh.isSelfAdjoint]
  let U := dichotomicObs (P 0) (P 1); have hUσΔ := binary_pinching_add_sub_unitary hP ρ
  have hUh : U.IsHermitian := isHermitian_dichotomicObs (hP.isHermitian 0) (hP.isHermitian 1)
  have hUsq : U * U = 1 := dichotomicObs_sq_eq_one (by simpa using hP.orth 0 0)
    (by simpa [Fin.sum_univ_two] using hP.sum_eq_one)
  have hUinv (X : Matrix d d 𝕜) : U * (U * X * U) * U = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUsq, Matrix.one_mul, Matrix.mul_assoc, hUsq,
      Matrix.mul_one]
  have hUΔU : U * Δ * U = -Δ := by
    change U * (ρ - pinchingChannel P ρ) * U = -(ρ - pinchingChannel P ρ); dsimp only [U] at hUinv ⊢
    rw [hUσΔ.2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hUinv ρ,
      ← smul_neg, neg_sub]
  have hUP0 : U * Q3 0 * U = Q3 1 := by
    dsimp [Q3]; have hconj := Matrix.cfc_conj_of_conjTranspose_mul_self
      (by rwa [hUh.eq] : Uᴴ * U = 1) (f := f3 0) (by simp [f3]) Δ
    rw [hUh.eq, hUΔU, show -Δ = cfc (fun x : ℝ ↦ -x) Δ by simpa [cfc_id' ℝ Δ hΔh.isSelfAdjoint]
      using (cfc_smul (-1 : ℝ) (fun x : ℝ ↦ x) Δ (hcΔ _)).symm] at hconj
    rw [← hconj, ← cfc_comp' (f3 0) (fun x : ℝ ↦ -x) Δ ((Δ.finite_real_spectrum.image _
      ).continuousOn _) (hcΔ _) hΔh.isSelfAdjoint]; congr 1; ext x; simp [f3]
  have hUP1 : U * Q3 1 * U = Q3 0 := by rw [← hUP0, hUinv]
  let p := fun i ↦ RCLike.re (Q3 i * ρ).trace; let q := fun i ↦ RCLike.re (Q3 i * σ).trace
  have hp_nn (i : Fin 3) : 0 ≤ p i := by
    have hpsd := hρ.posSemidef.mul_mul_conjTranspose_same (Q3 i); dsimp [p]
    rw [show (Q3 i * ρ).trace = (Q3 i * ρ * (Q3 i)ᴴ).trace by rw [(hQh i).eq,
      Matrix.trace_mul_comm (Q3 i * ρ) (Q3 i), ← Matrix.mul_assoc,
      show Q3 i * Q3 i = Q3 i by simpa using hQorth i i], ← hpsd.traceNorm_eq_re_trace]
    exact Matrix.traceNorm_nonneg _
  have hsum3 (X : Matrix d d 𝕜) : ∑ i : Fin 3, RCLike.re (Q3 i * X).trace = RCLike.re X.trace := by
    rw [← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hQsum, Matrix.one_mul]
  have hp_sum : p 0 + p 1 + p 2 = 1 := by simpa [p, Fin.sum_univ_three, hρ.re_trace] using hsum3 ρ
  have hq_sum : q 0 + q 1 + q 2 = 1 := by
    simpa [q, σ, Fin.sum_univ_three, trace_pinchingChannel hP.orth hP.sum_eq_one ρ, hρ.re_trace]
      using hsum3 σ
  have hqi (i : Fin 3) : q i = (p i + RCLike.re ((U * Q3 i * U) * ρ).trace) / 2 := by
    dsimp [q, p, σ]; have htr : (Q3 i * (U * ρ * U)).trace = ((U * Q3 i * U) * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [← Matrix.mul_assoc]
    dsimp only [U] at htr ⊢; rw [hUσΔ.1, Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re,
      Matrix.mul_add, Matrix.trace_add, map_add, htr]; ring
  have hq0 : q 0 = (p 0 + p 1) / 2 := by rw [hqi 0, hUP0]
  have hq1 : q 1 = (p 0 + p 1) / 2 := by rw [hqi 1, hUP1]; ring
  have hq2 : q 2 = p 2 := by linarith
  have hp_diff : p 0 - p 1 = δ := by
    rw [show p 0 - p 1 = RCLike.re ((Q3 0 - Q3 1) * Δ).trace by
      calc p 0 - p 1 = (p 0 - p 1) - (q 0 - q 1) := by rw [hq0, hq1, sub_self, sub_zero]
        _ = RCLike.re ((Q3 0 - Q3 1) * Δ).trace := by
          dsimp [p, q, Δ]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
            Matrix.trace_sub, Matrix.trace_sub, map_sub, map_sub, map_sub]; ring,
      show (Q3 0 - Q3 1) * Δ = cfc (abs : ℝ → ℝ) Δ by
        dsimp [Q3]; rw [← cfc_sub (f3 0) (f3 1) Δ (hcΔ _) (hcΔ _), hΔh.cfc_mul]; congr 1
        ext x; dsimp [f3]; rcases lt_trichotomy 0 x with h | h | h <;>
          [simp [h, not_lt.mpr h.le, abs_of_pos h]; simp [← h];
            simp [h, not_lt.mpr h.le, abs_of_neg h]], hΔh.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]; exact hΔh.traceNorm_eq_sum_abs_eigenvalues.symm
  let s := p 0 + p 1; have hδs : δ ≤ s := by linarith [hp_nn 1, hp_diff]
  have hs1 : s ≤ 1 := by linarith [hp_nn 2, hp_sum]
  have hp0_eq : p 0 = (s + δ) / 2 := by dsimp [s]; linarith [hp_diff]
  have hp1_eq : p 1 = (s - δ) / 2 := by dsimp [s]; linarith [hp_diff]
  have h3 (c0 c1 : ℝ) (hc0 : 0 < c0) (hc1 : 0 < c1) : (p 0 * Real.log c0 + p 0 - c0 * q 0) +
      (p 1 * Real.log c1 + p 1 - c1 * q 1) ≤
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    let c : Fin 3 → ℝ := ![c0, c1, 1]
    have hc (i : Fin 3) : 0 < c i := by fin_cases i <;> [exact hc0; exact hc1; norm_num [c]]
    let A := pinchingChannel Q3 ρ; let B := pinchingChannel Q3 σ
    have hB := posSemidef_pinchingChannel hQh hσ_psd
    have hkerAB := ker_pinchingChannel_le_ker_pinchingChannel hQh hσ_psd hker
    let C : Matrix d d 𝕜 := ∑ i, c i • Q3 i; let Cinv : Matrix d d 𝕜 := ∑ i, (c i)⁻¹ • Q3 i
    let S : Matrix d d 𝕜 := ∑ i, Real.log (c i) • Q3 i; let M := ∑ i, c i • (Q3 i * σ * Q3 i)
    have hsmul_P (w : Fin 3 → ℝ) (i : Fin 3) : (∑ j, w j • Q3 j) * Q3 i = w i • Q3 i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hQorth j i, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.smul_mul,
        show Q3 i * Q3 i = Q3 i by simpa using hQorth i i]
    have hPiB (i : Fin 3) : Q3 i * B = Q3 i * σ * Q3 i := by
      conv_lhs => rw [← show Q3 i * Q3 i = Q3 i by simpa using hQorth i i]
      rw [Matrix.mul_assoc, mul_pinchingChannel_comm hQorth i σ, ← Matrix.mul_assoc,
        mul_pinchingChannel_mul hQorth i σ]
    have hM_eq : M = C * B := by simp only [M, C, Finset.sum_mul, Matrix.smul_mul, hPiB]
    have hM : M.PosSemidef := Matrix.posSemidef_sum _ fun i _ ↦ by
      rw [show Q3 i * σ * Q3 i = Q3 i * σ * (Q3 i)ᴴ by rw [(hQh i).eq]]
      exact (hσ_psd.mul_mul_conjTranspose_same (Q3 i)).smul (hc i).le
    have hCinvC : Cinv * C = 1 := by
      dsimp [C, Cinv]; rw [Finset.mul_sum]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hQsum
      rw [Matrix.mul_smul, hsmul_P _ i, smul_smul, mul_inv_cancel₀ (hc i).ne', one_smul]
    have hkerMA : LinearMap.ker M.mulVecLin ≤ LinearMap.ker A.mulVecLin := fun v hv ↦ hkerAB (by
      change B *ᵥ v = 0; rw [← show Cinv * M = B by rw [hM_eq, ← Matrix.mul_assoc, hCinvC,
        Matrix.one_mul], ← Matrix.mulVec_mulVec, show M *ᵥ v = 0 from hv, Matrix.mulVec_zero])
    let E := Matrix.toEuclideanLin (𝕜 := 𝕜) (n := d) (m := d)
    have hEl (X Y : Matrix d d 𝕜) (v : EuclideanSpace 𝕜 d) : E (X * Y) v = E X (E Y v) := by
      ext r; simp [E, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hAS : A * (cfc Real.log M - cfc Real.log B) = A * S := by
      refine sub_eq_zero.mp (Matrix.toEuclideanLin.injective ?_); rw [map_zero]
      let b := hB.isHermitian.eigenvectorBasis; refine b.toBasis.ext fun k ↦ ?_
      change E (A * (cfc Real.log M - cfc Real.log B) - A * S) (b k) = 0
      simp only [Matrix.mul_sub, map_sub, LinearMap.sub_apply, hEl]
      let lam := hB.isHermitian.eigenvalues k; let y := fun i ↦ E (Q3 i) (b k)
      have hid : ∑ i, E (Q3 i) = .id := by dsimp [E]; rw [← map_sum, hQsum]; ext; simp
      have hy_sum : ∑ i, y i = b k := by simpa [y, LinearMap.sum_apply] using congrArg (· (b k)) hid
      have hBy (i : Fin 3) : E B (y i) = (lam : 𝕜) • y i := by
        rw [← hEl, (mul_pinchingChannel_comm hQorth i σ).symm, hEl,
          hB.isHermitian.toEuclideanLin_eigenvectorBasis k, map_smul]
      have hMy (i : Fin 3) : E M (y i) = ((c i * lam : ℝ) : 𝕜) • y i := by
        rw [hM_eq, hEl, hBy i, map_smul, ← hEl, hsmul_P c i, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          map_smul, LinearMap.smul_apply, smul_smul, RCLike.ofReal_mul, mul_comm]
      have hSy (i : Fin 3) : E S (y i) = ((Real.log (c i) : ℝ) : 𝕜) • y i := by
        rw [← hEl, show S = ∑ j, Real.log (c j) • Q3 j from rfl, hsmul_P _ i,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, LinearMap.smul_apply]
      simp only [← hy_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hM.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (hMy i),
        hB.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (hBy i), hSy i,
        map_smul, map_smul, map_smul, ← sub_smul, ← sub_smul]
      obtain hlam0 | hlam_pos := (hB.eigenvalues_nonneg k).eq_or_lt
      · have hy_ker : (y i).ofLp ∈ LinearMap.ker B.mulVecLin := by
          simpa [E, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.toLpLin_apply, lam, ← hlam0]
            using congrArg WithLp.ofLp (hBy i)
        rw [show E A (y i) = 0 by ext r; simpa [E, LinearMap.mem_ker, Matrix.mulVecLin_apply,
          Matrix.toLpLin_apply] using congrFun (hkerAB hy_ker) r, smul_zero]
      · rw [Real.log_mul (hc i).ne' hlam_pos.ne', RCLike.ofReal_add, add_sub_cancel_right, sub_self,
          zero_smul]
    have hklein :=
      (posSemidef_pinchingChannel hQh hρ.posSemidef).re_trace_sub_trace_le_relativeEntropy hM
    rw [Matrix.relativeEntropy_of_ker_le hkerMA, EReal.coe_le_coe_iff,
      show A * (cfc Real.log A - cfc Real.log M) = A * (cfc Real.log A - cfc Real.log B) - A * S by
        rw [← hAS, ← Matrix.mul_sub]; congr 1; abel, Matrix.trace_sub, map_sub, map_sub] at hklein
    have htrA : RCLike.re A.trace = 1 := by rw [trace_pinchingChannel hQorth hQsum ρ, hρ.re_trace]
    have htrM : RCLike.re M.trace = c0 * q 0 + c1 * q 1 + p 2 := by
      simp only [M, Matrix.trace_sum, Matrix.trace_smul, map_sum, RCLike.smul_re]
      have hq_tr (i : Fin 3) : RCLike.re (Q3 i * σ * Q3 i).trace = q i := by
        dsimp [q]; rw [Matrix.trace_mul_comm (Q3 i * σ) (Q3 i), ← Matrix.mul_assoc,
          show Q3 i * Q3 i = Q3 i by simpa using hQorth i i]
      rw [Fin.sum_univ_three, hq_tr 0, hq_tr 1, hq_tr 2, hq2]; simp [c]
    have htrAS : RCLike.re (A * S).trace = p 0 * Real.log c0 + p 1 * Real.log c1 := by
      dsimp only [S]; rw [Matrix.trace_mul_comm, Finset.sum_mul, Matrix.trace_sum, map_sum]
      have hp_tr (i : Fin 3) : RCLike.re (Real.log (c i) • Q3 i * A).trace =
          Real.log (c i) * p i := by
        rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re,
          trace_mul_pinchingChannel_eq_diag hQorth i ρ]
      rw [Fin.sum_univ_three, hp_tr 0, hp_tr 1, hp_tr 2]; dsimp [c]; rw [Real.log_one]; ring
    have hdpi := relativeEntropy_pinchingChannel_le hQh hQorth hQsum hρ.posSemidef hσ_psd
    rw [Matrix.relativeEntropy_of_ker_le hkerAB, Matrix.relativeEntropy_of_ker_le hker,
      EReal.coe_le_coe_iff] at hdpi; linarith
  have hrel_ge : Real.log 2 - Real.binEntropy ((1 - δ) / 2) ≤
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    obtain hδ_eq1 | hδ_lt1 := (traceNorm_sub_pinchingChannel_le_one hP hρ).eq_or_lt
    · change δ = 1 at hδ_eq1; rw [hδ_eq1, sub_self, zero_div, Real.binEntropy_zero, sub_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      linarith [h3 2 (2 * ε) zero_lt_two (by positivity),
        show (p 0 * Real.log 2 + p 0 - 2 * q 0) + (p 1 * Real.log (2 * ε) + p 1 - 2 * ε * q 1) =
          Real.log 2 - ε by rw [hq0, hq1, show p 0 + p 1 = s from rfl, hp0_eq, hp1_eq,
            show s = 1 by linarith, hδ_eq1]; ring]
    · change δ < 1 at hδ_lt1; have hδ_nn : 0 ≤ δ := Matrix.traceNorm_nonneg Δ
      have hv := h3 (1 + δ) (1 - δ) (by linarith) (by linarith)
      have hbin : Real.log 2 - Real.binEntropy ((1 - δ) / 2) =
          (1 + δ) / 2 * Real.log (1 + δ) + (1 - δ) / 2 * Real.log (1 - δ) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          show 1 - (1 - δ) / 2 = (1 + δ) / 2 by ring, Real.negMulLog_def]; dsimp only []
        rw [Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) two_ne_zero]; ring
      have hlog_np : Real.log (1 + δ) + Real.log (1 - δ) ≤ 0 := by
        rw [← Real.log_mul (by linarith) (by linarith)]; simpa using Real.log_le_log
          (mul_pos (by linarith) (by linarith)) (by nlinarith [sq_nonneg δ] : (1 + δ) * (1 - δ) ≤ 1)
      have hprod_np := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1 - s) / 2 by linarith) hlog_np
      linarith [hv, hprod_np, show (p 0 * Real.log (1 + δ) + p 0 - (1 + δ) * q 0) +
          (p 1 * Real.log (1 - δ) + p 1 - (1 - δ) * q 1) = Real.log 2 -
            Real.binEntropy ((1 - δ) / 2) - (1 - s) / 2 * (Real.log (1 + δ) + Real.log (1 - δ)) by
        rw [hbin, hq0, hq1, show p 0 + p 1 = s from rfl, hp0_eq, hp1_eq]; ring]
  rw [relativeEntropyBits_def, binEntropyBits_def, le_div_iff₀ hlog2]
  linarith [hrel_ge, show (1 - Real.binEntropy ((1 - δ) / 2) / Real.log 2) * Real.log 2 =
    Real.log 2 - Real.binEntropy ((1 - δ) / 2) by field_simp [hlog2.ne']]
/-- Single-projector form of **Theorem 1** (`eqn1069`). -/
theorem theorem1_modified_pinsker_proj {Q ρ : Matrix d d 𝕜} (hQh : Q.IsHermitian)
    (hQ2 : Q * Q = Q) (hρ : ρ.IsDensityMatrix) :
    1 - binEntropyBits ((1 - (ρ - pinchingChannel ![Q, 1 - Q] ρ).traceNorm) / 2) ≤
      relativeEntropyBits ρ (pinchingChannel ![Q, 1 - Q] ρ) :=
  theorem1_modified_pinsker (isBinaryProjMeas_pair hQh hQ2) hρ
end ModifiedPinsker
/-- Concavity of the bit-unit binary Shannon entropy `binEntropyBits` on `[0, 1]` (`eqn3.5`). -/
theorem concaveOn_binEntropyBits : ConcaveOn ℝ (Set.Icc 0 1) binEntropyBits := by
  rw [show binEntropyBits = (Real.log 2)⁻¹ • Real.binEntropy by
    ext x; simp [binEntropyBits_def, div_eq_inv_mul]]
  exact Real.strictConcave_binEntropy.concaveOn.smul (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
/-- Two-point Jensen inequality for `binEntropyBits` on `[0, 1]` (`eqn3.5`). -/
theorem binEntropyBits_combo_ge {lam a b : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    lam * binEntropyBits a + (1 - lam) * binEntropyBits b ≤
      binEntropyBits (lam * a + (1 - lam) * b) := by
  simpa [smul_eq_mul] using concaveOn_binEntropyBits.2 ha hb h0 (sub_nonneg.mpr h1) (by ring)
section BipartiteTraceNorm
variable {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [Fintype dB] [DecidableEq dB]
/-- Convex-combination trace-norm pinching objective (`eqn3.7`). -/
def traceNormPinchingObj (lam : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : ℝ :=
  lam * (ρ - pinchingChannel (bipartitePinchingProj P0) ρ).traceNorm +
    (1 - lam) * (ρ - pinchingChannel (bipartitePinchingProj P1) ρ).traceNorm
theorem traceNormPinchingObj_def (lam : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : traceNormPinchingObj lam P0 P1 ρ =
      lam * (ρ - pinchingChannel (bipartitePinchingProj P0) ρ).traceNorm +
        (1 - lam) * (ρ - pinchingChannel (bipartitePinchingProj P1) ρ).traceNorm := by rfl
private lemma isBinaryProjMeas_bipartite [DecidableEq dA] {P : Fin 2 → Matrix dA dA 𝕜}
    (hP : IsBinaryProjMeas P) : IsBinaryProjMeas (bipartitePinchingProj (dB := dB) P) :=
  (isBinaryProjMeas_iff _).mpr ⟨isHermitian_bipartitePinchingProj hP.isHermitian,
    mul_bipartitePinchingProj hP.orth, sum_bipartitePinchingProj hP.sum_eq_one⟩
theorem traceNormPinchingObj_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (P0 P1 : Fin 2 → Matrix dA dA 𝕜) (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :
    0 ≤ traceNormPinchingObj lam P0 P1 ρ := add_nonneg (mul_nonneg h0 (Matrix.traceNorm_nonneg _))
  (mul_nonneg (sub_nonneg.mpr h1) (Matrix.traceNorm_nonneg _))
theorem traceNormPinchingObj_le_one [DecidableEq dA] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    traceNormPinchingObj lam P0 P1 ρ ≤ 1 := by
  rw [traceNormPinchingObj_def]; nlinarith [traceNorm_sub_pinchingChannel_le_one
    (isBinaryProjMeas_bipartite (dB := dB) hP0) hρ, traceNorm_sub_pinchingChannel_le_one
    (isBinaryProjMeas_bipartite (dB := dB) hP1) hρ]
/-- Pointwise modified-Pinsker plus Jensen lower bound on `relEntPinchingCost` (`eqnD.6`). -/
theorem relEntPinchingCost_ge_of_traceNormPinchingObj [DecidableEq dA] {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0)
    (hP1 : IsBinaryProjMeas P1) {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsDensityMatrix) :
    1 - binEntropyBits ((1 - traceNormPinchingObj lam P0 P1 ρ) / 2) ≤
      relEntPinchingCost lam P0 P1 ρ := by
  let L0 := bipartitePinchingProj (dB := dB) P0; let L1 := bipartitePinchingProj (dB := dB) P1
  have hB0 := isBinaryProjMeas_bipartite (dB := dB) hP0
  have hB1 := isBinaryProjMeas_bipartite (dB := dB) hP1
  have ha : (1 - (ρ - pinchingChannel L0 ρ).traceNorm) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [traceNorm_sub_pinchingChannel_le_one hB0 hρ],
      by linarith [Matrix.traceNorm_nonneg (ρ - pinchingChannel L0 ρ)]⟩
  have hb : (1 - (ρ - pinchingChannel L1 ρ).traceNorm) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [traceNorm_sub_pinchingChannel_le_one hB1 hρ],
      by linarith [Matrix.traceNorm_nonneg (ρ - pinchingChannel L1 ρ)]⟩
  rw [show (1 - traceNormPinchingObj lam P0 P1 ρ) / 2 =
      lam * ((1 - (ρ - pinchingChannel L0 ρ).traceNorm) / 2) +
        (1 - lam) * ((1 - (ρ - pinchingChannel L1 ρ).traceNorm) / 2) by
    dsimp [L0, L1]; rw [traceNormPinchingObj_def]; ring, relEntPinchingCost_def]
  nlinarith [binEntropyBits_combo_ge h0 h1 ha hb, theorem1_modified_pinsker hB0 hρ,
    theorem1_modified_pinsker hB1 hρ]
end BipartiteTraceNorm
/-- Fixed-angle two-qubit trace-norm optimization `n*(S)` for fixed `(φ_A, φ_B)` (`eqn4.6`). -/
def nStarTraceNormFixed (𝕜 : Type*) [RCLike 𝕜] (lam φA φB S : ℝ) : ℝ :=
  sInf { traceNormPinchingObj lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
    ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
    (ρ) (_ : ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) }
theorem nStarTraceNormFixed_def (𝕜 : Type*) [RCLike 𝕜] (lam φA φB S : ℝ) :
    nStarTraceNormFixed 𝕜 lam φA φB S = sInf { traceNormPinchingObj lam
      ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
      (ρ) (_ : ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) } := by rfl
/-- Two-qubit trace-norm optimization `n*(S)` over `(φ_A, φ_B) ∈ [0, π / 2]²` (`eqn3.8`). -/
def nStarTraceNorm (𝕜 : Type*) [RCLike 𝕜] (lam S : ℝ) : ℝ :=
  sInf { traceNormPinchingObj lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
    ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ | (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧
      φB ∈ Set.Icc 0 (Real.pi / 2) ∧ ρ.IsDensityMatrix ∧
      RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) }
theorem nStarTraceNorm_def (𝕜 : Type*) [RCLike 𝕜] (lam S : ℝ) : nStarTraceNorm 𝕜 lam S =
    sInf { traceNormPinchingObj lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ | (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧
        φB ∈ Set.Icc 0 (Real.pi / 2) ∧ ρ.IsDensityMatrix ∧
        RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) } := by rfl
theorem nStarTraceNorm_nonneg {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (S : ℝ) : 0 ≤ nStarTraceNorm 𝕜 lam S := by
  rw [nStarTraceNorm_def]; refine Real.sInf_nonneg fun _ ⟨_, _, ρ, _, h⟩ ↦
    h ▸ traceNormPinchingObj_nonneg h0 h1 _ _ ρ
/-- Two-qubit relative-entropy lower bound `eqnD.6`: `1 - h((1 - n*(S)) / 2) ≤ C*_{ℂ^{4×4}}(S)`. -/
theorem cStarTwoQubit_ge_of_nStarTraceNorm {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) {S : ℝ} (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    1 - binEntropyBits ((1 - nStarTraceNorm 𝕜 lam S) / 2) ≤ cStarTwoQubit 𝕜 lam S := by
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := exists_isDensityMatrix_twoQubitCHSH_eq (𝕜 := 𝕜) hS
  rw [cStarTwoQubit_def]; refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀,
    ⟨⟨by positivity, le_rfl⟩, ⟨by positivity, le_rfl⟩, hρ₀, hS₀⟩, rfl⟩⟩
    fun _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, h⟩ ↦ h ▸ ?_
  let P0 := ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]; let P1 := ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
  have hn_ge : nStarTraceNorm 𝕜 lam S ≤ traceNormPinchingObj lam P0 P1 ρ := by
    rw [nStarTraceNorm_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, ρ', _, h⟩ ↦ h ▸ traceNormPinchingObj_nonneg h0 h1 _ _ ρ'⟩
      ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
  have hn_le1 := traceNormPinchingObj_le_one h0 h1 (isBinaryProjMeas_angleProj 0)
    (isBinaryProjMeas_angleProj φA) hρ
  have hn_nn := traceNormPinchingObj_nonneg h0 h1 P0 P1 ρ
  have hmono : binEntropyBits ((1 - traceNormPinchingObj lam P0 P1 ρ) / 2) ≤
      binEntropyBits ((1 - nStarTraceNorm 𝕜 lam S) / 2) := by
    rw [binEntropyBits_def, binEntropyBits_def]
    exact div_le_div_of_nonneg_right (Real.binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [nStarTraceNorm_nonneg (𝕜 := 𝕜) h0 h1 S]⟩
      (by linarith)) (Real.log_pos one_lt_two).le
  linarith [relEntPinchingCost_ge_of_traceNormPinchingObj h0 h1 (isBinaryProjMeas_angleProj 0)
    (isBinaryProjMeas_angleProj φA) hρ]
section FrobeniusAndSDP
open scoped Matrix.Norms.Frobenius
/-- Binary classical Pinsker inequality: `(1 / 2) x² ≤ log 2 - binEntropy ((1 - x) / 2)`. -/
theorem log_two_sub_binEntropy_ge_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * x ^ 2 ≤ Real.log 2 - Real.binEntropy ((1 - x) / 2) := by
  let g := fun t ↦ Real.log 2 - Real.binEntropy ((1 - t) / 2) - (1 / 2 : ℝ) * t ^ 2
  let g' := fun t ↦ (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) - t
  have hg'_nn (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ g' t := by
    have hd' (y : ℝ) (hy : y ∈ Set.Icc 0 t) :
        HasDerivAt g' ((1 / 2 : ℝ) * ((1 + y)⁻¹ * 1 - (1 - y)⁻¹ * (-1)) - 1) y :=
      ((((Real.hasDerivAt_log (by linarith [hy.1] : 1 + y ≠ 0)).comp y
        ((hasDerivAt_id y).const_add 1)).fun_sub
        ((Real.hasDerivAt_log (by linarith [hy.2, ht.2] : 1 - y ≠ 0)).comp y
          ((hasDerivAt_id y).const_sub 1))).const_mul (1 / 2 : ℝ)).fun_sub (hasDerivAt_id y)
    have hmono' : MonotoneOn g' (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun y hy ↦ (hd' y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hd' y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hd' y (interior_subset hy)).deriv]; rw [interior_Icc] at hy
        have hp1 : 0 < 1 + y := by linarith [hy.1]
        have hp2 : 0 < 1 - y := by linarith [hy.2, ht.2]
        rw [show (1 / 2 : ℝ) * ((1 + y)⁻¹ * 1 - (1 - y)⁻¹ * (-1)) - 1 =
          y ^ 2 / ((1 + y) * (1 - y)) by field_simp [hp1.ne', hp2.ne']; ring]; positivity
    simpa [g'] using hmono' ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hbin := (Real.hasDerivAt_binEntropy (by linarith [ht.2]) (by linarith [ht.1])).comp t
      (by simpa [neg_div] using ((hasDerivAt_id t).const_sub 1).div_const 2 :
        HasDerivAt (fun z : ℝ ↦ (1 - z) / 2) (-1 / 2) t)
    rw [← show 0 - (Real.log (1 - (1 - t) / 2) - Real.log ((1 - t) / 2)) * (-1 / 2) -
        (1 / 2 : ℝ) * (2 * t ^ 1) = g' t by
      rw [show 1 - (1 - t) / 2 = (1 + t) / 2 by ring,
        Real.log_div (by linarith [ht.1]) two_ne_zero,
        Real.log_div (by linarith [ht.2]) two_ne_zero]; dsimp [g']; ring]
    exact ((hasDerivAt_const t (Real.log 2)).fun_sub hbin).fun_sub
      ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
  have hcg : Continuous g := (continuous_const.sub
    (Real.binEntropy_continuous.comp (by fun_prop))).sub (by fun_prop)
  have hgx := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcg.continuousOn
    (fun t ht ↦ (hd t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hd t ht).deriv]; exact hg'_nn t ht)
    ⟨le_rfl, zero_le_one⟩ hx hx.1
  rw [show g 0 = 0 by dsimp [g]; rw [show (1 - (0 : ℝ)) / 2 = 2⁻¹ by norm_num,
    Real.binEntropy_two_inv]; ring] at hgx; dsimp [g] at hgx; linarith
section SquareFrobeniusBridge
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
/-- For binary projective `P` and Hermitian `ρ`, `‖ρ - Λ[ρ]‖_F² ≤ (1 / 2) ‖ρ - Λ[ρ]‖₁²`. -/
theorem frobenius_norm_sq_sub_pinchingChannel_le_half_traceNorm_sq {P : Fin 2 → Matrix d d 𝕜}
    (hP : IsBinaryProjMeas P) {ρ : Matrix d d 𝕜} (hρ : ρ.IsHermitian) :
    ‖ρ - pinchingChannel P ρ‖ ^ 2 ≤ (1 / 2 : ℝ) * (ρ - pinchingChannel P ρ).traceNorm ^ 2 := by
  let Δ := ρ - pinchingChannel P ρ
  have hΔ := hρ.sub (isHermitian_pinchingChannel hP.isHermitian hρ)
  have htr0 : ∑ i : d, hΔ.eigenvalues i = 0 := by
    have h2 := congrArg RCLike.re hΔ.trace_eq_sum_eigenvalues
    rw [show Δ.trace = 0 by dsimp [Δ]; rw [Matrix.trace_sub,
      trace_pinchingChannel hP.orth hP.sum_eq_one ρ, sub_self], map_zero, map_sum] at h2
    simpa using h2.symm
  let xp := fun i : d ↦ max (hΔ.eigenvalues i) 0; let xm := fun i : d ↦ max (-hΔ.eigenvalues i) 0
  have hpt (i : d) : xp i - xm i = hΔ.eigenvalues i ∧ xp i + xm i = |hΔ.eigenvalues i| ∧
      hΔ.eigenvalues i ^ 2 = xp i ^ 2 + xm i ^ 2 := by
    dsimp [xp, xm]; rcases le_total 0 (hΔ.eigenvalues i) with h | h <;>
      [rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h];
        rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]] <;>
      (refine ⟨?_, ?_, ?_⟩ <;> ring)
  have hSp_Sm : ∑ i, xp i = ∑ i, xm i := by
    linarith [show ∑ i, xp i - ∑ i, xm i = 0 by
      rw [← Finset.sum_sub_distrib, (Finset.sum_congr rfl fun i _ ↦ (hpt i).1), htr0]]
  have hSp_half : ∑ i, xp i = (1 / 2 : ℝ) * ∑ i, |hΔ.eigenvalues i| := by
    linarith [show ∑ i, xp i + ∑ i, xm i = ∑ i, |hΔ.eigenvalues i| by
      rw [← Finset.sum_add_distrib, (Finset.sum_congr rfl fun i _ ↦ (hpt i).2.1)]]
  have hsq_le (u : d → ℝ) (hu : ∀ i, 0 ≤ u i) : ∑ i, u i ^ 2 ≤ (∑ i, u i) ^ 2 := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_univ i)) (hu i)
  rw [show ‖Δ‖ ^ 2 = ∑ i, hΔ.eigenvalues i ^ 2 by
    rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hΔ.eq, ← sq,
      hΔ.trace_pow_eq_sum_eigenvalues_pow 2, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq], hΔ.traceNorm_eq_sum_abs_eigenvalues]
  calc ∑ i, hΔ.eigenvalues i ^ 2 = ∑ i, xp i ^ 2 + ∑ i, xm i ^ 2 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hpt i).2.2
    _ ≤ (∑ i, xp i) ^ 2 + (∑ i, xm i) ^ 2 :=
        add_le_add (hsq_le _ fun _ ↦ le_max_right _ _) (hsq_le _ fun _ ↦ le_max_right _ _)
    _ = (1 / 2 : ℝ) * (∑ i, |hΔ.eigenvalues i|) ^ 2 := by rw [← hSp_Sm, hSp_half]; ring
/-- Exact Frobenius Pinsker bound: `‖ρ - Λ[ρ]‖_F² ≤ log 2 * D_bits(ρ ‖ Λ[ρ])`. -/
theorem frobenius_norm_sq_le_log_two_mul_relativeEntropyBits {P : Fin 2 → Matrix d d 𝕜}
    (hP : IsBinaryProjMeas P) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    ‖ρ - pinchingChannel P ρ‖ ^ 2 ≤ Real.log 2 * relativeEntropyBits ρ (pinchingChannel P ρ) := by
  let δ := (ρ - pinchingChannel P ρ).traceNorm; have hlog2 := Real.log_pos one_lt_two
  linarith [frobenius_norm_sq_sub_pinchingChannel_le_half_traceNorm_sq hP hρ.isHermitian,
    log_two_sub_binEntropy_ge_sq ⟨Matrix.traceNorm_nonneg _,
      traceNorm_sub_pinchingChannel_le_one hP hρ⟩,
    mul_le_mul_of_nonneg_left (theorem1_modified_pinsker hP hρ) hlog2.le,
    show Real.log 2 * (1 - binEntropyBits ((1 - δ) / 2)) =
      Real.log 2 - Real.binEntropy ((1 - δ) / 2) by rw [binEntropyBits_def]; field_simp [hlog2.ne']]
/-- Reciprocal `log 2` form `(log 2)⁻¹ * ‖ρ - Λ[ρ]‖_F² ≤ D_bits(ρ ‖ Λ[ρ])`. -/
theorem inv_log_two_mul_frobenius_norm_sq_le_relativeEntropyBits {P : Fin 2 → Matrix d d 𝕜}
    (hP : IsBinaryProjMeas P) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    (Real.log 2)⁻¹ * ‖ρ - pinchingChannel P ρ‖ ^ 2 ≤ relativeEntropyBits ρ (pinchingChannel P ρ) :=
  (inv_mul_le_iff₀ (Real.log_pos one_lt_two)).mpr
    (frobenius_norm_sq_le_log_two_mul_relativeEntropyBits hP hρ)
/-- Unweighted Frobenius lower bound `‖ρ - Λ[ρ]‖_F² ≤ D_bits(ρ ‖ Λ[ρ])` (`log 2 < 1`). -/
theorem frobenius_norm_sq_le_relativeEntropyBits {P : Fin 2 → Matrix d d 𝕜}
    (hP : IsBinaryProjMeas P) {ρ : Matrix d d 𝕜} (hρ : ρ.IsDensityMatrix) :
    ‖ρ - pinchingChannel P ρ‖ ^ 2 ≤ relativeEntropyBits ρ (pinchingChannel P ρ) := by
  have hlog2_lt_one : Real.log 2 < 1 := by
    simpa using Real.log_lt_log zero_lt_two
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
  have hrel_nn : 0 ≤ relativeEntropyBits ρ (pinchingChannel P ρ) := by
    rw [relativeEntropyBits_pinchingChannel_eq_sub hP.isHermitian hP.orth hP.sum_eq_one
      hρ.posSemidef, sub_nonneg]
    exact vonNeumannEntropyBits_le_pinchingChannel hP.isHermitian hP.orth
      hP.sum_eq_one hρ.posSemidef
  nlinarith [frobenius_norm_sq_le_log_two_mul_relativeEntropyBits hP hρ]
/-- Two-projector difference `ρ - Λ[ρ] = (P 0 * ρ + ρ * P 0) - 2 • (P 0 * ρ * P 0)` (`eqn4.4`). -/
theorem sub_pinchingChannel_two_eq_of_eq_one_sub {P : Fin 2 → Matrix d d 𝕜} (hP1 : P 1 = 1 - P 0)
    (ρ : Matrix d d 𝕜) : ρ - pinchingChannel P ρ =
      (P 0 * ρ + ρ * P 0) - (2 : ℝ) • (P 0 * ρ * P 0) := by
  rw [sub_pinchingChannel_two_eq (by rw [Fin.sum_univ_two, hP1, add_sub_cancel]) ρ,
    two_smul, two_smul]
end SquareFrobeniusBridge
section SquareMatrixSDP
variable {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
private lemma traceNorm_fromBlocks_aux (M : Matrix d d 𝕜) :
    (∀ P Q : Matrix d d 𝕜, (Matrix.fromBlocks P M Mᴴ Q).PosSemidef →
      M.traceNorm ≤ (1 / 2 : ℝ) * RCLike.re (P.trace + Q.trace)) ∧
    ∃ P Q : Matrix d d 𝕜, (Matrix.fromBlocks P M Mᴴ Q).PosSemidef ∧
      (1 / 2 : ℝ) * RCLike.re (P.trace + Q.trace) = M.traceNorm := by
  classical
  obtain ⟨U, hU, hH⟩ := Matrix.exists_unitary_mul_posSemidef M; let H := U * M
  have hUhU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have htrH : RCLike.re H.trace = M.traceNorm := by
    rw [← hH.traceNorm_eq_re_trace]
    exact Matrix.traceNorm_unitary_mul (⟨U, hU⟩ : Matrix.unitaryGroup d 𝕜) M
  refine ⟨fun P Q hpsd ↦ ?_, ?_⟩
  · let R : Matrix (d ⊕ d) (d ⊕ d) 𝕜 := Matrix.fromBlocks U (-1) 0 0
    have htop : (R * Matrix.fromBlocks P M Mᴴ Q * Rᴴ).submatrix Sum.inl Sum.inl =
        U * P * Uᴴ - H - Mᴴ * Uᴴ + Q := by
      change (R * Matrix.fromBlocks P M Mᴴ Q * Rᴴ).toBlocks₁₁ = _; dsimp [H]
      simp only [R, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
        Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.add_mul]; abel
    have hpsd' : (U * P * Uᴴ - H - Mᴴ * Uᴴ + Q).PosSemidef :=
      htop ▸ (hpsd.mul_mul_conjTranspose_same R).submatrix Sum.inl
    have htr_nn : 0 ≤ RCLike.re (U * P * Uᴴ - H - Mᴴ * Uᴴ + Q).trace :=
      hpsd'.traceNorm_eq_re_trace ▸ Matrix.traceNorm_nonneg _
    rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_conj_of_conjTranspose_mul_self hUhU P, map_add, map_sub, map_sub, htrH,
      show RCLike.re (Mᴴ * Uᴴ).trace = M.traceNorm by
        rw [← Matrix.conjTranspose_mul U M, hH.isHermitian.eq, htrH]] at htr_nn
    rw [map_add]; linarith
  · have hM_eq : Uᴴ * H = M := by dsimp [H]; rw [← Matrix.mul_assoc, hUhU, Matrix.one_mul]
    have hMh_eq : H * U = Mᴴ := by
      rw [← hM_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.isHermitian.eq]
    let L : Matrix (d ⊕ d) d 𝕜 := Matrix.of fun i j ↦ match i with
      | Sum.inl r => Uᴴ r j | Sum.inr r => (1 : Matrix d d 𝕜) r j
    have hL_eq : L * H * Lᴴ = Matrix.fromBlocks (Uᴴ * H * U) M Mᴴ H := by
      rw [← hMh_eq, ← hM_eq]; ext i j; rcases i with r | r <;> rcases j with s | s <;>
        simp [L, Matrix.fromBlocks, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    refine ⟨Uᴴ * H * U, H, hL_eq ▸ hH.mul_mul_conjTranspose_same L, ?_⟩
    have htrP := Matrix.trace_conj_of_conjTranspose_mul_self
      (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU :
        (Uᴴ)ᴴ * Uᴴ = 1) H
    rw [Matrix.conjTranspose_conjTranspose] at htrP; rw [htrP, map_add, htrH]; ring
/-- **Trace-norm Schur-complement SDP (`eqn4.3`)**: `‖M‖₁ = inf { (1/2) Re Tr(P + Q) | ... }`. -/
theorem traceNorm_eq_sInf_fromBlocks (M : Matrix d d 𝕜) :
    M.traceNorm = sInf { (1 / 2 : ℝ) * RCLike.re (P.trace + Q.trace) |
      (P) (Q) (_ : (Matrix.fromBlocks P M Mᴴ Q).PosSemidef) } := by
  obtain ⟨hle, P₀, Q₀, hpsd₀, heq₀⟩ := traceNorm_fromBlocks_aux M; refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨P₀, Q₀, hpsd₀, rfl⟩⟩ fun _ ⟨P, Q, hpsd, h⟩ ↦ h ▸ hle P Q hpsd
  · rw [← heq₀]; exact csInf_le ⟨M.traceNorm, fun _ ⟨P, Q, hpsd, h⟩ ↦ h ▸ hle P Q hpsd⟩
      ⟨P₀, Q₀, hpsd₀, rfl⟩
/-- Hermitian specialization of `eqn4.3` (`M = Mᴴ`, as in `eqn4.6`). -/
theorem isHermitian_traceNorm_eq_sInf_fromBlocks {M : Matrix d d 𝕜} (hM : M.IsHermitian) :
    M.traceNorm = sInf { (1 / 2 : ℝ) * RCLike.re (P.trace + Q.trace) |
      (P) (Q) (_ : (Matrix.fromBlocks P M M Q).PosSemidef) } := by
  simpa [hM.eq] using traceNorm_eq_sInf_fromBlocks M
/-- **Lemma 10**: `P * ρ = (1 / 2) • (ρ * P + P * ρ) - (1 / 2) • (ρ * P - P * ρ)`. -/
theorem lemma10_mul_eq_anticommutator_sub_commutator (P ρ : Matrix d d 𝕜) :
    P * ρ = (1 / 2 : ℝ) • (ρ * P + P * ρ) - (1 / 2 : ℝ) • (ρ * P - P * ρ) := by
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_mul]; push_cast; ring
end SquareMatrixSDP
private lemma sInf_eq_sdp_and_neg_sSup {A B : Set ℝ} (hB0 : ∀ y ∈ B, 0 ≤ y)
    (hAB : A ⊆ B) (hBA : ∀ y ∈ B, ∃ x ∈ A, x ≤ y) :
    sInf A = sInf B ∧ sInf A = -sSup ((fun x : ℝ ↦ -x) '' B) := by
  have heq : sInf A = sInf B := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · rw [Set.subset_empty_iff.mp hAB]
    · obtain ⟨x₀, hx₀, _⟩ := hBA y₀ hy₀
      refine le_antisymm (le_csInf ⟨y₀, hy₀⟩ fun y hy ↦ ?_) (csInf_le_csInf ⟨0, hB0⟩ ⟨x₀, hx₀⟩ hAB)
      obtain ⟨x, hx, hxy⟩ := hBA y hy
      exact (csInf_le (⟨0, fun z hz ↦ hB0 z (hAB hz)⟩ : BddBelow A) hx).trans hxy
  refine ⟨heq, heq.trans ?_⟩; rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  · have hsup : sSup ((fun x : ℝ ↦ -x) '' B) = -sInf B :=
      csSup_eq_of_forall_le_of_forall_lt_exists_gt (hBne.image _)
        (fun _ ⟨y, hy, h⟩ ↦ by linarith [h, csInf_le ⟨0, hB0⟩ hy]) fun w hw ↦ by
          obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt hBne (show sInf B < -w by linarith)
          exact ⟨-y, ⟨y, hy, rfl⟩, by linarith⟩
    rw [hsup, neg_neg]
/-- **Repaired fixed-angle trace-norm SDP (`eqn4.6`)**: both `sInf` and `-sSup (-...)` forms. -/
theorem nStarTraceNormFixed_eq_sdp {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (φA φB S : ℝ) :
    let Δ0 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
      ρ - pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]) ρ
    let Δ1 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
      ρ - pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ
    let sdpSet : Set ℝ :=
      { (lam / 2) * RCLike.re (P0 + Q0).trace + ((1 - lam) / 2) * RCLike.re (P1 + Q1).trace |
        (ρ) (P0) (Q0) (P1) (Q1) (_ : ρ.IsDensityMatrix ∧
          RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S ∧
          (Matrix.fromBlocks P0 (Δ0 ρ) (Δ0 ρ)ᴴ Q0).PosSemidef ∧
          (Matrix.fromBlocks P1 (Δ1 ρ) (Δ1 ρ)ᴴ Q1).PosSemidef) }
    nStarTraceNormFixed 𝕜 lam φA φB S = sInf sdpSet ∧
      nStarTraceNormFixed 𝕜 lam φA φB S = -sSup ((fun x : ℝ ↦ -x) '' sdpSet) := by
  intro Δ0 Δ1 sdpSet; rw [nStarTraceNormFixed_def]; refine sInf_eq_sdp_and_neg_sSup ?_ ?_ ?_
  · rintro _ ⟨ρ, P0, Q0, P1, Q1, ⟨_, _, hp0, hp1⟩, rfl⟩; rw [Matrix.trace_add, Matrix.trace_add]
    nlinarith [(traceNorm_fromBlocks_aux _).1 P0 Q0 hp0, (traceNorm_fromBlocks_aux _).1 P1 Q1 hp1,
      Matrix.traceNorm_nonneg (Δ0 ρ), Matrix.traceNorm_nonneg (Δ1 ρ)]
  · rintro _ ⟨ρ, ⟨hρ, hS'⟩, rfl⟩; obtain ⟨_, P0, Q0, hp0, he0⟩ := traceNorm_fromBlocks_aux (Δ0 ρ)
    obtain ⟨_, P1, Q1, hp1, he1⟩ := traceNorm_fromBlocks_aux (Δ1 ρ)
    refine ⟨ρ, P0, Q0, P1, Q1, ⟨hρ, hS', hp0, hp1⟩, ?_⟩
    rw [traceNormPinchingObj_def, ← he0, ← he1, Matrix.trace_add, Matrix.trace_add]; ring
  · rintro _ ⟨ρ, P0, Q0, P1, Q1, ⟨hρ, hS', hp0, hp1⟩, rfl⟩; refine ⟨_, ⟨ρ, ⟨hρ, hS'⟩, rfl⟩, ?_⟩
    rw [traceNormPinchingObj_def, Matrix.trace_add, Matrix.trace_add]
    nlinarith [(traceNorm_fromBlocks_aux _).1 P0 Q0 hp0, (traceNorm_fromBlocks_aux _).1 P1 Q1 hp1]
section BipartiteFrobenius
variable {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [Fintype dB] [DecidableEq dB]
/-- Explicit bipartite `Q ⊗ 1` anticommutator expansion of `ρ - Λ[ρ]` (`eqn4.4`–`eqn4.5`). -/
theorem sub_bipartitePinchingChannel_eq [DecidableEq dA] {P : Fin 2 → Matrix dA dA 𝕜}
    (hP1 : P 1 = 1 - P 0) (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :
    ρ - pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ =
      ((P 0 ⊗ₖ (1 : Matrix dB dB 𝕜)) * ρ + ρ * (P 0 ⊗ₖ (1 : Matrix dB dB 𝕜))) -
        (2 : ℝ) • ((P 0 ⊗ₖ (1 : Matrix dB dB 𝕜)) * ρ * (P 0 ⊗ₖ (1 : Matrix dB dB 𝕜))) := by
  rw [sub_pinchingChannel_two_eq (sum_bipartitePinchingProj (dB := dB)
    (by rw [Fin.sum_univ_two, hP1, add_sub_cancel])) ρ, bipartitePinchingProj_def,
    two_smul, two_smul]
/-- Regularized squared-Frobenius pinching objective (`eqn5.26`). -/
def frobPinchingObj (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : ℝ :=
  lam * ‖ρ - pinchingChannel (bipartitePinchingProj P0) ρ‖ ^ 2 +
    (1 - lam) * ‖ρ - pinchingChannel (bipartitePinchingProj P1) ρ‖ ^ 2 + (mu / 2) * ‖ρ‖ ^ 2
theorem frobPinchingObj_def (lam mu : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : frobPinchingObj lam mu P0 P1 ρ =
      lam * ‖ρ - pinchingChannel (bipartitePinchingProj P0) ρ‖ ^ 2 +
        (1 - lam) * ‖ρ - pinchingChannel (bipartitePinchingProj P1) ρ‖ ^ 2 +
        (mu / 2) * ‖ρ‖ ^ 2 := by rfl
/-- Trace-of-square expansion of `frobPinchingObj` for Hermitian `ρ` (`eqn5.79n`). -/
theorem frobPinchingObj_eq_re_trace_sq [DecidableEq dA] (lam mu : ℝ)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : ∀ i, (P0 i).IsHermitian) (hP1 : ∀ i, (P1 i).IsHermitian)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsHermitian) : frobPinchingObj lam mu P0 P1 ρ =
      lam * RCLike.re ((ρ - pinchingChannel (bipartitePinchingProj P0) ρ) ^ 2).trace +
        (1 - lam) * RCLike.re ((ρ - pinchingChannel (bipartitePinchingProj P1) ρ) ^ 2).trace +
        (mu / 2) * RCLike.re (ρ ^ 2).trace := by
  have hsq {X : Matrix (dA × dB) (dA × dB) 𝕜} (hX : X.IsHermitian) :
      ‖X‖ ^ 2 = RCLike.re (X ^ 2).trace := by
    rw [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, hX.eq, sq]
  rw [frobPinchingObj_def,
    hsq (hρ.sub (isHermitian_pinchingChannel (isHermitian_bipartitePinchingProj hP0) hρ)),
    hsq (hρ.sub (isHermitian_pinchingChannel (isHermitian_bipartitePinchingProj hP1) hρ)), hsq hρ]
/-- Anticommutator-commutator expansion of `frobPinchingObj` (`eqn1935`). -/
theorem frobPinchingObj_eq_anticommutator_commutator [DecidableEq dA] (lam mu : ℝ)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.IsHermitian) :
    let Q0 := P0 0 ⊗ₖ (1 : Matrix dB dB 𝕜); let Q1 := P1 0 ⊗ₖ (1 : Matrix dB dB 𝕜)
    frobPinchingObj lam mu P0 P1 ρ =
      lam * RCLike.re ((ρ - ((1 / 2 : ℝ) • (ρ * Q0 + Q0 * ρ) -
        (1 / 2 : ℝ) • (ρ * Q0 - Q0 * ρ)) * Q0 - ((1 / 2 : ℝ) • (ρ * (1 - Q0) + (1 - Q0) * ρ) -
          (1 / 2 : ℝ) • (ρ * (1 - Q0) - (1 - Q0) * ρ)) * (1 - Q0)) ^ 2).trace +
      (1 - lam) * RCLike.re ((ρ - ((1 / 2 : ℝ) • (ρ * Q1 + Q1 * ρ) -
        (1 / 2 : ℝ) • (ρ * Q1 - Q1 * ρ)) * Q1 - ((1 / 2 : ℝ) • (ρ * (1 - Q1) + (1 - Q1) * ρ) -
          (1 / 2 : ℝ) • (ρ * (1 - Q1) - (1 - Q1) * ρ)) * (1 - Q1)) ^ 2).trace +
      (mu / 2) * RCLike.re (ρ ^ 2).trace := by
  intro Q0 Q1; have hexp {P : Fin 2 → Matrix dA dA 𝕜} (hP : IsBinaryProjMeas P) :
      let Q := P 0 ⊗ₖ (1 : Matrix dB dB 𝕜); pinchingChannel (bipartitePinchingProj P) ρ =
        ((1 / 2 : ℝ) • (ρ * Q + Q * ρ) - (1 / 2 : ℝ) • (ρ * Q - Q * ρ)) * Q +
          ((1 / 2 : ℝ) • (ρ * (1 - Q) + (1 - Q) * ρ) -
            (1 / 2 : ℝ) • (ρ * (1 - Q) - (1 - Q) * ρ)) * (1 - Q) := by
    intro Q; have hs := sum_bipartitePinchingProj (dB := dB) hP.sum_eq_one
    rw [Fin.sum_univ_two, bipartitePinchingProj_def P 0] at hs
    rw [pinchingChannel_def, Fin.sum_univ_two, bipartitePinchingProj_def P 0,
      eq_sub_of_add_eq' hs, ← lemma10_mul_eq_anticommutator_sub_commutator Q ρ,
      ← lemma10_mul_eq_anticommutator_sub_commutator (1 - Q) ρ]
  rw [frobPinchingObj_eq_re_trace_sq lam mu hP0.isHermitian hP1.isHermitian hρ,
    hexp hP0, hexp hP1, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
end BipartiteFrobenius
/-- Fixed-angle regularized squared-Frobenius optimization `n*(S)` for `(φ_A, φ_B)` (`eqn5.30`). -/
def nStarFrobFixed (𝕜 : Type*) [RCLike 𝕜] (lam mu φA φB S : ℝ) : ℝ :=
  sInf { frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
    ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
    (ρ) (_ : ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) }
theorem nStarFrobFixed_def (𝕜 : Type*) [RCLike 𝕜] (lam mu φA φB S : ℝ) :
    nStarFrobFixed 𝕜 lam mu φA φB S = sInf { frobPinchingObj lam mu
      ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
      (ρ) (_ : ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) } := by rfl
/-- Regularized squared-Frobenius two-qubit optimization `n*(S)` over `[0, π / 2]²` (`eqn5.26`). -/
def nStarFrob (𝕜 : Type*) [RCLike 𝕜] (lam mu S : ℝ) : ℝ :=
  sInf { frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
    ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ | (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧
      φB ∈ Set.Icc 0 (Real.pi / 2) ∧ ρ.IsDensityMatrix ∧
      RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) }
theorem nStarFrob_def (𝕜 : Type*) [RCLike 𝕜] (lam mu S : ℝ) : nStarFrob 𝕜 lam mu S =
    sInf { frobPinchingObj lam mu ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ | (φA) (φB) (ρ) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧
        φB ∈ Set.Icc 0 (Real.pi / 2) ∧ ρ.IsDensityMatrix ∧
        RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) } := by rfl
/-- Schur-complement epigraph block matrix `[[t, vec(X)ᴴ], [vec(X), 1]]` (`eqn5.28`–`eqn5.30`). -/
def frobEpigraphBlock {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [DecidableEq n] (t : ℝ)
    (X : Matrix m n 𝕜) : Matrix (Unit ⊕ (m × n)) (Unit ⊕ (m × n)) 𝕜 :=
  Matrix.fromBlocks (.of fun _ _ ↦ (t : 𝕜)) (.of fun _ p ↦ star (X p.1 p.2))
    (.of fun p _ ↦ X p.1 p.2) 1
theorem frobEpigraphBlock_def {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [DecidableEq n] (t : ℝ)
    (X : Matrix m n 𝕜) : frobEpigraphBlock t X = Matrix.fromBlocks (.of fun _ _ ↦ (t : 𝕜))
      (.of fun _ p ↦ star (X p.1 p.2)) (.of fun p _ ↦ X p.1 p.2) 1 := by rfl
section RectangularFrobenius
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
/-- **Frobenius Schur-complement epigraph (`eqn5.28`–`eqn5.29`)**: `‖X‖_F² ≤ t` iff PSD. -/
theorem frobenius_norm_sq_le_iff_posSemidef_fromBlocks [DecidableEq m] [DecidableEq n]
    (X : Matrix m n 𝕜) (t : ℝ) : ‖X‖ ^ 2 ≤ t ↔
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ (t : 𝕜))
        (Matrix.of fun (_ : Unit) (p : m × n) ↦ star (X p.1 p.2))
        (Matrix.of fun (p : m × n) (_ : Unit) ↦ X p.1 p.2)
        (1 : Matrix (m × n) (m × n) 𝕜)).PosSemidef := by
  let A : Matrix Unit Unit 𝕜 := Matrix.of fun _ _ ↦ (t : 𝕜)
  let B : Matrix Unit (m × n) 𝕜 := Matrix.of fun _ p ↦ star (X p.1 p.2)
  have hBh : Bᴴ = .of fun p _ ↦ X p.1 p.2 := by ext p _; simp [B, Matrix.conjTranspose_apply]
  have hnorm : ‖X‖ ^ 2 = ∑ p : m × n, ‖X p.1 p.2‖ ^ 2 := by
    rw [show ‖X‖ ^ 2 = RCLike.re ⟪X, X⟫_𝕜 by
      simp [Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self],
      Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hdiff : A - B * Bᴴ = Matrix.diagonal (fun _ : Unit ↦ ((t - ‖X‖ ^ 2 : ℝ) : 𝕜)) := by
    ext ⟨⟩ ⟨⟩; simp only [A, B, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.diagonal_apply_eq, star_star, RCLike.ofReal_sub, hnorm,
      RCLike.ofReal_sum]; exact congrArg ((t : 𝕜) - ·) (Finset.sum_congr rfl fun p _ ↦ by
        rw [RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow])
  have : Invertible (1 : Matrix (m × n) (m × n) 𝕜) := ⟨1, Matrix.mul_one 1, Matrix.one_mul 1⟩
  rw [← hBh, Matrix.PosDef.one.fromBlocks₂₂ A B, inv_one, Matrix.mul_one, hdiff,
    Matrix.posSemidef_diagonal_iff, Unique.forall_iff, RCLike.ofReal_nonneg, sub_nonneg]
/-- Cauchy–Schwarz upper bound `Re ⟪Y, A⟫_F ≤ ‖Y‖_F * ‖A‖_F` (`eqn5.75n`). -/
theorem frobenius_re_inner_le_mul_norm (Y A : Matrix m n 𝕜) : RCLike.re ⟪Y, A⟫_𝕜 ≤ ‖Y‖ * ‖A‖ :=
  (RCLike.re_le_norm ⟪Y, A⟫_𝕜).trans (norm_inner_le_norm Y A)
/-- Attainment of the dual Frobenius supremum at `‖A‖⁻¹ • A` (or `0` when `A = 0`). -/
theorem isGreatest_frobenius_dual_norm (A : Matrix m n 𝕜) :
    IsGreatest { RCLike.re ⟪Y, A⟫_𝕜 | (Y) (_ : ‖Y‖ ≤ 1) } ‖A‖ := by
  refine ⟨?_, fun _ ⟨Y, hY, h⟩ ↦ h ▸ (frobenius_re_inner_le_mul_norm Y A).trans
    (by simpa using mul_le_mul_of_nonneg_right hY (norm_nonneg A))⟩
  rcases eq_or_ne A 0 with rfl | hA
  · exact ⟨0, by simp, by simp⟩
  · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    refine ⟨(‖A‖⁻¹ : ℝ) • A, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'], ?_⟩
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.frobenius_inner_smul_left,
      RCLike.conj_ofReal, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      ← Matrix.frobenius_norm_sq_eq_re_trace_conjTranspose_mul_self, sq, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
/-- **Theorem 4 (Self-duality of the Frobenius norm, `eqn5.74n`–`eqn5.96`)**. -/
theorem theorem4_frobenius_dual_norm (A : Matrix m n 𝕜) :
    sSup { RCLike.re ⟪Y, A⟫_𝕜 | (Y) (_ : ‖Y‖ ≤ 1) } = ‖A‖ :=
  (isGreatest_frobenius_dual_norm A).csSup_eq
end RectangularFrobenius
/-- **Repaired Frobenius Schur-complement SDP (`eqn5.30`)** over `[0, π / 2]²`. -/
theorem nStarFrob_eq_sdp {𝕜 : Type*} [RCLike 𝕜] {lam mu : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hmu : 0 ≤ mu) (S : ℝ) :
    let Δ0 (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
      ρ - pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]) ρ
    let Δ1 (φA : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :=
      ρ - pinchingChannel (bipartitePinchingProj ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]) ρ
    let sdpSet : Set ℝ := { lam * t0 + (1 - lam) * t1 + (mu / 2) * t2 |
      (φA) (φB) (ρ) (t0) (t1) (t2) (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧
        φB ∈ Set.Icc 0 (Real.pi / 2) ∧ ρ.IsDensityMatrix ∧
        RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S ∧
        (frobEpigraphBlock t0 (Δ0 ρ)).PosSemidef ∧ (frobEpigraphBlock t1 (Δ1 φA ρ)).PosSemidef ∧
        (frobEpigraphBlock t2 ρ).PosSemidef) }
    nStarFrob 𝕜 lam mu S = sInf sdpSet ∧
      nStarFrob 𝕜 lam mu S = -sSup ((fun x : ℝ ↦ -x) '' sdpSet) := by
  have hself (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) :
      (frobEpigraphBlock (‖X‖ ^ 2) X).PosSemidef := by
    rw [frobEpigraphBlock_def, ← frobenius_norm_sq_le_iff_posSemidef_fromBlocks]
  intro Δ0 Δ1 sdpSet; rw [nStarFrob_def]; refine sInf_eq_sdp_and_neg_sSup ?_ ?_ ?_
  · rintro _ ⟨φA, φB, ρ, t0, t1, t2, ⟨_, _, _, _, hp0, hp1, hp2⟩, rfl⟩
    rw [frobEpigraphBlock_def, ← frobenius_norm_sq_le_iff_posSemidef_fromBlocks] at hp0 hp1 hp2
    nlinarith [sq_nonneg ‖Δ0 ρ‖, sq_nonneg ‖Δ1 φA ρ‖, sq_nonneg ‖ρ‖]
  · rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
    exact ⟨φA, φB, ρ, _, _, _, ⟨hA, hB, hρ, hS', hself _, hself _, hself _⟩, rfl⟩
  · rintro _ ⟨φA, φB, ρ, t0, t1, t2, ⟨hA, hB, hρ, hS', hp0, hp1, hp2⟩, rfl⟩
    rw [frobEpigraphBlock_def, ← frobenius_norm_sq_le_iff_posSemidef_fromBlocks] at hp0 hp1 hp2
    refine ⟨_, ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩, ?_⟩; rw [frobPinchingObj_def]; nlinarith
end FrobeniusAndSDP
end Papers.arxiv_2508_12938
end
