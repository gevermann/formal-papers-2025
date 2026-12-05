module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08451.Channels

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact 2-Qubit Depolarizing Trace-Norm Contraction

This auxiliary module proves that on a 2-qubit system (`n = 2`), a single layer of single-qubit
depolarizing noise $\mathcal{N}_\gamma^{\otimes 2}$ contracts the trace norm of every Hermitian
traceless matrix by at least `1 - γ`. This handles the boundary accuracy regime `1 < ε < 2` at
`n = 2` in `Theorem 1.1` without imposing an upper bound `ε ≤ 1`.

## Main results

* `Papers.arxiv_2510_08451.traceNorm_depolLayer_two_le`:
  `(depolLayer γ Δ).traceNorm ≤ (1 - γ) * Δ.traceNorm` for Hermitian traceless `Δ` on 2 qubits.
-/

public section

namespace Papers.arxiv_2510_08451

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-- For a 2-qubit Hermitian traceless matrix `Δ`, the single-layer depolarizing channel
$\mathcal{N}_\gamma^{\otimes 2}$ contracts trace norm by a factor of `1 - γ`. -/
theorem traceNorm_depolLayer_two_le (γ : Set.Icc (0 : ℝ) 1)
    {Δ : Matrix (QubitBasis 2) (QubitBasis 2) ℂ}
    (hH : Δ.IsHermitian) (htr : Δ.trace = 0) :
    (depolLayer (γ : ℝ) Δ).traceNorm ≤ (1 - (γ : ℝ)) * Δ.traceNorm := by
  let e : QubitBasis 2 ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hdecomp : depolLayer (γ : ℝ) Δ =
      (((1 - (γ : ℝ)) ^ 2 : ℝ) : ℂ) • Δ +
        (((γ : ℝ) * (1 - (γ : ℝ)) : ℝ) : ℂ) • (depolError 0 Δ + depolError 1 Δ) := by
    have hL : depolLayer (γ : ℝ) Δ = ((2 ^ 2 : ℂ)⁻¹) • ∑ s : PhaselessPauli 2,
        (Δ * s.toMatrix).trace • depolLayer (γ : ℝ) s.toMatrix := by
      conv_lhs => rw [pauli_expansion Δ]
      simp only [map_smul, map_sum]
    have hR : (((1 - (γ : ℝ)) ^ 2 : ℝ) : ℂ) • Δ +
        (((γ : ℝ) * (1 - (γ : ℝ)) : ℝ) : ℂ) • (depolError 0 Δ + depolError 1 Δ) =
        ((2 ^ 2 : ℂ)⁻¹) • ∑ s : PhaselessPauli 2,
          (Δ * s.toMatrix).trace •
            ((((1 - (γ : ℝ)) ^ 2 : ℝ) : ℂ) • s.toMatrix +
              (((γ : ℝ) * (1 - (γ : ℝ)) : ℝ) : ℂ) •
                (depolError 0 s.toMatrix + depolError 1 s.toMatrix)) := by
      conv_lhs => rw [pauli_expansion Δ]
      simp only [map_smul, map_sum, smul_add, Finset.smul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [smul_smul]
      congr 1
      · congr 1; ring
      · congr 1
        · congr 1; ring
        · congr 1; ring
    rw [hL, hR]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [depolLayer_pauliMatrix, depolError_pauliMatrix, depolError_pauliMatrix]
    by_cases hs0 : (0 : Fin 2) ∈ s.support <;> by_cases hs1 : (1 : Fin 2) ∈ s.support
    · have hw : s.weight = 2 := by
        have hsup : s.support = Finset.univ := by
          ext i; fin_cases i <;> simp [hs0, hs1]
        rw [s.weight_eq_card_support, hsup]; rfl
      simp [hs0, hs1, hw, Complex.ofReal_pow]
    · have hw : s.weight = 1 := by
        have hsup : s.support = {0} := by
          ext i; fin_cases i <;> simp [hs0, hs1]
        rw [s.weight_eq_card_support, hsup]; rfl
      simp only [hs0, hs1, hw, pow_one, ite_true, ite_false, zero_add]
      rw [← add_smul]
      congr 2
      push_cast
      ring
    · have hw : s.weight = 1 := by
        have hsup : s.support = {1} := by
          ext i; fin_cases i <;> simp [hs0, hs1]
        rw [s.weight_eq_card_support, hsup]; rfl
      simp only [hs0, hs1, hw, pow_one, ite_true, ite_false, add_zero]
      rw [← add_smul]
      congr 2
      push_cast
      ring
    · have hs_one : s = 1 := by
        rw [← PhaselessPauli.weight_eq_zero_iff, s.weight_eq_card_support, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro i
        fin_cases i
        · exact hs0
        · exact hs1
      subst hs_one
      simp [htr]
  have hmid : (depolError 0 Δ + depolError 1 Δ).traceNorm ≤ Δ.traceNorm := by
    let P : Matrix (Bool × Bool) (QubitBasis 2) ℂ := Matrix.of fun p x ↦ if e x = p then 1 else 0
    have hP : Pᴴ * P = 1 := by
      ext x y
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (e x) (fun p _ hp ↦ by
        simp [P, Matrix.conjTranspose_apply, Ne.symm hp]) (fun h ↦ absurd (mem_univ _) h)]
      simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, ite_true, star_one, one_mul,
        Matrix.one_apply]
      by_cases h : x = y
      · subst h; simp
      · have he : e y ≠ e x := fun hc ↦ h (e.injective hc.symm)
        simp [h, he]
    let M : Matrix (Bool × Bool) (Bool × Bool) ℂ := P * Δ * Pᴴ
    have hM_entry : ∀ p p' : Bool × Bool, M p p' = Δ (e.symm p) (e.symm p') := by
      intro p p'
      simp only [M, Matrix.mul_apply]
      rw [Finset.sum_eq_single (e.symm p')]
      · rw [Finset.sum_eq_single (e.symm p)]
        · simp [P, Matrix.conjTranspose_apply]
        · intro x _ hx
          have hne : e x ≠ p := fun hc ↦ hx (by rw [← hc, Equiv.symm_apply_apply])
          simp [P, hne]
        · intro h; exact absurd (mem_univ _) h
      · intro y _ hy
        have hne : e y ≠ p' := fun hc ↦ hy (by rw [← hc, Equiv.symm_apply_apply])
        simp [P, Matrix.conjTranspose_apply, hne]
      · intro h; exact absurd (mem_univ _) h
    have hM_norm : M.traceNorm = Δ.traceNorm := traceNorm_isometry_conj hP Δ
    let A : Matrix Bool Bool ℂ := partialTraceRight M
    let B : Matrix Bool Bool ℂ := partialTraceLeft M
    have hA_H : A.IsHermitian := by
      ext u v
      simp only [A, partialTraceRight_apply, Matrix.conjTranspose_apply, star_sum, hM_entry]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have := congrFun (congrFun hH.eq (e.symm (u, b))) (e.symm (v, b))
      simpa [Matrix.conjTranspose_apply] using this
    have hB_H : B.IsHermitian := by
      ext u v
      simp only [B, partialTraceLeft_apply, Matrix.conjTranspose_apply, star_sum, hM_entry]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have := congrFun (congrFun hH.eq (e.symm (a, u))) (e.symm (a, v))
      simpa [Matrix.conjTranspose_apply] using this
    have hA_tr : A.trace = 0 := by
      rw [trace_partialTraceRight]
      have htrM : M.trace = Δ.trace := by
        rw [Matrix.trace, Matrix.trace]
        exact Fintype.sum_equiv e.symm _ _ fun p ↦ hM_entry p p
      rw [htrM, htr]
    have hB_tr : B.trace = 0 := by
      rw [trace_partialTraceLeft]
      have htrM : M.trace = Δ.trace := by
        rw [Matrix.trace, Matrix.trace]
        exact Fintype.sum_equiv e.symm _ _ fun p ↦ hM_entry p p
      rw [htrM, htr]
    let S : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      (1 : Matrix Bool Bool ℂ) ⊗ₖ B + A ⊗ₖ (1 : Matrix Bool Bool ℂ)
    have hconj : P * (depolError 0 Δ + depolError 1 Δ) * Pᴴ = ((2 : ℂ)⁻¹) • S := by
      have hentry : ∀ (X : Matrix (QubitBasis 2) (QubitBasis 2) ℂ) (p p' : Bool × Bool),
          (P * X * Pᴴ) p p' = X (e.symm p) (e.symm p') := by
        intro X p p'
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single (e.symm p')]
        · rw [Finset.sum_eq_single (e.symm p)]
          · simp [P, Matrix.conjTranspose_apply]
          · intro x _ hx
            have hne : e x ≠ p := fun hc ↦ hx (by rw [← hc, Equiv.symm_apply_apply])
            simp [P, hne]
          · intro h; exact absurd (mem_univ _) h
        · intro y _ hy
          have hne : e y ≠ p' := fun hc ↦ hy (by rw [← hc, Equiv.symm_apply_apply])
          simp [P, Matrix.conjTranspose_apply, hne]
        · intro h; exact absurd (mem_univ _) h
      ext ⟨a, b⟩ ⟨a', b'⟩
      rw [hentry, Matrix.add_apply, depolError_apply, depolError_apply, Matrix.smul_apply,
        smul_eq_mul]
      simp only [S, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply,
        A, B, partialTraceLeft_apply, partialTraceRight_apply, hM_entry]
      have h0a : e.symm (a, b) 0 = a := rfl
      have h0a' : e.symm (a', b') 0 = a' := rfl
      have h1b : e.symm (a, b) 1 = b := rfl
      have h1b' : e.symm (a', b') 1 = b' := rfl
      have hupd0 : ∀ c : Bool, Function.update (e.symm (a, b)) 0 c = e.symm (c, b) := by
        intro c; funext i; fin_cases i <;> rfl
      have hupd0' : ∀ c : Bool, Function.update (e.symm (a', b')) 0 c = e.symm (c, b') := by
        intro c; funext i; fin_cases i <;> rfl
      have hupd1 : ∀ c : Bool, Function.update (e.symm (a, b)) 1 c = e.symm (a, c) := by
        intro c; funext i; fin_cases i <;> rfl
      have hupd1' : ∀ c : Bool, Function.update (e.symm (a', b')) 1 c = e.symm (a', c) := by
        intro c; funext i; fin_cases i <;> rfl
      rw [h0a, h0a', h1b, h1b']
      simp_rw [hupd0, hupd0', hupd1, hupd1']
      by_cases ha : a = a' <;> by_cases hb : b = b'
      · simp only [ha, hb, ite_true, one_mul]; ring
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    let UA : unitary (Matrix Bool Bool ℂ) := star hA_H.eigenvectorUnitary
    let UB : unitary (Matrix Bool Bool ℂ) := star hB_H.eigenvectorUnitary
    let U : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      (UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ)
    have hU_mem : U ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
      kronecker_mem_unitary UA.2 UB.2
    have hU_left : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU_mem
    have hUA_diag : (UA : Matrix Bool Bool ℂ) * A * (UA : Matrix Bool Bool ℂ)ᴴ =
        diagonal (fun i ↦ (hA_H.eigenvalues i : ℂ)) := by
      have h := hA_H.conjStarAlgAut_star_eigenvectorUnitary
      simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using h
    have hUB_diag : (UB : Matrix Bool Bool ℂ) * B * (UB : Matrix Bool Bool ℂ)ᴴ =
        diagonal (fun i ↦ (hB_H.eigenvalues i : ℂ)) := by
      have h := hB_H.conjStarAlgAut_star_eigenvectorUnitary
      simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using h
    have hUA_one : (UA : Matrix Bool Bool ℂ) * (1 : Matrix Bool Bool ℂ) *
        (UA : Matrix Bool Bool ℂ)ᴴ = 1 := by
      rw [Matrix.mul_one]
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp UA.2
    have hUB_one : (UB : Matrix Bool Bool ℂ) * (1 : Matrix Bool Bool ℂ) *
        (UB : Matrix Bool Bool ℂ)ᴴ = 1 := by
      rw [Matrix.mul_one]
      simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp UB.2
    have hUS : U * S * Uᴴ =
        diagonal (fun p : Bool × Bool ↦
          ((hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2 : ℝ) : ℂ)) := by
      have hUconj : Uᴴ = (UA : Matrix Bool Bool ℂ)ᴴ ⊗ₖ (UB : Matrix Bool Bool ℂ)ᴴ :=
        conjTranspose_kronecker _ _
      have hterm1 :
          U * ((1 : Matrix Bool Bool ℂ) ⊗ₖ B) * Uᴴ =
            (1 : Matrix Bool Bool ℂ) ⊗ₖ diagonal (fun i ↦ (hB_H.eigenvalues i : ℂ)) := by
        rw [hUconj]
        dsimp only [U]
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, hUA_one, hUB_diag]
      have hterm2 :
          U * (A ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Uᴴ =
            diagonal (fun i ↦ (hA_H.eigenvalues i : ℂ)) ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
        rw [hUconj]
        dsimp only [U]
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, hUA_diag, hUB_one]
      have hsplit : U * S * Uᴴ =
          U * ((1 : Matrix Bool Bool ℂ) ⊗ₖ B) * Uᴴ +
            U * (A ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Uᴴ := by
        dsimp only [S]
        rw [Matrix.mul_add, Matrix.add_mul]
      rw [hsplit, hterm1, hterm2]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Complex.ofReal_add]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi hj; simp [add_comm]
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi, hj]
    have hUS_norm : (U * S * Uᴴ).traceNorm =
        ∑ p : Bool × Bool, |hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2| := by
      have hd : (diagonal (fun p : Bool × Bool ↦
          ((hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2 : ℝ) : ℂ))).traceNorm =
          ∑ p : Bool × Bool, |hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2| := by
        unfold Matrix.traceNorm
        let D := diagonal (fun p : Bool × Bool ↦
          ((hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2 : ℝ) : ℂ))
        let Dabs := diagonal (fun p : Bool × Bool ↦
          ((|hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2| : ℝ) : ℂ))
        have hDabs_psd : Dabs.PosSemidef := by
          let R := diagonal (fun p : Bool × Bool ↦
            (Real.sqrt |hA_H.eigenvalues p.1 + hB_H.eigenvalues p.2| : ℂ))
          have hR : Rᴴ * R = Dabs := by
            rw [diagonal_conjTranspose, diagonal_mul_diagonal]
            congr 1; funext p
            rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (abs_nonneg _)]
          exact hR ▸ posSemidef_conjTranspose_mul_self R
        have hsqrt : CFC.sqrt (Dᴴ * D) = Dabs := by
          apply CFC.sqrt_unique _ hDabs_psd.nonneg
          rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1; funext p
          rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, abs_mul_abs_self]
        change (CFC.sqrt (Dᴴ * D)).trace.re = _
        rw [hsqrt, trace_diagonal, Complex.re_sum]
        simp
      rw [hUS, hd]
    have ha_sum : hA_H.eigenvalues false + hA_H.eigenvalues true = 0 := by
      have htrA : A.trace = (hA_H.eigenvalues false : ℂ) + (hA_H.eigenvalues true : ℂ) := by
        have := congrArg Matrix.trace hUA_diag
        rw [trace_mul_cycle,
          show (UA : Matrix Bool Bool ℂ)ᴴ * (UA : Matrix Bool Bool ℂ) = 1 from by
            simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp UA.2,
          Matrix.one_mul, trace_diagonal, Fintype.sum_bool] at this
        exact this.trans (add_comm _ _)
      rw [hA_tr, ← Complex.ofReal_add] at htrA
      exact Complex.ofReal_eq_zero.mp htrA.symm
    have hb_sum : hB_H.eigenvalues false + hB_H.eigenvalues true = 0 := by
      have htrB : B.trace = (hB_H.eigenvalues false : ℂ) + (hB_H.eigenvalues true : ℂ) := by
        have := congrArg Matrix.trace hUB_diag
        rw [trace_mul_cycle,
          show (UB : Matrix Bool Bool ℂ)ᴴ * (UB : Matrix Bool Bool ℂ) = 1 from by
            simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp UB.2,
          Matrix.one_mul, trace_diagonal, Fintype.sum_bool] at this
        exact this.trans (add_comm _ _)
      rw [hB_tr, ← Complex.ofReal_add] at htrB
      exact Complex.ofReal_eq_zero.mp htrB.symm
    set a := hA_H.eigenvalues false
    set b := hB_H.eigenvalues false
    have ha1 : hA_H.eigenvalues true = -a := by linarith
    have hb1 : hB_H.eigenvalues true = -b := by linarith
    have hA_norm : A.traceNorm = 2 * |a| := by
      rw [hA_H.traceNorm_eq_sum_abs_eigenvalues, Fintype.sum_bool, ha1, abs_neg]
      ring
    have hB_norm : B.traceNorm = 2 * |b| := by
      rw [hB_H.traceNorm_eq_sum_abs_eigenvalues, Fintype.sum_bool, hb1, abs_neg]
      ring
    have hS_norm_eq : S.traceNorm = 2 * (|a + b| + |a - b|) := by
      rw [← traceNorm_isometry_conj hU_left S, hUS_norm, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ha1, hb1]
      have h1 : |-a + -b| = |a + b| := by
        rw [show -a + -b = -(a + b) by ring, abs_neg]
      have h2 : |-a + b| = |a - b| := by
        rw [show -a + b = -(a - b) by ring, abs_neg]
      have h3 : |a + -b| = |a - b| := by rw [← sub_eq_add_neg]
      rw [h1, h2, h3]
      ring
    have hmax : |a + b| + |a - b| ≤ 2 * max |a| |b| := by
      have hcases : (a + b ≥ 0 ∨ a + b ≤ 0) ∧ (a - b ≥ 0 ∨ a - b ≤ 0) :=
        ⟨le_total 0 (a + b), le_total 0 (a - b)⟩
      rcases hcases with ⟨h1 | h1, h2 | h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg h2]
        linarith [le_abs_self a, le_max_left |a| |b|]
      · rw [abs_of_nonneg h1, abs_of_nonpos h2]
        linarith [le_abs_self b, le_max_right |a| |b|]
      · rw [abs_of_nonpos h1, abs_of_nonneg h2]
        linarith [neg_le_abs b, le_max_right |a| |b|]
      · rw [abs_of_nonpos h1, abs_of_nonpos h2]
        linarith [neg_le_abs a, le_max_left |a| |b|]
    have hmax_le : 2 * max |a| |b| ≤ Δ.traceNorm := by
      rw [← hM_norm]
      have hAle : A.traceNorm ≤ M.traceNorm := traceNorm_partialTraceRight_le M
      have hBle : B.traceNorm ≤ M.traceNorm := traceNorm_partialTraceLeft_le M
      rw [hA_norm] at hAle
      rw [hB_norm] at hBle
      rcases max_cases |a| |b| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    calc (depolError 0 Δ + depolError 1 Δ).traceNorm
        = (P * (depolError 0 Δ + depolError 1 Δ) * Pᴴ).traceNorm :=
            (traceNorm_isometry_conj hP _).symm
      _ = (((2 : ℂ)⁻¹) • S).traceNorm := by rw [hconj]
      _ = ‖((2 : ℂ)⁻¹)‖ * S.traceNorm := traceNorm_smul _ _
      _ = (1 / 2 : ℝ) * (2 * (|a + b| + |a - b|)) := by rw [hS_norm_eq]; norm_num
      _ = |a + b| + |a - b| := by ring
      _ ≤ 2 * max |a| |b| := hmax
      _ ≤ Δ.traceNorm := hmax_le
  have hγ0 : 0 ≤ (γ : ℝ) := γ.2.1
  have hγ1 : 0 ≤ 1 - (γ : ℝ) := sub_nonneg.mpr γ.2.2
  rw [hdecomp]
  calc ((((1 - (γ : ℝ)) ^ 2 : ℝ) : ℂ) • Δ +
          (((γ : ℝ) * (1 - (γ : ℝ)) : ℝ) : ℂ) • (depolError 0 Δ + depolError 1 Δ)).traceNorm
      ≤ ((((1 - (γ : ℝ)) ^ 2 : ℝ) : ℂ) • Δ).traceNorm +
          ((((γ : ℝ) * (1 - (γ : ℝ)) : ℝ) : ℂ) • (depolError 0 Δ + depolError 1 Δ)).traceNorm :=
        traceNorm_add_le _ _
    _ = (1 - (γ : ℝ)) ^ 2 * Δ.traceNorm +
          (γ : ℝ) * (1 - (γ : ℝ)) * (depolError 0 Δ + depolError 1 Δ).traceNorm := by
        rw [traceNorm_smul, traceNorm_smul,
          Complex.norm_of_nonneg (sq_nonneg _),
          Complex.norm_of_nonneg (mul_nonneg hγ0 hγ1)]
    _ ≤ (1 - (γ : ℝ)) ^ 2 * Δ.traceNorm + (γ : ℝ) * (1 - (γ : ℝ)) * Δ.traceNorm := by
        gcongr
    _ = (1 - (γ : ℝ)) * Δ.traceNorm := by ring

end Papers.arxiv_2510_08451
