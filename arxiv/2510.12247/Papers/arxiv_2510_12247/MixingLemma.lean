module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi
   Zhao, "Efficient Preparation of Quantum States via Randomized Truncation", arXiv:2510.12247,
   https://arxiv.org/abs/2510.12247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2510_12247.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-Level Mixing Lemma, Pure-State Trace Distance, and Matrix Hölder Bound

This module formalizes:
* Rank-1 outer product and positive-semidefinite trace-norm identities (`traceNorm_outerProduct`,
  `traceNorm_pureState`, `traceNorm_sum_nonneg_pureState`).
* The exact trace-norm distance between pure states and the conventional deterministic truncation
  error bound (`main.tex`, L237–238; `arXiv:2510.12247`).
* Lemma 1 / Appendix A (`lem:mix`, `eq:assumptions`, `eq:rho_def`, `eq:trace_bound`, L272–282 and
  L402–476): the state-level mixing lemma `‖ρ_mix - ρ‖₁ ≤ a² + 2b`.
* The matrix Hölder inequality `‖Tr(A O)‖ ≤ ‖A‖₁ ‖O‖` used for observable measurement accuracy
  (L311–313).

## Main results

* `traceNorm_outerProduct`: `‖|u⟩⟨v|‖₁ = ‖u‖ ‖v‖`.
* `traceNorm_pureState_sub_pureState`: `‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = 2 √(1 - |⟨ψ|φ⟩|²)`.
* `cutoff_traceNorm_eq`, `cutoff_unnorm_traceNorm_le`: deterministic truncation error bounds.
* `state_mixing_traceNorm_le`: Lemma 1 (`lem:mix`), `‖ρ_mix - ρ‖₁ ≤ a² + 2b`.
* `norm_trace_mul_le_traceNorm_mul_opNorm`: `‖Tr(A O)‖ ≤ ‖A‖₁ ‖O‖`.
-/

public section

namespace Papers.arxiv_2510_12247

open Finset Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Trace-norm identities for positive semidefinite and rank-1 matrices -/

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_of_posSemidef {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    H.traceNorm = H.trace.re := by
  have hsqrt : CFC.sqrt (Hᴴ * H) = H := by
    apply CFC.sqrt_unique _ hH.nonneg
    rw [hH.isHermitian.eq]
  change (CFC.sqrt (Hᴴ * H)).trace.re = H.trace.re
  rw [hsqrt]

/-- Trace norm of a rank-1 outer product: `‖|u⟩⟨v|‖₁ = ‖u‖ · ‖v‖` (Appendix A, L454). -/
theorem traceNorm_outerProduct (u v : EuclideanSpace ℂ ι) :
    (outerProduct u v).traceNorm = ‖u‖ * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let H : Matrix ι ι ℂ := (‖u‖ / ‖v‖) • pureState v
    have hH_psd : H.PosSemidef :=
      (posSemidef_pureState v).smul (div_nonneg (norm_nonneg u) hv_pos.le)
    have hH_sq : H * H = (outerProduct u v)ᴴ * outerProduct u v := by
      rw [outerProduct_conjTranspose_mul_self]
      dsimp only [H]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← outerProduct_self,
        outerProduct_mul_outerProduct, outerProduct_self, inner_self_eq_norm_sq_to_K]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc]
      congr 1
      have hsq : ((‖u‖ / ‖v‖ : ℝ) : ℂ) * ((‖u‖ / ‖v‖ : ℝ) : ℂ) * ((‖v‖ : ℂ) ^ 2) =
          ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1
        field_simp [hv_pos.ne']
      simpa [← sq] using hsq
    have hsqrt : CFC.sqrt ((outerProduct u v)ᴴ * outerProduct u v) = H :=
      CFC.sqrt_unique hH_sq hH_psd.nonneg
    change (CFC.sqrt ((outerProduct u v)ᴴ * outerProduct u v)).trace.re = ‖u‖ * ‖v‖
    rw [hsqrt]
    dsimp only [H]
    rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, trace_pureState, Complex.ofReal_re]
    field_simp [hv_pos.ne']

/-- Trace norm of a pure-state projector: `‖|ψ⟩⟨ψ|‖₁ = ‖ψ‖²`. -/
theorem traceNorm_pureState (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ).traceNorm = ‖ψ‖ ^ 2 := by
  rw [traceNorm_of_posSemidef (posSemidef_pureState ψ), trace_pureState, Complex.ofReal_re]

/-- Subadditivity of the trace norm over finite sums. -/
theorem traceNorm_finset_sum_le {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    (∑ m ∈ s, f m).traceNorm ≤ ∑ m ∈ s, (f m).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- Exact trace norm of a nonnegative combination of pure states:
`‖∑ m ∈ s, p_m |v_m⟩⟨v_m|‖₁ = ∑ m ∈ s, p_m ‖v_m‖²` (Appendix A, Eq. `eq:quad_term`). -/
theorem traceNorm_sum_nonneg_pureState {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (v : κ → EuclideanSpace ℂ ι) (hp : ∀ m ∈ s, 0 ≤ p m) :
    (∑ m ∈ s, p m • pureState (v m)).traceNorm = ∑ m ∈ s, p m * ‖v m‖ ^ 2 := by
  have hpsd : (∑ m ∈ s, p m • pureState (v m)).PosSemidef :=
    Matrix.posSemidef_sum s fun m hm ↦ (posSemidef_pureState (v m)).smul (hp m hm)
  rw [traceNorm_of_posSemidef hpsd, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, trace_pureState, Complex.ofReal_re]

/-! ### Pure-state trace-norm distance and deterministic truncation error (L237–238) -/

/-- Exact trace-norm distance between two unit pure states:
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = 2 √(1 - |⟨ψ|φ⟩|²)` (L238). -/
theorem traceNorm_pureState_sub_pureState (ψ φ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (pureState ψ - pureState φ).traceNorm = 2 * Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  set z : ℂ := inner ℂ ψ φ
  have hz_le : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have h1_sub : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set s : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1_sub
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]
    simp
  have hφφ : inner ℂ φ φ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ]
    simp
  have hφψ_inner : inner ℂ φ ψ = star z := by
    rw [← inner_conj_symm φ ψ]
    rfl
  let w : EuclideanSpace ℂ ι := φ - z • ψ
  have hψw : inner ℂ ψ w = 0 := by
    dsimp only [w]
    rw [inner_sub_right, inner_smul_right, hψψ, mul_one]
    exact sub_self z
  have hw_norm_sq : ‖w‖ ^ 2 = s ^ 2 := by
    have hz_conj : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hinner : inner ℂ w w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      calc
        inner ℂ w w = inner ℂ (φ - z • ψ) (φ - z • ψ) := rfl
        _ = inner ℂ φ φ - z * inner ℂ φ ψ - (star z) * inner ℂ ψ φ +
              (star z) * z * inner ℂ ψ ψ := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
              inner_smul_right, inner_smul_right, inner_smul_left]
            change inner ℂ φ φ - z * inner ℂ φ ψ -
              (star z * inner ℂ ψ φ - z * (star z * inner ℂ ψ ψ)) = _
            ring
        _ = 1 - z * star z - star z * z + star z * z * 1 := by
            rw [hφφ, hψψ, hφψ_inner]
        _ = 1 - star z * z := by ring
        _ = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
            rw [hz_conj]
            push_cast
            rfl
    have hre := congrArg Complex.re hinner
    rw [show (inner ℂ w w).re = ‖w‖ ^ 2 from (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm,
      Complex.ofReal_re] at hre
    rw [hre, hs_sq]
  by_cases hs0 : s = 0
  · have hw0 : w = 0 := by
      have : ‖w‖ ^ 2 = 0 := by rw [hw_norm_sq, hs0, zero_pow two_ne_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    have hφ_eq : φ = z • ψ := sub_eq_zero.mp hw0
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [hs0, zero_pow two_ne_zero] at hs_sq
        linarith
      nlinarith [norm_nonneg z]
    rw [hφ_eq, pureState_smul_of_norm_eq_one z hz_norm ψ, sub_self, Matrix.traceNorm_zero, hs0,
      mul_zero]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
    let e₂ : EuclideanSpace ℂ ι := s⁻¹ • w
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hw_norm : ‖w‖ = s := by
        rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq, Real.sqrt_sq hs_pos.le]
      rw [hw_norm, inv_mul_cancel₀ hs_pos.ne']
    have he₂e₂ : inner ℂ e₂ e₂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he₂_norm]
      simp
    have hψe₂ : inner ℂ ψ e₂ = 0 := by
      dsimp only [e₂]
      rw [← Complex.coe_smul, inner_smul_right, hψw, mul_zero]
    have he₂ψ : inner ℂ e₂ ψ = 0 := by
      rw [← inner_conj_symm, hψe₂, map_zero]
    have hφ_decomp : φ = z • ψ + (s : ℂ) • e₂ := by
      have hse₂ : (s : ℂ) • e₂ = w := by
        ext i
        simp only [e₂, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one,
          one_mul]
      rw [hse₂]
      simp [w]
    let Δ : Matrix ι ι ℂ := pureState ψ - pureState φ
    have hΔ_herm : Δᴴ = Δ := by
      dsimp only [Δ]
      rw [conjTranspose_sub, (posSemidef_pureState ψ).isHermitian.eq,
        (posSemidef_pureState φ).isHermitian.eq]
    let H : Matrix ι ι ℂ := s • (pureState ψ + pureState e₂)
    have hH_psd : H.PosSemidef :=
      ((posSemidef_pureState ψ).add (posSemidef_pureState e₂)).smul hs_pos.le
    have hP_sq : (pureState ψ + pureState e₂) * (pureState ψ + pureState e₂) =
        pureState ψ + pureState e₂ := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← outerProduct_self, outerProduct_mul_outerProduct,
        hψψ, he₂e₂, one_smul, hψe₂, he₂ψ, zero_smul, add_zero, zero_add]
    have hΔ_sq : Δ * Δ = (s ^ 2 : ℝ) • (pureState ψ + pureState e₂) := by
      have hφ_outer : pureState φ =
          ((‖z‖ ^ 2 : ℝ) : ℂ) • pureState ψ + (z * (s : ℂ)) • outerProduct ψ e₂ +
            ((s : ℂ) * star z) • outerProduct e₂ ψ + ((s ^ 2 : ℝ) : ℂ) • pureState e₂ := by
        rw [← outerProduct_self, hφ_decomp, outerProduct_add_left, outerProduct_add_right,
          outerProduct_add_right, outerProduct_smul_left, outerProduct_smul_right,
          outerProduct_smul_left, outerProduct_smul_right, outerProduct_smul_left,
          outerProduct_smul_right, outerProduct_smul_left, outerProduct_smul_right,
          outerProduct_self, outerProduct_self, smul_smul, smul_smul, smul_smul, smul_smul]
        have hz_mul : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hs_star : star (s : ℂ) = (s : ℂ) := by simp
        rw [hz_mul, hs_star, show (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) by push_cast; ring]
        abel
      have hψφ : pureState ψ * pureState φ =
          ((‖z‖ ^ 2 : ℝ) : ℂ) • pureState ψ + (z * (s : ℂ)) • outerProduct ψ e₂ := by
        rw [hφ_outer, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
        simp only [← outerProduct_self, outerProduct_mul_outerProduct, hψψ, one_smul, hψe₂,
          zero_smul, smul_zero, add_zero]
      have hφψ : pureState φ * pureState ψ =
          ((‖z‖ ^ 2 : ℝ) : ℂ) • pureState ψ + ((s : ℂ) * star z) • outerProduct e₂ ψ := by
        rw [hφ_outer, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
        simp only [← outerProduct_self, outerProduct_mul_outerProduct, hψψ, one_smul, he₂ψ,
          zero_smul, smul_zero, add_zero]
      have hΔ_expand : Δ * Δ = pureState ψ - pureState ψ * pureState φ -
          pureState φ * pureState ψ + pureState φ := by
        dsimp only [Δ]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, pureState_mul_self_of_norm_eq_one ψ hψ,
          pureState_mul_self_of_norm_eq_one φ hφ]
        abel
      rw [hΔ_expand, hψφ, hφψ, hφ_outer]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul]
      have hs_sq_c : ((s ^ 2 : ℝ) : ℂ) = 1 - ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [hs_sq]
        push_cast
        rfl
      rw [hs_sq_c]
      ring
    have hH_sq : H * H = Δᴴ * Δ := by
      rw [hΔ_herm, hΔ_sq]
      dsimp only [H]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP_sq, ← sq]
    have hsqrt : CFC.sqrt (Δᴴ * Δ) = H := CFC.sqrt_unique hH_sq hH_psd.nonneg
    change (CFC.sqrt (Δᴴ * Δ)).trace.re = 2 * s
    rw [hsqrt]
    dsimp only [H]
    rw [Matrix.trace_smul, Matrix.trace_add, trace_pureState, trace_pureState, hψ, he₂_norm,
      one_pow, Complex.ofReal_one, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.one_re]
    ring

/-- Overlap between the target pure state `|ψ⟩` and the normalized deterministically truncated
state `|ψ̃_A⟩`: `|⟨ψ|ψ̃_A⟩|² = ∑ i ∈ A, ‖α_i‖²` (L238). -/
theorem cutoff_overlap_sq (α : ι → ℂ) {A : Finset ι} (hA : largeComponent α A ≠ 0) :
    ‖inner ℂ (stateOfAmps α) (truncatedPureState α A)‖ ^ 2 = ∑ i ∈ A, ‖α i‖ ^ 2 := by
  have hinner : inner ℂ (stateOfAmps α) (largeComponent α A) =
      ((‖largeComponent α A‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, norm_sq_largeComponent,
      Complex.ofReal_sum]
    calc
      ∑ i, (largeComponent α A).ofLp i * star ((stateOfAmps α).ofLp i)
          = ∑ i, if i ∈ A then ((‖α i‖ ^ 2 : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [stateOfAmps_apply, largeComponent_apply]
            split_ifs
            · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · simp
      _ = ∑ i ∈ A, ((‖α i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hnorm_pos : 0 < ‖largeComponent α A‖ := norm_pos_iff.mpr hA
  rw [truncatedPureState_eq_smul, ← Complex.coe_smul, inner_smul_right, hinner, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), abs_of_nonneg (sq_nonneg _), mul_pow, inv_pow,
    show (‖largeComponent α A‖ ^ 2) ^ 2 = ‖largeComponent α A‖ ^ 2 * ‖largeComponent α A‖ ^ 2
      by ring,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_mul, norm_sq_largeComponent]

/-- Exact trace-norm error of normalized deterministic truncation:
`‖|ψ⟩⟨ψ| - |ψ̃_A⟩⟨ψ̃_A|‖₁ = 2 ε = 2 √(∑ j ∈ B, ‖α_j‖²)` (L237–238). -/
theorem cutoff_traceNorm_eq (α : ι → ℂ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps α‖ = 1) (hA : largeComponent α A ≠ 0) :
    (pureState (stateOfAmps α) - pureState (truncatedPureState α A)).traceNorm =
      2 * tailL2 α B := by
  rw [traceNorm_pureState_sub_pureState _ _ hψ (norm_truncatedPureState α A hA),
    cutoff_overlap_sq α hA, ← norm_sq_largeComponent,
    norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ, sub_sub_cancel, tailL2_eq_sqrt]

/-- Trace-norm error of unnormalized deterministic truncation:
`‖|ψ⟩⟨ψ| - |ψ_A⟩⟨ψ_A|‖₁ ≤ 2 ε` (L237). -/
theorem cutoff_unnorm_traceNorm_le (α : ι → ℂ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) :
    (pureState (stateOfAmps α) - pureState (largeComponent α A)).traceNorm ≤ 2 * tailL2 α B := by
  set ψ := stateOfAmps α
  set ψA := largeComponent α A
  set ψB := largeComponent α B
  have hsplit : ψ = ψA + ψB := stateOfAmps_eq_largeComponent_add α hdisj hunion
  have hdiff : pureState ψ - pureState ψA = outerProduct ψ ψB + outerProduct ψB ψA := by
    rw [← outerProduct_self ψ, ← outerProduct_self ψA]
    conv_lhs => rw [hsplit]
    rw [outerProduct_add_right, outerProduct_add_left, ← hsplit]
    abel
  have hψB_norm : ‖ψB‖ = tailL2 α B := by
    have hsq : ‖ψB‖ ^ 2 = tailL2Sq α B := by
      rw [norm_sq_largeComponent, tailL2Sq_eq_sum]
    rw [tailL2_eq_sqrt, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hψA_le : ‖ψA‖ ≤ 1 := by
    have hsq : ‖ψA‖ ^ 2 ≤ 1 := by
      rw [norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ]
      linarith [tailL2Sq_nonneg α B]
    nlinarith [norm_nonneg ψA]
  calc
    (pureState ψ - pureState ψA).traceNorm
        = (outerProduct ψ ψB + outerProduct ψB ψA).traceNorm := by rw [hdiff]
    _ ≤ (outerProduct ψ ψB).traceNorm + (outerProduct ψB ψA).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = ‖ψ‖ * ‖ψB‖ + ‖ψB‖ * ‖ψA‖ := by rw [traceNorm_outerProduct, traceNorm_outerProduct]
    _ = tailL2 α B + tailL2 α B * ‖ψA‖ := by rw [hψ, one_mul, hψB_norm]
    _ ≤ tailL2 α B + tailL2 α B * 1 := by
        gcongr
        exact tailL2_nonneg α B
    _ = 2 * tailL2 α B := by ring

/-! ### Lemma 1: State-Level Mixing Lemma (L272–282 & Appendix A, L402–476) -/

omit [Fintype ι] [DecidableEq ι] in
/-- Exact decomposition of `ρ_mix - ρ` in terms of individual deviations `δ_m = |ψ_m⟩ - |ψ⟩` and
their weighted average `Δ = ∑_m p_m δ_m` (Appendix A, Eq. `eq:rho_diff`). -/
theorem mixedDensityMatrix_sub_pureState {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (ψ : EuclideanSpace ℂ ι) (ψm : κ → EuclideanSpace ℂ ι) (hp_sum : ∑ m ∈ s, p m = 1) :
    let δ : κ → EuclideanSpace ℂ ι := fun m ↦ ψm m - ψ
    let Δ : EuclideanSpace ℂ ι := ∑ m ∈ s, p m • δ m
    mixedDensityMatrix s p ψm - pureState ψ =
      outerProduct ψ Δ + outerProduct Δ ψ + ∑ m ∈ s, p m • pureState (δ m) := by
  intro δ Δ
  have hterm (m : κ) :
      pureState (ψm m) =
        pureState ψ + outerProduct ψ (δ m) + outerProduct (δ m) ψ + pureState (δ m) := by
    have hψm : ψm m = ψ + δ m := (add_sub_cancel ψ (ψm m)).symm
    rw [← outerProduct_self (ψm m), hψm, outerProduct_add_left, outerProduct_add_right,
      outerProduct_add_right, outerProduct_self, outerProduct_self]
    abel
  have hsum : mixedDensityMatrix s p ψm =
      (∑ m ∈ s, p m • pureState ψ) +
        (∑ m ∈ s, p m • outerProduct ψ (δ m)) +
        (∑ m ∈ s, p m • outerProduct (δ m) ψ) +
        (∑ m ∈ s, p m • pureState (δ m)) := by
    rw [mixedDensityMatrix_eq_sum]
    simp_rw [hterm, smul_add, Finset.sum_add_distrib]
  have hρ : ∑ m ∈ s, p m • pureState ψ = pureState ψ := by
    rw [← Finset.sum_smul, hp_sum, one_smul]
  have hleft : ∑ m ∈ s, p m • outerProduct ψ (δ m) = outerProduct ψ Δ := by
    rw [outerProduct_sum_right]
    refine Finset.sum_congr rfl fun m _ ↦ (outerProduct_real_smul_right (p m) ψ (δ m)).symm
  have hright : ∑ m ∈ s, p m • outerProduct (δ m) ψ = outerProduct Δ ψ := by
    rw [outerProduct_sum_left]
    refine Finset.sum_congr rfl fun m _ ↦ (outerProduct_real_smul_left (p m) (δ m) ψ).symm
  rw [hsum, hρ, hleft, hright]
  abel

/-- **Lemma 1 (State-Level Mixing Lemma)** (`lem:mix`, L272–282; Appendix A, `eq:assumptions`,
`eq:rho_def`, `eq:trace_bound`, L402–476): if `|ψ⟩` is a unit target state and `{|ψ_m⟩}` with
weights `p_m ≥ 0`, `∑_m p_m = 1` satisfies `‖|ψ_m⟩ - |ψ⟩‖ ≤ a` for all `m` and
`‖∑_m p_m |ψ_m⟩ - |ψ⟩‖ ≤ b`, then `‖ρ_mix - ρ‖₁ ≤ a² + 2b`. -/
theorem state_mixing_traceNorm_le {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (ψ : EuclideanSpace ℂ ι) (ψm : κ → EuclideanSpace ℂ ι) {a b : ℝ}
    (hψ : ‖ψ‖ = 1) (hp_nonneg : ∀ m ∈ s, 0 ≤ p m) (hp_sum : ∑ m ∈ s, p m = 1)
    (ha : ∀ m ∈ s, ‖ψm m - ψ‖ ≤ a)
    (hb : ‖(∑ m ∈ s, p m • ψm m) - ψ‖ ≤ b) :
    (mixedDensityMatrix s p ψm - pureState ψ).traceNorm ≤ a ^ 2 + 2 * b := by
  let δ : κ → EuclideanSpace ℂ ι := fun m ↦ ψm m - ψ
  let Δ : EuclideanSpace ℂ ι := ∑ m ∈ s, p m • δ m
  have hΔ_eq : Δ = (∑ m ∈ s, p m • ψm m) - ψ := by
    dsimp only [Δ, δ]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul]
  have hΔ_norm : ‖Δ‖ ≤ b := hΔ_eq ▸ hb
  have hdecomp : mixedDensityMatrix s p ψm - pureState ψ =
      (outerProduct ψ Δ + outerProduct Δ ψ) + ∑ m ∈ s, p m • pureState (δ m) :=
    mixedDensityMatrix_sub_pureState s p ψ ψm hp_sum
  have hX : (outerProduct ψ Δ + outerProduct Δ ψ).traceNorm ≤ 2 * b := by
    calc
      (outerProduct ψ Δ + outerProduct Δ ψ).traceNorm
          ≤ (outerProduct ψ Δ).traceNorm + (outerProduct Δ ψ).traceNorm :=
            Matrix.traceNorm_add_le _ _
      _ = ‖ψ‖ * ‖Δ‖ + ‖Δ‖ * ‖ψ‖ := by rw [traceNorm_outerProduct, traceNorm_outerProduct]
      _ = 2 * ‖Δ‖ := by rw [hψ]; ring
      _ ≤ 2 * b := by linarith
  have hQ : (∑ m ∈ s, p m • pureState (δ m)).traceNorm ≤ a ^ 2 := by
    rw [traceNorm_sum_nonneg_pureState s p δ hp_nonneg]
    calc
      ∑ m ∈ s, p m * ‖δ m‖ ^ 2
          ≤ ∑ m ∈ s, p m * a ^ 2 := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hsq : ‖δ m‖ ^ 2 ≤ a ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (δ m), ha m hm]) (ha m hm)
            exact mul_le_mul_of_nonneg_left hsq (hp_nonneg m hm)
      _ = (∑ m ∈ s, p m) * a ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = a ^ 2 := by rw [hp_sum, one_mul]
  calc
    (mixedDensityMatrix s p ψm - pureState ψ).traceNorm
        ≤ (outerProduct ψ Δ + outerProduct Δ ψ).traceNorm +
            (∑ m ∈ s, p m • pureState (δ m)).traceNorm := by
          rw [hdecomp]
          exact Matrix.traceNorm_add_le _ _
    _ ≤ 2 * b + a ^ 2 := add_le_add hX hQ
    _ = a ^ 2 + 2 * b := add_comm _ _

/-- Equivalent formulation of Lemma 1 in terms of `Cslib.Quantum.traceDistance` (which includes
the factor `1 / 2`). -/
theorem state_mixing_traceDistance_le {κ : Type*} (s : Finset κ) (p : κ → ℝ)
    (ψ : EuclideanSpace ℂ ι) (ψm : κ → EuclideanSpace ℂ ι) {a b : ℝ}
    (hψ : ‖ψ‖ = 1) (hp_nonneg : ∀ m ∈ s, 0 ≤ p m) (hp_sum : ∑ m ∈ s, p m = 1)
    (ha : ∀ m ∈ s, ‖ψm m - ψ‖ ≤ a)
    (hb : ‖(∑ m ∈ s, p m • ψm m) - ψ‖ ≤ b) :
    traceDistance (mixedDensityMatrix s p ψm) (pureState ψ) ≤ (a ^ 2 + 2 * b) / 2 := by
  rw [traceDistance]
  exact div_le_div_of_nonneg_right
    (state_mixing_traceNorm_le s p ψ ψm hψ hp_nonneg hp_sum ha hb) (by norm_num)

/-! ### Matrix Hölder inequality for observable expectation values (L311–313) -/

private theorem unitary_toEuclideanCLM_norm_eq {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U x‖ = ‖x‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU x

/-- **Matrix Hölder inequality**: `‖Tr(A O)‖ ≤ ‖A‖₁ · ‖O‖` for arbitrary finite complex matrices
`A, O`, where `‖O‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖` is the `ℓ²` operator norm. -/
theorem norm_trace_mul_le_traceNorm_mul_opNorm (A O : Matrix ι ι ℂ) :
    ‖(A * O).trace‖ ≤ A.traceNorm * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := by
  obtain ⟨U, hU, hAU⟩ := A.exists_unitary_polar
  let H : Matrix ι ι ℂ := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  let V : Matrix ι ι ℂ := (hH_herm.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : V ∈ unitaryGroup ι ℂ := hH_herm.eigenvectorUnitary.2
  have hV_star : Vᴴ ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hV
  let e : ι → ℝ := hH_herm.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ e)
  have hH_spec : H = V * D * Vᴴ := by
    have h := hH_herm.spectral_theorem
    simpa only [V, D, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let M : Matrix ι ι ℂ := Vᴴ * O * U * V
  have htr : (A * O).trace = ∑ i, (e i : ℂ) * M i i := by
    calc
      (A * O).trace = (U * H * O).trace := by rw [hAU]
      _ = (H * (O * U)).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_assoc]
      _ = (V * D * Vᴴ * (O * U)).trace := by rw [hH_spec]
      _ = (D * M).trace := by
            have h1 : (V * D * Vᴴ * (O * U)).trace = (D * (Vᴴ * (O * U) * V)).trace := by
              calc
                (V * D * Vᴴ * (O * U)).trace
                    = (V * (D * Vᴴ * (O * U))).trace := by simp only [Matrix.mul_assoc]
                _ = (D * Vᴴ * (O * U) * V).trace := Matrix.trace_mul_comm V _
                _ = (D * (Vᴴ * (O * U) * V)).trace := by simp only [Matrix.mul_assoc]
            rw [h1]
            congr 1
            simp only [M, Matrix.mul_assoc]
      _ = ∑ i, (e i : ℂ) * M i i := by
            simp only [D, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
              Function.comp_apply]
            rfl
  have hM_diag (i : ι) : ‖M i i‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := by
    have hinner : M i i = inner ℂ (ket i) (Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.ofLp_toEuclideanCLM]
      calc
        M i i = ∑ x, (if x = i then M x i else 0) := by simp
        _ = ∑ x, (M *ᵥ (ket i).ofLp) x * star ((ket i).ofLp x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hmv : (M *ᵥ (ket i).ofLp) x = M x i := by
              simp [Matrix.mulVec, dotProduct, ket_apply]
            rw [hmv, ket_apply]
            split_ifs <;> simp
    have hM_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := by
      have hcomp : Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i) =
          Matrix.toEuclideanCLM (𝕜 := ℂ) Vᴴ
            (Matrix.toEuclideanCLM (𝕜 := ℂ) O
              (Matrix.toEuclideanCLM (𝕜 := ℂ) U
                (Matrix.toEuclideanCLM (𝕜 := ℂ) V (ket i)))) := by
        simp only [M, map_mul, mul_apply_eq_comp]
      rw [hcomp, unitary_toEuclideanCLM_norm_eq hV_star]
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O
            (Matrix.toEuclideanCLM (𝕜 := ℂ) U
              (Matrix.toEuclideanCLM (𝕜 := ℂ) V (ket i)))‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U
                (Matrix.toEuclideanCLM (𝕜 := ℂ) V (ket i))‖ :=
              (Matrix.toEuclideanCLM (𝕜 := ℂ) O).le_opNorm _
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ * ‖ket i‖ := by
              rw [unitary_toEuclideanCLM_norm_eq hU, unitary_toEuclideanCLM_norm_eq hV]
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := by rw [norm_ket, mul_one]
    calc
      ‖M i i‖ = ‖inner ℂ (ket i) (Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i))‖ := by rw [hinner]
      _ ≤ ‖ket i‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)‖ := norm_inner_le_norm _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M (ket i)‖ := by rw [norm_ket, one_mul]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := hM_norm
  have hsum_e : ∑ i, e i = A.traceNorm := by
    have htrH : H.traceNorm = ∑ i, |e i| := hH_herm.traceNorm_eq_sum_abs_eigenvalues
    rw [traceNorm_of_posSemidef hH_psd] at htrH
    have he_nonneg : ∀ i, 0 ≤ e i := hH_psd.eigenvalues_nonneg
    have habs : ∑ i, |e i| = ∑ i, e i :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (he_nonneg i)
    rw [habs] at htrH
    exact htrH.symm
  calc
    ‖(A * O).trace‖ = ‖∑ i, (e i : ℂ) * M i i‖ := by rw [htr]
    _ ≤ ∑ i, ‖(e i : ℂ) * M i i‖ := norm_sum_le _ _
    _ = ∑ i, e i * ‖M i i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hH_psd.eigenvalues_nonneg i)]
    _ ≤ ∑ i, e i * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hM_diag i) (hH_psd.eigenvalues_nonneg i)
    _ = (∑ i, e i) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := (Finset.sum_mul _ _ _).symm
    _ = A.traceNorm * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ := by rw [hsum_e]

end Papers.arxiv_2510_12247
