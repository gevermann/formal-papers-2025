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
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Papers.arxiv_2503_19126.SystemCharPoly

import PaperLib.Analysis.TotalPositivity.VariationBounding
import PaperLib.Probability.PointProcess.DeterminantalPointProcess.LEnsemble
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nonnegative Spectrum and Pseudoinverse Sign Consistency (arXiv:2503.19126)

Formalization of the nonnegative spectrum theorem for sign-consistent controllable discrete-time
linear time-invariant (LTI) systems, Moore–Penrose pseudoinverse sign-consistency preservation, and
asymptotic decay of linear recurrences with roots inside the open unit disk from Marmary and
Grussler (arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.isRoot_charpoly_complex_of_isControllableVec_of_isSignConsistent`,
  `Papers.arxiv_2503_19126.spectrum_complex_of_isControllableVec_of_isSignConsistent`,
  `Papers.arxiv_2503_19126.spectrum_complex_of_isControllableVec_of_forall_isSignConsistent`,
  `Papers.arxiv_2503_19126.spectrum_real_subset_Ici_of_isControllableVec_of_isSignConsistent`,
  `Papers.arxiv_2503_19126.signed_charpoly_coeff_nonneg_of_isControllableVec_of_isSignConsistent`:
  complex and real eigenvalue nonnegativity and Vieta signed-coefficient nonnegativity under
  controllability and infinite-horizon `m`-sign consistency.
- `Papers.arxiv_2503_19126.isSignConsistent_pinv_iff_of_rank_eq`,
  `Papers.arxiv_2503_19126.isStrictlySignConsistent_pinv_iff_of_rank_eq`,
  `Papers.arxiv_2503_19126.sign_det_pinv_submatrix_eq_of_rank_eq`: Moore–Penrose `(S)SC_m`
  equivalence and minor-sign preservation.
- `Papers.arxiv_2503_19126.tendsto_zero_of_annihilated_by_monic_roots_norm_lt_one`:
  exponential decay to `0` of real sequences annihilated by a monic polynomial whose complex
  roots lie in the open unit disk.

## Source correspondence

- `\label[lemma]{lem:spectrum}` (`sec_main.tex:125–128`, `sec_appendix.tex:36–39`):
  `isRoot_charpoly_complex_of_isControllableVec_of_isSignConsistent`,
  `spectrum_complex_of_isControllableVec_of_isSignConsistent`,
  `spectrum_complex_of_isControllableVec_of_forall_isSignConsistent`,
  `spectrum_real_subset_Ici_of_isControllableVec_of_isSignConsistent`,
  `signed_charpoly_coeff_nonneg_of_isControllableVec_of_isSignConsistent`.
- `\label[lemma]{lem:pseudo_scm}` (`sec_main.tex:129–131`, `sec_appendix.tex:41–48`):
  `isSignConsistent_pinv_iff_of_rank_eq`, `isStrictlySignConsistent_pinv_iff_of_rank_eq`,
  `sign_det_pinv_submatrix_eq_of_rank_eq`.
- `sec_main.tex:144` (asymptotic decay helper for eigenvalues in `[0, 1)`):
  `tendsto_zero_of_annihilated_by_monic_roots_norm_lt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 1: Nonnegative Spectrum of Sign-Consistent Controllable Systems -/

section Spectrum

private lemma mem_spectrum_matrix_iff_isRoot_charpoly {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) (z : K) :
    z ∈ spectrum K M ↔ M.charpoly.IsRoot z := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Polynomial.IsRoot.def, Matrix.eval_charpoly]; rfl

private lemma map_complex_pow_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (t : ℕ) :
    (A.map (algebraMap ℝ ℂ)) ^ t *ᵥ (fun i ↦ (b i : ℂ)) = fun i ↦ ((A ^ t *ᵥ b) i : ℂ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, pow_succ', ← mulVec_mulVec]
    ext i; simp [mulVec, dotProduct]

private lemma exists_real_functional_pow_re {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hctrl : IsControllableVec A b) {z : ℂ} (hz : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    ∃ c : Fin m → ℝ, ∀ t : ℕ, c ⬝ᵥ (A ^ t *ᵥ b) = (z ^ t).re := by
  let A_ℂ : Matrix (Fin m) (Fin m) ℂ := A.map (algebraMap ℝ ℂ)
  let b_ℂ : Fin m → ℂ := fun i ↦ (b i : ℂ)
  have hrootT : A_ℂᵀ.charpoly.IsRoot z := by rwa [Matrix.charpoly_transpose, Matrix.charpoly_map]
  have hnotUnit : ¬ IsUnit (Matrix.scalar (Fin m) z - A_ℂᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← Matrix.eval_charpoly]
    exact hrootT
  have hnotInj : ¬ Function.Injective (Matrix.scalar (Fin m) z - A_ℂᵀ).mulVec :=
    mt Matrix.mulVec_injective_iff_isUnit.mp hnotUnit
  rw [← coe_mulVecLin, injective_iff_map_eq_zero] at hnotInj; push Not at hnotInj
  obtain ⟨w, hw_ker, hw_ne⟩ := hnotInj
  have hscalar : (Matrix.scalar (Fin m) z) *ᵥ w = z • w := by ext i; simp [Matrix.scalar_apply]
  have heig : A_ℂᵀ *ᵥ w = z • w := by
    rw [mulVecLin_apply, sub_mulVec, hscalar, sub_eq_zero] at hw_ker; exact hw_ker.symm
  have hpow : ∀ t : ℕ, w ⬝ᵥ (A_ℂ ^ t *ᵥ b_ℂ) = z ^ t * (w ⬝ᵥ b_ℂ) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, heig,
        smul_dotProduct, smul_eq_mul, ih, pow_succ', mul_assoc]
  have hβ : w ⬝ᵥ b_ℂ ≠ 0 := fun hβ0 ↦ by
    have hall : ∀ j : Fin m, w ⬝ᵥ (fun i ↦ ((A ^ j.1 *ᵥ b) i : ℂ)) = 0 := fun j ↦ by
      rw [← map_complex_pow_mulVec, hpow j.1, hβ0, mul_zero]
    let Vm := extControllabilityMatrix m A b
    have hinjT : Function.Injective Vmᵀ.mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, det_transpose,
        isUnit_iff_ne_zero]
      exact (isControllableVec_iff A b).mp hctrl
    have hre0 : Vmᵀ *ᵥ (fun i ↦ (w i).re) = 0 := by
      ext j; simpa [Vm, mulVec, dotProduct, mul_comm] using congrArg Complex.re (hall j)
    have him0 : Vmᵀ *ᵥ (fun i ↦ (w i).im) = 0 := by
      ext j; simpa [Vm, mulVec, dotProduct, mul_comm] using congrArg Complex.im (hall j)
    have hw_re : (fun i ↦ (w i).re) = 0 := hinjT (hre0.trans (mulVec_zero Vmᵀ).symm)
    have hw_im : (fun i ↦ (w i).im) = 0 := hinjT (him0.trans (mulVec_zero Vmᵀ).symm)
    exact hw_ne (funext fun i ↦ Complex.ext (congrFun hw_re i) (congrFun hw_im i))
  let w' : Fin m → ℂ := (w ⬝ᵥ b_ℂ)⁻¹ • w
  refine ⟨fun i ↦ (w' i).re, fun t ↦ ?_⟩
  have hwt : w' ⬝ᵥ (fun i ↦ ((A ^ t *ᵥ b) i : ℂ)) = z ^ t := by
    rw [← map_complex_pow_mulVec]; change w' ⬝ᵥ (A_ℂ ^ t *ᵥ b_ℂ) = z ^ t
    rw [smul_dotProduct, smul_eq_mul, hpow t, mul_comm (z ^ t) _, ← mul_assoc,
      inv_mul_cancel₀ hβ, one_mul]
  simpa [dotProduct] using congrArg Complex.re hwt

private lemma signVariation_lti_sample_le_pred {m N : ℕ} (hm : 1 ≤ m) (hmn : m < N)
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : (extControllabilityMatrix N A b).IsSignConsistent m) (c : Fin m → ℝ) :
    signVariation (fun t : Fin N ↦ c ⬝ᵥ (A ^ t.1 *ᵥ b)) ≤ (m : ℤ) - 1 := by
  let X : Matrix (Fin N) (Fin m) ℝ := (extControllabilityMatrix N A b)ᵀ
  have hr_eq : infControllabilityRank A b = m := by
    rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
    simpa using Matrix.rank_of_det_ne_zero ((isControllableVec_iff A b).mp hctrl)
  have hrkX : X.rank = m := by
    rw [Matrix.rank_transpose,
      rank_extControllabilityMatrix_eq_infControllabilityRank (hr_eq.symm ▸ hmn.le), hr_eq]
  have hVB : X.IsVariationBounding (m - 1) :=
    (Matrix.isVariationBounding_pred_iff_isSignConsistent_of_rank_eq hm hmn hrkX).mpr
      ((isSignConsistent_transpose_iff m _).mpr hSC)
  have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hXc := (Matrix.isVariationBounding_def (m - 1) X).mp hVB c
    (h1.symm ▸ signVariation_le_pred c)
  have heq : X *ᵥ c = fun t : Fin N ↦ c ⬝ᵥ (A ^ t.1 *ᵥ b) := by
    ext t; simp [X, mulVec, dotProduct, mul_comm]
  rwa [heq, h1] at hXc

private lemma cos_add_nat_mul_pi (x : ℝ) (k : ℕ) :
    Real.cos (x + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show x + ((k : ℝ) + 1) * Real.pi = (x + (k : ℝ) * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, ih, pow_succ]; ring

private lemma arg_mem_Ioo_zero_pi_of_im_pos {ζ : ℂ} (hζ : 0 < ζ.im) :
    ζ.arg ∈ Set.Ioo 0 Real.pi := by
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hζ)
  have hsin : 0 < Real.sin ζ.arg := Complex.sin_arg ζ ▸ div_pos hζ hnorm
  obtain ⟨hgt, hle⟩ := Complex.arg_mem_Ioc ζ
  refine ⟨?_, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  · by_contra! hle0
    exact not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hgt.le) hsin
  · rw [heq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin

private lemma complex_pow_re_eq_norm_pow_mul_cos (ζ : ℂ) (t : ℕ) :
    (ζ ^ t).re = ‖ζ‖ ^ t * Real.cos ((t : ℝ) * ζ.arg) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I ζ]
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
    show (t : ℂ) * (↑ζ.arg * Complex.I) = Complex.ofReal ((t : ℝ) * ζ.arg) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im,
    mul_one, Complex.sin_ofReal_im]; ring

/-- Every complex root of the characteristic polynomial of a controllable pair `(A, b)` with
`m`-sign-consistent infinite controllability matrix is real and nonnegative. -/
theorem isRoot_charpoly_complex_of_isControllableVec_of_isSignConsistent {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent m)
    {z : ℂ} (hz : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : z.im = 0 ∧ 0 ≤ z.re := by
  classical
  by_cases hm : 1 ≤ m
  · have hSC_ext := (isSignConsistent_infControllabilityMatrix_iff A b).mp hSC
    obtain ⟨c, hc⟩ := exists_real_functional_pow_re hctrl hz
    have him0 : z.im = 0 := by
      by_contra him_ne
      let ζ : ℂ := if 0 < z.im then z else star z
      have hζ_im : 0 < ζ.im := by
        dsimp only [ζ]; split_ifs with hpos
        · exact hpos
        · simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) him_ne)
      have hζ_re : ∀ t : ℕ, (ζ ^ t).re = (z ^ t).re := fun t ↦ by
        dsimp only [ζ]; split_ifs with hpos
        · rfl
        · rw [← star_pow]; exact Complex.conj_re (z ^ t)
      obtain ⟨hθ0, _⟩ := arg_mem_Ioo_zero_pi_of_im_pos hζ_im
      have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hζ_im)
      let θ : ℝ := ζ.arg
      let step : ℕ → ℕ := fun q ↦ Nat.floor (((q : ℝ) + 1 / 2) * Real.pi / θ) + 1
      have hstep_lo : ∀ q : ℕ, ((q : ℝ) + 1 / 2) * Real.pi < (step q : ℝ) * θ := fun q ↦ by
        have hlt := Nat.lt_floor_add_one (((q : ℝ) + 1 / 2) * Real.pi / θ)
        rw [← div_lt_iff₀ hθ0]; simpa [step] using hlt
      have hstep_hi : ∀ q : ℕ, (step q : ℝ) * θ < ((q : ℝ) + 3 / 2) * Real.pi := fun q ↦ by
        have hnn : 0 ≤ ((q : ℝ) + 1 / 2) * Real.pi / θ :=
          div_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) hθ0.le
        have hle := (le_div_iff₀ hθ0).mp (Nat.floor_le hnn)
        have hcast : ((step q : ℕ) : ℝ) =
            (Nat.floor (((q : ℝ) + 1 / 2) * Real.pi / θ) : ℝ) + 1 := by dsimp [step]; push_cast; rfl
        rw [hcast]; nlinarith
      have hstep_mono : StrictMono step := fun q₁ q₂ hq ↦ by
        have hq' : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast hq
        have hmid : ((q₁ : ℝ) + 3 / 2) * Real.pi ≤ ((q₂ : ℝ) + 1 / 2) * Real.pi :=
          mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
        have hmul : (step q₁ : ℝ) * θ < (step q₂ : ℝ) * θ := by
          linarith [hstep_hi q₁, hstep_lo q₂]
        exact_mod_cast lt_of_mul_lt_mul_right hmul hθ0.le
      have hval : ∀ q : ℕ, ∃ p > (0 : ℝ), c ⬝ᵥ (A ^ (step q) *ᵥ b) = (-1 : ℝ) ^ (q + 1) * p :=
        fun q ↦ by
          let v : ℝ := (step q : ℝ) * θ - ((q : ℝ) + 1) * Real.pi
          have hv_mem : v ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by dsimp [v]; linarith [hstep_lo q], by dsimp [v]; linarith [hstep_hi q]⟩
          refine ⟨‖ζ‖ ^ step q * Real.cos v,
            mul_pos (pow_pos hnorm _) (Real.cos_pos_of_mem_Ioo hv_mem), ?_⟩
          rw [hc (step q), ← hζ_re (step q), complex_pow_re_eq_norm_pow_mul_cos,
            show (step q : ℝ) * θ = v + ((q + 1 : ℕ) : ℝ) * Real.pi by
              dsimp [v, θ]; push_cast; ring,
            cos_add_nat_mul_pi]; ring
      let N : ℕ := max (m + 1) (step m + 1)
      have hmN : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
      have hstep_lt : ∀ q : Fin (m + 1), step q.1 < N := fun q ↦ by
        have hle := hstep_mono.monotone (Nat.le_of_lt_succ q.2)
        have hlt : step m < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        omega
      let γ : Fin (m + 1) ↪o Fin N :=
        OrderEmbedding.ofStrictMono (fun q ↦ ⟨step q.1, hstep_lt q⟩) fun _ _ h ↦ hstep_mono h
      have hge : (m : ℤ) ≤ signVariation (fun t : Fin N ↦ c ⬝ᵥ (A ^ t.1 *ᵥ b)) := by
        rw [Matrix.le_signVariation_iff_exists_alternating]
        refine ⟨γ, fun q ↦ ?_, fun r ↦ ?_⟩
        · obtain ⟨p, hp, heq⟩ := hval q.1
          change c ⬝ᵥ (A ^ (step q.1) *ᵥ b) ≠ 0; rw [heq]
          exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hp.ne'
        · obtain ⟨p₁, hp₁, heq₁⟩ := hval r.1; obtain ⟨p₂, hp₂, heq₂⟩ := hval (r.1 + 1)
          change c ⬝ᵥ (A ^ (step r.1) *ᵥ b) * c ⬝ᵥ (A ^ (step (r.1 + 1)) *ᵥ b) < 0
          rw [heq₁, heq₂]
          have hsign : (-1 : ℝ) ^ (r.1 + 1) * (-1 : ℝ) ^ (r.1 + 1 + 1) = -1 := by
            rw [← pow_add, show r.1 + 1 + (r.1 + 1 + 1) = 2 * (r.1 + 1) + 1 by omega,
              pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
          have hprod : ((-1 : ℝ) ^ (r.1 + 1) * p₁) * ((-1 : ℝ) ^ (r.1 + 1 + 1) * p₂) =
              -(p₁ * p₂) := by linear_combination p₁ * p₂ * hsign
          rw [hprod]; exact neg_lt_zero.mpr (mul_pos hp₁ hp₂)
      have hle := signVariation_lti_sample_le_pred hm hmN hctrl (hSC_ext N hmN.le) c
      have hcon : (m : ℤ) ≤ (m : ℤ) - 1 := by convert hge.trans hle
      omega
    refine ⟨him0, ?_⟩
    by_contra! hre_neg
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him0
    have hc_pow : ∀ t : ℕ, c ⬝ᵥ (A ^ t *ᵥ b) = z.re ^ t := fun t ↦ by
      rw [hc t, hz_eq, show (z.re : ℂ) ^ t = ((z.re ^ t : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_re (z.re ^ t)
    have hge : (m : ℤ) ≤ signVariation (fun t : Fin (m + 1) ↦ c ⬝ᵥ (A ^ t.1 *ᵥ b)) := by
      rw [Matrix.le_signVariation_iff_exists_alternating]
      refine ⟨(OrderIso.refl (Fin (m + 1))).toOrderEmbedding, fun q ↦ ?_, fun r ↦ ?_⟩
      · change c ⬝ᵥ (A ^ q.1 *ᵥ b) ≠ 0; rw [hc_pow]; exact pow_ne_zero _ hre_neg.ne
      · change c ⬝ᵥ (A ^ r.1 *ᵥ b) * c ⬝ᵥ (A ^ (r.1 + 1) *ᵥ b) < 0
        rw [hc_pow, hc_pow, pow_succ]
        have hsq : 0 < (z.re ^ r.1) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero _ hre_neg.ne)
        nlinarith
    have hle := signVariation_lti_sample_le_pred hm (Nat.lt_succ_self m) hctrl
      (hSC_ext (m + 1) (Nat.le_succ m)) c
    have hcon : (m : ℤ) ≤ (m : ℤ) - 1 := by convert hge.trans hle
    omega
  · obtain rfl : m = 0 := by omega
    have hp1 : A.charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero A.charpoly_monic (by simp)
    rw [hp1, Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_one] at hz
    exact False.elim (one_ne_zero hz)

/-- Complex spectrum nonnegativity: for a controllable pair `(A, b)` with `m`-sign-consistent
infinite controllability matrix, every complex eigenvalue of `A` is real and nonnegative. -/
theorem spectrum_complex_of_isControllableVec_of_isSignConsistent {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent m)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : z.im = 0 ∧ 0 ≤ z.re := by
  rw [mem_spectrum_matrix_iff_isRoot_charpoly, Matrix.charpoly_map] at hz
  exact isRoot_charpoly_complex_of_isControllableVec_of_isSignConsistent hctrl hSC hz

/-- Finite-horizon formulation of complex eigenvalue nonnegativity under controllability and
`(extControllabilityMatrix N A b).IsSignConsistent m` for all `N ≥ m`. -/
theorem spectrum_complex_of_isControllableVec_of_forall_isSignConsistent {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : ∀ N : ℕ, m ≤ N → (extControllabilityMatrix N A b).IsSignConsistent m)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : z.im = 0 ∧ 0 ≤ z.re :=
  spectrum_complex_of_isControllableVec_of_isSignConsistent hctrl
    ((isSignConsistent_infControllabilityMatrix_iff A b).mpr hSC) hz

/-- Real spectrum nonnegativity (`spectrum ℝ A ⊆ Set.Ici 0`) for controllable systems with
`m`-sign-consistent infinite controllability matrix. -/
theorem spectrum_real_subset_Ici_of_isControllableVec_of_isSignConsistent {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent m) :
    spectrum ℝ A ⊆ Set.Ici 0 := fun μ hμ ↦ by
  rw [mem_spectrum_matrix_iff_isRoot_charpoly] at hμ
  have hμC : (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot (μ : ℂ) := by
    rw [Polynomial.IsRoot.def]
    change Polynomial.eval ((algebraMap ℝ ℂ) μ) (A.charpoly.map (algebraMap ℝ ℂ)) = 0
    rw [Polynomial.eval_map_apply, hμ.eq_zero, map_zero]
  exact (isRoot_charpoly_complex_of_isControllableVec_of_isSignConsistent hctrl hSC hμC).2

private lemma multiset_prod_im_zero_re_nonneg {s : Multiset ℂ}
    (hs : ∀ z ∈ s, z.im = 0 ∧ 0 ≤ z.re) : s.prod.im = 0 ∧ 0 ≤ s.prod.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    obtain ⟨ha_im, ha_re⟩ := hs a (Multiset.mem_cons_self a t)
    obtain ⟨ht_im, ht_re⟩ := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.prod_cons]
    exact ⟨by simp [Complex.mul_im, ha_im, ht_im],
      by simp only [Complex.mul_re, ha_im, ht_im, mul_zero, sub_zero]; exact mul_nonneg ha_re ht_re⟩

private lemma multiset_sum_im_zero_re_nonneg {s : Multiset ℂ}
    (hs : ∀ z ∈ s, z.im = 0 ∧ 0 ≤ z.re) : s.sum.im = 0 ∧ 0 ≤ s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    obtain ⟨ha_im, ha_re⟩ := hs a (Multiset.mem_cons_self a t)
    obtain ⟨ht_im, ht_re⟩ := ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.sum_cons]
    exact ⟨by simp [ha_im, ht_im], by simpa using add_nonneg ha_re ht_re⟩

/-- By Vieta's formulas and nonnegative real splitting of `A.charpoly`, every signed reversed
characteristic-polynomial coefficient `(-1)^(i + 1) * A.charpoly.coeff (m - 1 - i)` is
nonnegative under controllability and `m`-sign consistency. -/
theorem signed_charpoly_coeff_nonneg_of_isControllableVec_of_isSignConsistent {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hSC : (infControllabilityMatrix A b).IsSignConsistent m) (i : Fin m) :
    0 ≤ (-1 : ℝ) ^ (i.1 + 1) * A.charpoly.coeff (m - 1 - i.1) := by
  let p_ℂ : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  have hmonic : p_ℂ.Monic := A.charpoly_monic.map (algebraMap ℝ ℂ)
  have hdeg : p_ℂ.natDegree = m := by
    rw [A.charpoly_monic.natDegree_map (algebraMap ℝ ℂ), A.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits p_ℂ)
    (by rw [hdeg]; omega : m - 1 - i.1 ≤ p_ℂ.natDegree)
  rw [hmonic.leadingCoeff, one_mul, show p_ℂ.natDegree - (m - 1 - i.1) = i.1 + 1 by
    rw [hdeg]; have := i.2; omega] at hvieta
  have hmap : p_ℂ.coeff (m - 1 - i.1) = Complex.ofReal (A.charpoly.coeff (m - 1 - i.1)) :=
    Polynomial.coeff_map _ _
  have hcoeffC : Complex.ofReal ((-1 : ℝ) ^ (i.1 + 1) * A.charpoly.coeff (m - 1 - i.1)) =
      p_ℂ.roots.esymm (i.1 + 1) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      ← hmap, hvieta, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have hre : (-1 : ℝ) ^ (i.1 + 1) * A.charpoly.coeff (m - 1 - i.1) =
      (p_ℂ.roots.esymm (i.1 + 1)).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hcoeffC
  rw [hre]
  refine (multiset_sum_im_zero_re_nonneg fun w hw ↦ ?_).2
  rcases Multiset.mem_map.mp hw with ⟨t, ht, rfl⟩
  exact multiset_prod_im_zero_re_nonneg fun z hz ↦
    isRoot_charpoly_complex_of_isControllableVec_of_isSignConsistent hctrl hSC
      (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 hz))

end Spectrum

/-! ### Section 2: Moore–Penrose Sign-Consistency Equivalence -/

section PseudoSCM

/-- For an `n × m` real matrix `X` of full column rank `m`, `X.pinv` is `m`-sign consistent if and
only if `X` is `m`-sign consistent. -/
theorem isSignConsistent_pinv_iff_of_rank_eq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) : X.pinv.IsSignConsistent m ↔ X.IsSignConsistent m :=
  Matrix.isSignConsistent_pinv_iff X hrk

/-- For an `n × m` real matrix `X` of full column rank `m`, `X.pinv` is strictly `m`-sign
consistent if and only if `X` is strictly `m`-sign consistent. -/
theorem isStrictlySignConsistent_pinv_iff_of_rank_eq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) : X.pinv.IsStrictlySignConsistent m ↔ X.IsStrictlySignConsistent m :=
  Matrix.isStrictlySignConsistent_pinv_iff X hrk

/-- For an `n × m` real matrix `X` of full column rank `m`, every `m × m` minor of `X.pinv` has
the exact same real sign (`-1`, `0`, or `1`) as the corresponding `m × m` minor of `X`. -/
theorem sign_det_pinv_submatrix_eq_of_rank_eq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : X.rank = m) (γ : Fin m → Fin n) :
    Real.sign (X.pinv.submatrix id γ).det = Real.sign (X.submatrix γ id).det := by
  have hpos : 0 < (Xᵀ * X).det :=
    PaperLib.Matrix.det_transpose_mul_self_pos_of_rank_eq (X := X) (by simpa using hrk)
  rw [Matrix.det_pinv_submatrix_eq X hrk γ]
  rcases lt_trichotomy (X.submatrix γ id).det 0 with hneg | hzero | hgt
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos hneg hpos), Real.sign_of_neg hneg]
  · rw [hzero, zero_div, Real.sign_zero]
  · rw [Real.sign_of_pos (div_pos hgt hpos), Real.sign_of_pos hgt]

end PseudoSCM

/-! ### Section 3: Asymptotic Decay of Linear Recurrences with Open-Unit-Disk Roots -/

section RecurrenceDecay

private lemma tendsto_zero_of_step_sub_smul_tendsto_zero {r : ℂ} (hr : ‖r‖ < 1) {f : ℕ → ℂ}
    (hg : Filter.Tendsto (fun q ↦ f (q + 1) - r * f q) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  have h1r : 0 < 1 - ‖r‖ := sub_pos.mpr hr
  let δ : ℝ := ε * (1 - ‖r‖) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := hg δ hδ
  have hbound : ∀ k : ℕ, ‖f (N₀ + k)‖ ≤ ‖r‖ ^ k * ‖f N₀‖ + ε / 2 := fun k ↦ by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hk := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      rw [dist_zero_right] at hk
      calc ‖f (N₀ + (k + 1))‖
          = ‖r * f (N₀ + k) + (f ((N₀ + k) + 1) - r * f (N₀ + k))‖ := by
              congr 1; rw [← Nat.add_assoc]; ring
        _ ≤ ‖r * f (N₀ + k)‖ + ‖f ((N₀ + k) + 1) - r * f (N₀ + k)‖ := norm_add_le _ _
        _ = ‖r‖ * ‖f (N₀ + k)‖ + ‖f ((N₀ + k) + 1) - r * f (N₀ + k)‖ := by rw [norm_mul]
        _ ≤ ‖r‖ * (‖r‖ ^ k * ‖f N₀‖ + ε / 2) + δ :=
              add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg r)) hk.le
        _ = ‖r‖ ^ (k + 1) * ‖f N₀‖ + ε / 2 := by dsimp [δ]; rw [pow_succ']; ring
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖r‖ ^ k * ‖f N₀‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr).mul_const ‖f N₀‖
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N₀ + K₀, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hk_ge : K₀ ≤ n - N₀ := by omega
  have hn_eq : N₀ + (n - N₀) = n := by omega
  have hpk := hK₀ (n - N₀) hk_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg r) _)
    (norm_nonneg _))] at hpk
  calc ‖f n‖
      = ‖f (N₀ + (n - N₀))‖ := by rw [hn_eq]
    _ ≤ ‖r‖ ^ (n - N₀) * ‖f N₀‖ + ε / 2 := hbound (n - N₀)
    _ < ε / 2 + ε / 2 := add_lt_add_left hpk (ε / 2)
    _ = ε := add_halves ε

private lemma tendsto_zero_of_annihilated_by_monic_complex (n : ℕ) :
    ∀ {Q : Polynomial ℂ} (_hmonic : Q.Monic) (_hdeg : Q.natDegree = n)
      (_hroots : ∀ z : ℂ, Q.IsRoot z → ‖z‖ < 1) {f : ℕ → ℂ}
      (_hrec : ∀ q : ℕ, ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * f (q + j) = 0),
      Filter.Tendsto f Filter.atTop (nhds 0) := by
  induction n with
  | zero =>
    intro Q hmonic hdeg _ f hrec
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
    have hf0 : f = 0 := funext fun q ↦ by
      have hq := hrec q
      rw [hdeg, Finset.sum_range_one, hQ1, AddMonoidAlgebra.coeff_one_zero, one_mul,
        Nat.add_zero] at hq
      exact hq
    rw [hf0]
    exact tendsto_const_nhds
  | succ n ih =>
    intro Q hmonic hdeg hroots f hrec
    have hdeg_pos : 0 < Q.natDegree := by omega
    obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root Q
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos))
    have hr_norm : ‖r‖ < 1 := hroots r hr_root
    obtain ⟨Q₁, hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
    have hX_monic : (Polynomial.X - Polynomial.C r).Monic := Polynomial.monic_X_sub_C r
    have hQ₁_monic : Q₁.Monic := by
      rw [Polynomial.Monic.def]
      have hlc := congrArg Polynomial.leadingCoeff hQ_eq
      rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hX_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hQ₁_deg : Q₁.natDegree = n := by
      have hnd := congrArg Polynomial.natDegree hQ_eq
      rw [hdeg, Polynomial.natDegree_mul hX_monic.ne_zero hQ₁_monic.ne_zero,
        Polynomial.natDegree_X_sub_C] at hnd
      omega
    have hQ₁_roots : ∀ z : ℂ, Q₁.IsRoot z → ‖z‖ < 1 := fun z hz ↦ by
      apply hroots z
      rw [Polynomial.IsRoot.def, hQ_eq, Polynomial.eval_mul, hz.eq_zero, mul_zero]
    have hQ_sub : Q = Q₁ * Polynomial.X - Q₁ * Polynomial.C r := by
      rw [hQ_eq, mul_comm, mul_sub]
    have hcoeff0 : Q.coeff 0 = -(r * Q₁.coeff 0) := by
      rw [hQ_sub]
      simp [mul_comm]
    have hcoeff_succ : ∀ j : ℕ, Q.coeff (j + 1) = Q₁.coeff j - r * Q₁.coeff (j + 1) := fun j ↦ by
      rw [hQ_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        mul_comm _ r]
    have hcoeff_top : Q₁.coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    let g : ℕ → ℂ := fun q ↦ f (q + 1) - r * f q
    have hg_rec : ∀ q : ℕ, ∑ j ∈ Finset.range (Q₁.natDegree + 1), Q₁.coeff j * g (q + j) = 0 :=
      fun q ↦ by
        rw [hQ₁_deg]
        have h0 : ∑ k ∈ Finset.range (n + 2), Q.coeff k * f (q + k) = 0 := by
          simpa [hdeg] using hrec q
        rw [Finset.sum_range_succ'] at h0
        have htail : ∑ j ∈ Finset.range (n + 1), Q.coeff (j + 1) * f (q + (j + 1)) =
            (∑ j ∈ Finset.range (n + 1), Q₁.coeff j * f (q + j + 1)) -
              ∑ j ∈ Finset.range (n + 1), r * Q₁.coeff (j + 1) * f (q + (j + 1)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcoeff_succ j, sub_mul, Nat.add_assoc]
        have hshift : r * Q₁.coeff 0 * f (q + 0) +
            ∑ j ∈ Finset.range (n + 1), r * Q₁.coeff (j + 1) * f (q + (j + 1)) =
            ∑ j ∈ Finset.range (n + 1), Q₁.coeff j * (r * f (q + j)) := by
          have h1 := Finset.sum_range_succ' (fun j ↦ r * Q₁.coeff j * f (q + j)) (n + 1)
          rw [Finset.sum_range_succ] at h1
          simp only [hcoeff_top, mul_zero, zero_mul, add_zero] at h1
          rw [Nat.add_zero, add_comm, ← h1]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [htail, hcoeff0] at h0
        have hdiff : (∑ j ∈ Finset.range (n + 1), Q₁.coeff j * f (q + j + 1)) -
            (r * Q₁.coeff 0 * f (q + 0) +
              ∑ j ∈ Finset.range (n + 1), r * Q₁.coeff (j + 1) * f (q + (j + 1))) = 0 := by
          linear_combination h0
        rw [hshift, ← Finset.sum_sub_distrib] at hdiff
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hdiff
        dsimp only [g]
        ring
    exact tendsto_zero_of_step_sub_smul_tendsto_zero hr_norm (ih hQ₁_monic hQ₁_deg hQ₁_roots hg_rec)

/-- Any real sequence `f : ℕ → ℝ` annihilated by a monic polynomial `P : Polynomial ℝ` whose
complex roots all lie in the open unit disk (`‖z‖ < 1`) converges to `0` as `q → ∞`. -/
theorem tendsto_zero_of_annihilated_by_monic_roots_norm_lt_one {P : Polynomial ℝ}
    (hmonic : P.Monic) (hroots : ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1)
    {f : ℕ → ℝ} (hrec : ∀ q : ℕ, ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * f (q + j) = 0) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  let Q : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  let fC : ℕ → ℂ := fun q ↦ (f q : ℂ)
  have hQ_monic : Q.Monic := hmonic.map (algebraMap ℝ ℂ)
  have hQ_deg : Q.natDegree = P.natDegree := hmonic.natDegree_map (algebraMap ℝ ℂ)
  have hrecC : ∀ q : ℕ, ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * fC (q + j) = 0 :=
    fun q ↦ by
      rw [hQ_deg]
      have hcast : (∑ j ∈ Finset.range (P.natDegree + 1), Q.coeff j * fC (q + j)) =
          Complex.ofReal (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * f (q + j)) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Q, fC]
      rw [hcast, hrec q, Complex.ofReal_zero]
  have htC := tendsto_zero_of_annihilated_by_monic_complex Q.natDegree hQ_monic rfl hroots hrecC
  have hre : (fun q ↦ (fC q).re) = f := funext fun q ↦ Complex.ofReal_re (f q)
  rw [← hre]
  have h0 : Complex.re 0 = 0 := Complex.zero_re
  rw [← h0]
  exact (Complex.continuous_re.tendsto 0).comp htC

end RecurrenceDecay

end Papers.arxiv_2503_19126
