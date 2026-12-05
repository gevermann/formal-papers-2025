module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import PaperLib.Analysis.Complex.HardySpace.TakenakaMalmquist
public import PaperLib.Analysis.Complex.WienerDivision
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2510_03510.GeneralizedProny

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Generalized Rational Operator-Based Prony (GROP) Method

Formalizes Section 2.2 ("The GOP method for rational problems") and the repaired contour Fourier
coefficient identity from Section 1 of Dózsa, Voigt, Szabó, Bokor, and
Kovács, *Generalized rational Prony and Bernoulli methods* (`arXiv:2510.03510`).

## Main declarations

- **SISO LTI & $\mathcal{Z}$-transform**: `Papers.arxiv_2510_03510.exponentialImpulse`,
  `Papers.arxiv_2510_03510.summable_norm_exponentialImpulse`,
  `Papers.arxiv_2510_03510.causalConv`, `Papers.arxiv_2510_03510.bibo_bounded_of_summable_norm`,
  `Papers.arxiv_2510_03510.summable_norm_of_bibo_bounded`,
  `Papers.arxiv_2510_03510.mem_ball_of_tendsto_exponentialImpulse`,
  `Papers.arxiv_2510_03510.mem_ball_of_summable_exponentialImpulse`,
  `Papers.arxiv_2510_03510.zTransform`, `Papers.arxiv_2510_03510.zTransform_causalConv`,
  `Papers.arxiv_2510_03510.zTransform_exponentialImpulse_eq`,
  `Papers.arxiv_2510_03510.rationalTransfer`,
  `Papers.arxiv_2510_03510.rationalTransfer_eq_sum_reproducingKernel`,
  `Papers.arxiv_2510_03510.diskFunction_rationalTransfer`,
  `Papers.arxiv_2510_03510.rationalTransfer_mem_modelSpace`,
  `Papers.arxiv_2510_03510.rationalTransfer_ae_eq_boundary`,
  `Papers.arxiv_2510_03510.hardyBasis_inner_eq_intervalIntegral`,
  `Papers.arxiv_2510_03510.fourierCoeff_continuous_circle_eq_contour`,
  `Papers.arxiv_2510_03510.inner_hardyBasis_rationalTransfer`,
  `Papers.arxiv_2510_03510.contour_rationalTransfer_eq_exponentialImpulse`,
  `Papers.arxiv_2510_03510.eq_fcoeff_unrepaired_counterexample`.
- **Backward shift & mean evaluation**:
  `Papers.arxiv_2510_03510.hardyBackwardShift_reproducingKernel`,
  `Papers.arxiv_2510_03510.diskFunction_hardyBackwardShift_eq_dslope`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_rationalTransfer`,
  `Papers.arxiv_2510_03510.meanEval`, `Papers.arxiv_2510_03510.meanEval_reproducingKernel`,
  `Papers.arxiv_2510_03510.meanEval_of_continuous_circle`,
  `Papers.arxiv_2510_03510.meanEval_rationalTransfer`,
  `Papers.arxiv_2510_03510.meanEval_hardyBackwardShift_pow_rationalTransfer`,
  `Papers.arxiv_2510_03510.meanEval_hardyBackwardShift_pow_rationalTransfer_eq_intervalIntegral`,
  `Papers.arxiv_2510_03510.line333_unrepaired_counterexample`.
- **GROP connection & 2-pole witness**: `Papers.arxiv_2510_03510.modelKernelAtom`,
  `Papers.arxiv_2510_03510.modelKernelAtom_linearIndependent`,
  `Papers.arxiv_2510_03510.signalSpace_modelKernelAtom_eq_modelSpace`,
  `Papers.arxiv_2510_03510.rationalBackwardOp`,
  `Papers.arxiv_2510_03510.isIterationOp_rationalBackwardOp`,
  `Papers.arxiv_2510_03510.rationalEvalScheme`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_rational`,
  `Papers.arxiv_2510_03510.rationalHankelMatrix`,
  `Papers.arxiv_2510_03510.samplingMatrixRect_rational_eq_rationalHankelMatrix`,
  `Papers.arxiv_2510_03510.rational_gop_unique`, `Papers.arxiv_2510_03510.rational_hankel_eq`,
  `Papers.arxiv_2510_03510.rational_hankel_unique_solution`,
  `Papers.arxiv_2510_03510.rational_vandermonde_eq`,
  `Papers.arxiv_2510_03510.rational_vandermonde_rhs`,
  `Papers.arxiv_2510_03510.existsUnique_residues_of_rational_vandermonde`,
  `Papers.arxiv_2510_03510.existsUnique_residues_of_rational_vandermonde_eq`,
  `Papers.arxiv_2510_03510.twoPolePoles`, `Papers.arxiv_2510_03510.twoPoleCoeffs`,
  `Papers.arxiv_2510_03510.twoPoleTransfer`,
  `Papers.arxiv_2510_03510.twoPole_hankel_unique_solution`,
  `Papers.arxiv_2510_03510.twoPole_vandermonde_unique`.

## Source correspondence

- `arxiv_version.tex` (`arXiv:2510.03510`, Sections 1 & 2.2):
  - `\label{eq:fcoeff}` (repaired): `hardyBasis_inner_eq_intervalIntegral`,
    `fourierCoeff_continuous_circle_eq_contour`, `inner_hardyBasis_rationalTransfer`,
    `contour_rationalTransfer_eq_exponentialImpulse`, `eq_fcoeff_unrepaired_counterexample`.
  - `\label{eq:sisoTime}`,
    `\label{eq:trfH}`: `causalConv`, `bibo_bounded_of_summable_norm`,
    `summable_norm_of_bibo_bounded`, `exponentialImpulse`,
    `summable_norm_exponentialImpulse`, `mem_ball_of_tendsto_exponentialImpulse`,
    `mem_ball_of_summable_exponentialImpulse`, `zTransform`, `zTransform_causalConv`,
    `zTransform_exponentialImpulse_eq`, `rationalTransfer`,
    `rationalTransfer_eq_sum_reproducingKernel`, `diskFunction_rationalTransfer`.
  - `\label{eq:modspace}`, line 312:
    `rationalTransfer_mem_modelSpace`, `hardyBackwardShift_reproducingKernel`,
    `diskFunction_hardyBackwardShift_eq_dslope`, `hardyBackwardShift_rationalTransfer`.
  - `\label{eq:proposamp}`, line 333 (repaired): `meanEval`,
    `meanEval_of_continuous_circle`, `meanEval_hardyBackwardShift_pow_rationalTransfer`,
    `meanEval_hardyBackwardShift_pow_rationalTransfer_eq_intervalIntegral`,
    `line333_unrepaired_counterexample`.
  - `\label{eq:hankRat}`, `\label{eq:residVander}`:
    `rationalBackwardOp`, `rationalEvalScheme`, `isAdmissibleEvalScheme_rational`,
    `rationalHankelMatrix`, `rational_gop_unique`, `rational_hankel_eq`,
    `rational_hankel_unique_solution`, `rational_vandermonde_eq`, `rational_vandermonde_rhs`,
    `existsUnique_residues_of_rational_vandermonde`,
    `existsUnique_residues_of_rational_vandermonde_eq`.

## Formalization Notes

- In `arXiv:2510.03510` (Section 1, line 101), the contour integral omits
  `z⁻¹`, yielding `0` at `n = 0` on holomorphic transfer functions
  (`eq_fcoeff_unrepaired_counterexample`); inserting `z⁻¹` restores `fourierCoeff`
  (`fourierCoeff_continuous_circle_eq_contour`).
- In `arXiv:2510.03510` (Section 2.2, line 333), the RHS of `ℱ_m H` carries a spurious
  `(2π)⁻¹` (`line333_unrepaired_counterexample`); the true value is `∑ c_k conj(λ_k)^m`
  (`meanEval_hardyBackwardShift_pow_rationalTransfer`).
-/

namespace Papers.arxiv_2510_03510

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Topology

section SISOAndZTransform

/-- Exponential impulse response `h_n = ∑ k, c k * (conj (lam k)) ^ n`. -/
def exponentialImpulse {M : ℕ} (c lam : Fin M → ℂ) (n : ℕ) : ℂ :=
  ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ n
theorem exponentialImpulse_def {M : ℕ} (c lam : Fin M → ℂ) (n : ℕ) :
    exponentialImpulse c lam n = ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ n := rfl
@[simp] theorem exponentialImpulse_apply {M : ℕ} (c lam : Fin M → ℂ) (n : ℕ) :
    exponentialImpulse c lam n = ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ n := rfl

/-- When all poles lie in `Metric.ball 0 1`, `exponentialImpulse c lam` is `ℓ¹` (BIBO stable). -/
theorem summable_norm_exponentialImpulse {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ ‖exponentialImpulse c lam n‖ := by
  have hterm : ∀ k : Fin M, Summable fun n : ℕ ↦ ‖c k * (starRingEnd ℂ (lam k)) ^ n‖ := fun k ↦ by
    have hlt : ‖lam k‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hlam k
    simpa only [norm_mul, norm_pow, Complex.norm_conj] using
      (summable_geometric_of_lt_one (norm_nonneg (lam k)) hlt).mul_left ‖c k‖
  have hsum : Summable fun n : ℕ ↦ ∑ k : Fin M, ‖c k * (starRingEnd ℂ (lam k)) ^ n‖ :=
    summable_sum fun k _ ↦ hterm k
  exact hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
    simpa only [exponentialImpulse_apply] using norm_sum_le Finset.univ _

/-- Causal discrete convolution `(h * u)_n = ∑ k < n + 1, h k * u (n - k)`. -/
def causalConv (h u : ℕ → ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range (n + 1), h k * u (n - k)
theorem causalConv_def (h u : ℕ → ℂ) (n : ℕ) :
    causalConv h u n = ∑ k ∈ Finset.range (n + 1), h k * u (n - k) := rfl

/-- BIBO stability: `h ∈ ℓ¹` maps bounded inputs `‖u n‖ ≤ C` to bounded outputs. -/
theorem bibo_bounded_of_summable_norm {h u : ℕ → ℂ} (hh : Summable fun n : ℕ ↦ ‖h n‖)
    {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n : ℕ, ‖u n‖ ≤ C) (n : ℕ) :
    ‖causalConv h u n‖ ≤ C * ∑' k : ℕ, ‖h k‖ := by
  calc ‖causalConv h u n‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖h k * u (n - k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖h k‖ * C := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hu (n - k)) (norm_nonneg _)
    _ = C * ∑ k ∈ Finset.range (n + 1), ‖h k‖ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ C * ∑' k : ℕ, ‖h k‖ :=
        mul_le_mul_of_nonneg_left (hh.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) hC

/-- Converse BIBO stability: if causal convolution with `h` maps every uniformly unit-bounded input
sequence to a uniformly bounded output sequence, then `h ∈ ℓ¹`. -/
theorem summable_norm_of_bibo_bounded {h : ℕ → ℂ}
    (hbibo : ∃ K : ℝ, ∀ u : ℕ → ℂ, (∀ n : ℕ, ‖u n‖ ≤ 1) → ∀ n : ℕ, ‖causalConv h u n‖ ≤ K) :
    Summable fun n : ℕ ↦ ‖h n‖ := by
  classical
  obtain ⟨K, hK⟩ := hbibo
  refine summable_of_sum_range_le (c := K) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  cases n with
  | zero =>
    simpa only [Finset.sum_range_zero] using
      (norm_nonneg (causalConv h 0 0)).trans (hK 0 (fun _ ↦ by simp) 0)
  | succ N =>
    let u : ℕ → ℂ := fun m ↦
      if m ≤ N then
        if h (N - m) = 0 then 0 else starRingEnd ℂ (h (N - m)) / (‖h (N - m)‖ : ℂ)
      else 0
    have hu : ∀ m : ℕ, ‖u m‖ ≤ 1 := fun m ↦ by
      dsimp only [u]
      split_ifs with hm h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      · simp
    have hconv : causalConv h u N = ((∑ k ∈ Finset.range (N + 1), ‖h k‖ : ℝ) : ℂ) := by
      rw [causalConv_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : N - (N - k) = k := Nat.sub_sub_self hkN
      dsimp only [u]
      split_ifs with hle h0
      · simp [hsub] at h0; simp [h0]
      · rw [hsub, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq,
          sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hsub ▸ h0)))]
      · exact absurd (Nat.sub_le N k) hle
    have hnorm : ∑ k ∈ Finset.range (N + 1), ‖h k‖ = ‖causalConv h u N‖ := by
      rw [hconv, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact hnorm.le.trans (hK u hu N)

/-- If an exponential impulse response `h_n = ∑ k, c_k conj(λ_k)^n` with distinct `λ_k` and
nonzero residues `c_k ≠ 0` decays to `0` as `n → ∞`, every pole `λ_k` lies in `Metric.ball 0 1`.
-/
theorem mem_ball_of_tendsto_exponentialImpulse {M : ℕ} {c lam : Fin M → ℂ}
    (hlam_inj : Function.Injective lam) (hc : ∀ k : Fin M, c k ≠ 0)
    (htend : Tendsto (exponentialImpulse c lam) atTop (𝓝 0)) :
    ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 := by
  intro k
  classical
  let Q : Polynomial ℂ :=
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (starRingEnd ℂ (lam j)))
  have hprod : ∀ s : Finset (Fin M),
      (∀ m : ℕ, s.card + 1 ≤ m →
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (starRingEnd ℂ (lam j)))).coeff m = 0) ∧
      (∀ z : ℂ,
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (starRingEnd ℂ (lam j)))).eval z =
          ∏ j ∈ s, (z - starRingEnd ℂ (lam j))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun m hm ↦ ?_, fun z ↦ by simp⟩
      rw [Finset.prod_empty, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h0 ↦ by simp at hm; omega)]
    | @insert j s hj ih =>
      obtain ⟨ih_coeff, ih_eval⟩ := ih
      refine ⟨fun m hm ↦ ?_, fun z ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hj] at hm
        rw [Finset.prod_insert hj]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, ih_coeff m' (by omega), ih_coeff (m' + 1) (by omega),
          mul_zero, sub_zero]
      · rw [Finset.prod_insert hj, Finset.prod_insert hj, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, ih_eval z]
  have hQ_coeff : ∀ m : ℕ, M ≤ m → Q.coeff m = 0 := by
    intro m hm
    apply (hprod (Finset.univ.erase k)).1 m
    have hcard : (Finset.univ.erase k).card < M := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_erase_lt_of_mem (Finset.mem_univ k)
    omega
  have hQ_eval : ∀ z : ℂ, Q.eval z = ∏ j ∈ Finset.univ.erase k, (z - starRingEnd ℂ (lam j)) :=
    (hprod (Finset.univ.erase k)).2
  have hQ_sum : ∀ z : ℂ, ∑ m ∈ Finset.range M, Q.coeff m * z ^ m = Q.eval z := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
    have h1 : ∑ m ∈ Finset.range M, Q.coeff m * z ^ m =
        ∑ m ∈ Finset.range (max (Q.natDegree + 1) M), Q.coeff m * z ^ m := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_right _ _))
        (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
      rw [hQ_coeff m hm.2, zero_mul]
    have h2 : ∑ m ∈ Finset.range (Q.natDegree + 1), Q.coeff m * z ^ m =
        ∑ m ∈ Finset.range (max (Q.natDegree + 1) M), Q.coeff m * z ^ m := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_left _ _))
        (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.succ_le_iff.mp hm.2), zero_mul]
    exact h1.trans h2.symm
  have hfilt : ∀ n : ℕ,
      ∑ m ∈ Finset.range M, Q.coeff m * exponentialImpulse c lam (n + m) =
        c k * Q.eval (starRingEnd ℂ (lam k)) * (starRingEnd ℂ (lam k)) ^ n := by
    intro n
    simp only [exponentialImpulse_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin M,
        ∑ m ∈ Finset.range M, Q.coeff m * (c j * (starRingEnd ℂ (lam j)) ^ (n + m)) =
          c j * Q.eval (starRingEnd ℂ (lam j)) * (starRingEnd ℂ (lam j)) ^ n := fun j ↦ by
      rw [← hQ_sum (starRingEnd ℂ (lam j)), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_add]; ring
    simp_rw [hterm]
    refine Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ k) hk)
    have hzero : Q.eval (starRingEnd ℂ (lam j)) = 0 := by
      rw [hQ_eval]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) ?_
      simp
    rw [hzero, mul_zero, zero_mul]
  have hA_ne : c k * Q.eval (starRingEnd ℂ (lam k)) ≠ 0 := by
    refine mul_ne_zero (hc k) ?_
    rw [hQ_eval, Finset.prod_ne_zero_iff]
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp only [sub_ne_zero]
    exact ((starRingEnd ℂ).injective.comp hlam_inj).ne hjk.symm
  have hlim_sum : Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range M, Q.coeff m * exponentialImpulse c lam (n + m))
      atTop (𝓝 0) := by
    have hsum_aux : ∀ L : ℕ, Tendsto
        (fun n : ℕ ↦ ∑ m ∈ Finset.range L, Q.coeff m * exponentialImpulse c lam (n + m))
        atTop (𝓝 0) := fun L ↦ by
      induction L with
      | zero => simp
      | succ L ih =>
        simp_rw [Finset.sum_range_succ]
        have hL : Tendsto (fun n : ℕ ↦ Q.coeff L * exponentialImpulse c lam (n + L))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using
            ((tendsto_const_nhds (x := Q.coeff L)).mul (htend.comp (tendsto_add_atTop_nat L)) :
              Tendsto (fun n : ℕ ↦ Q.coeff L * exponentialImpulse c lam (n + L))
                atTop (𝓝 (Q.coeff L * 0)))
        simpa only [add_zero] using ih.add hL
    exact hsum_aux M
  have hlim_pow : Tendsto (fun n : ℕ ↦ (starRingEnd ℂ (lam k)) ^ n) atTop (𝓝 0) := by
    have hlim_mul : Tendsto
        (fun n : ℕ ↦ (c k * Q.eval (starRingEnd ℂ (lam k)))⁻¹ *
          (c k * Q.eval (starRingEnd ℂ (lam k)) * (starRingEnd ℂ (lam k)) ^ n))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (hlim_sum.congr hfilt)
    refine hlim_mul.congr fun n ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hA_ne, one_mul]
  have hlt : ‖lam k‖ < 1 := by
    by_contra! hge
    have hev : ∀ᶠ n : ℕ in atTop, ‖(starRingEnd ℂ (lam k)) ^ n‖ < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hlim_pow).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨n, hn⟩ := hev.exists
    rw [norm_pow, Complex.norm_conj] at hn
    linarith [one_le_pow₀ hge (n := n)]
  simpa only [Metric.mem_ball, dist_zero_right] using hlt

/-- BIBO stability (`h ∈ ℓ¹`) implies every pole `λ_k` of a minimal exponential impulse
response lies strictly inside the open unit disk `Metric.ball 0 1`. -/
theorem mem_ball_of_summable_exponentialImpulse {M : ℕ} {c lam : Fin M → ℂ}
    (hlam_inj : Function.Injective lam) (hc : ∀ k : Fin M, c k ≠ 0)
    (hsum : Summable fun n : ℕ ↦ ‖exponentialImpulse c lam n‖) :
    ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_of_tendsto_exponentialImpulse hlam_inj hc
    (tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_atTop_zero)

/-- Unilateral $\mathcal{Z}$-transform `𝒵[x](z) = ∑' n, x n * z ^ n`. -/
def zTransform (x : ℕ → ℂ) (z : ℂ) : ℂ := Complex.wienerSeries x z
theorem zTransform_def (x : ℕ → ℂ) (z : ℂ) : zTransform x z = Complex.wienerSeries x z := rfl

/-- Frequency-domain convolution `𝒵[h * u](z) = 𝒵[h](z) * 𝒵[u](z)` on `closedBall 0 1`. -/
theorem zTransform_causalConv {h u : ℕ → ℂ} (hh : Summable fun n : ℕ ↦ ‖h n‖)
    (hu : Summable fun n : ℕ ↦ ‖u n‖) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    zTransform (causalConv h u) z = zTransform h z * zTransform u z := by
  have hz1 : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  rw [zTransform_def, zTransform_def, zTransform_def, Complex.wienerSeries_def,
    Complex.wienerSeries_def, Complex.wienerSeries_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      (Complex.summable_norm_wienerSeries_term hh hz1)
      (Complex.summable_norm_wienerSeries_term hu hz1)]
  refine tsum_congr fun n ↦ ?_; rw [causalConv_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  calc h k * u (n - k) * z ^ n
      = h k * u (n - k) * (z ^ k * z ^ (n - k)) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    _ = h k * z ^ k * (u (n - k) * z ^ (n - k)) := by ring

/-- Rational $\mathcal{Z}$-transform formula on `Metric.closedBall (0 : ℂ) 1`. -/
theorem zTransform_exponentialImpulse_eq {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    zTransform (exponentialImpulse c lam) z =
      ∑ k : Fin M, c k / (1 - starRingEnd ℂ (lam k) * z) := by
  have hz1 : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hterm : ∀ k : Fin M, HasSum (fun n : ℕ ↦ c k * (starRingEnd ℂ (lam k) * z) ^ n)
      (c k / (1 - starRingEnd ℂ (lam k) * z)) := fun k ↦ by
    have hk1 : ‖lam k‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hlam k
    have hprod : ‖starRingEnd ℂ (lam k) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg (lam k), norm_nonneg z]
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hprod).mul_left (c k)
  have hsum := hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [zTransform_def, Complex.wienerSeries_def, ← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_; rw [exponentialImpulse_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_assoc]

/-- Rational transfer function `H ∈ TauCeti.HardySpace`. -/
def rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) : TauCeti.HardySpace :=
  Complex.wienerToHardySpace (exponentialImpulse c lam)
    (summable_norm_exponentialImpulse c lam hlam)
theorem rationalTransfer_def {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalTransfer c lam hlam = Complex.wienerToHardySpace (exponentialImpulse c lam)
      (summable_norm_exponentialImpulse c lam hlam) := rfl

/-- Expansion of `rationalTransfer c lam hlam` in Szegő reproducing kernels. -/
theorem rationalTransfer_eq_sum_reproducingKernel {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalTransfer c lam hlam =
      ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩ := by
  apply TauCeti.hardyBasis.repr.injective; ext n
  rw [rationalTransfer_def, Complex.hardyBasis_repr_wienerToHardySpace, exponentialImpulse_apply,
    map_sum, lp.coeFn_sum]
  simp only [Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.HardySpace.hardyBasis_repr_reproducingKernel]

/-- Disk function of `rationalTransfer c lam hlam` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem diskFunction_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (rationalTransfer c lam hlam).diskFunction z =
      ∑ k : Fin M, c k / (1 - starRingEnd ℂ (lam k) * z) := by
  rw [rationalTransfer_def, Complex.diskFunction_wienerToHardySpace, ← zTransform_def,
    zTransform_exponentialImpulse_eq c lam hlam hz]

/-- Every rational transfer function belongs to `TauCeti.modelSpace lam hlam`. -/
theorem rationalTransfer_mem_modelSpace {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalTransfer c lam hlam ∈ TauCeti.modelSpace lam hlam := by
  rw [rationalTransfer_eq_sum_reproducingKernel]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (TauCeti.reproducingKernel_mem_modelSpace lam hlam k)

/-- The boundary `L²` representative of `rationalTransfer` agrees a.e. on `UnitAddCircle`
with the partial-fraction sum evaluated on `AddCircle.toCircle t`. -/
theorem rationalTransfer_ae_eq_boundary {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    ((rationalTransfer c lam hlam : TauCeti.HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦
        ∑ k : Fin M, c k / (1 - starRingEnd ℂ (lam k) * (AddCircle.toCircle t : ℂ)) := by
  let μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
  let L2T := Lp ℂ 2 μT
  let a := exponentialImpulse c lam
  let φ : ℕ → C(UnitAddCircle, ℂ) := fun n ↦ a n • fourier (T := 1) (n : ℤ)
  have hφ_sum : Summable φ :=
    ((summable_norm_exponentialImpulse c lam hlam).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by simpa only [φ, norm_smul, fourier_norm, mul_one] using le_rfl).of_norm
  have hF_sum : HasSum (fun n : ℕ ↦ a n • (TauCeti.hardyBasis n : L2T))
      (ContinuousMap.toLp 2 μT ℂ (∑' n : ℕ, φ n)) :=
    ((ContinuousMap.toLp 2 μT ℂ).hasSum (Summable.hasSum hφ_sum)).congr_fun fun n ↦ by
      simp only [φ, map_smul, TauCeti.coe_hardyBasis, coe_fourierBasis]; rfl
  have hR_sum : HasSum (fun n : ℕ ↦ a n • (TauCeti.hardyBasis n : L2T))
      ((rationalTransfer c lam hlam : TauCeti.HardySpace) : L2T) :=
    (TauCeti.hardySubmodule.subtypeL.hasSum
      (TauCeti.hardyBasis.hasSum_repr (rationalTransfer c lam hlam))).congr_fun fun n ↦ by
      simp only [Submodule.subtypeL_apply, SetLike.val_smul, rationalTransfer_def,
        Complex.hardyBasis_repr_wienerToHardySpace, a]
  rw [hR_sum.unique hF_sum]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (∑' n : ℕ, φ n)] with t ht
  rw [ht, ← ContinuousMap.tsum_apply hφ_sum t]
  have ht_mem : (AddCircle.toCircle t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]
  rw [show (∑' n : ℕ, φ n t) = zTransform a (AddCircle.toCircle t : ℂ) from by
      rw [zTransform_def, Complex.wienerSeries_def]
      exact tsum_congr fun n ↦ by
        simp only [φ, ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, natCast_zsmul,
          AddCircle.toCircle_nsmul, Circle.coe_pow],
    zTransform_exponentialImpulse_eq c lam hlam ht_mem]

/-- The boundary `L²` representative of `rationalTransfer` agrees a.e. with
`(rationalTransfer c lam hlam).diskFunction (AddCircle.toCircle t : ℂ)`. -/
theorem rationalTransfer_ae_eq_diskFunction_circle {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    ((rationalTransfer c lam hlam : TauCeti.HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦
        (rationalTransfer c lam hlam).diskFunction (AddCircle.toCircle t : ℂ) := by
  filter_upwards [rationalTransfer_ae_eq_boundary c lam hlam] with t ht
  have ht_mem : (AddCircle.toCircle t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]
  rw [ht, diskFunction_rationalTransfer c lam hlam ht_mem]

private lemma periodic_circle_fourier_integrand (g : ℂ → ℂ) (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦
      g (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (k : ℂ) * θ)) (2 * Real.pi) := by
  intro θ; dsimp only
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_add, Complex.exp_add,
    show Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
      simp [mul_comm Complex.I, Complex.exp_two_pi_mul_I],
    show Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 by
      rw [show -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (-k), mul_one, mul_one]

/-- Inner product against `TauCeti.hardyBasis n` as a `[0, 2π]` interval integral. -/
theorem hardyBasis_inner_eq_intervalIntegral (f : TauCeti.HardySpace) (g : ℂ → ℂ)
    (hfg : (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ g (AddCircle.toCircle t : ℂ)) (n : ℕ) :
    ⟪TauCeti.hardyBasis n, f⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (n : ℂ) * θ) := by
  rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr, fourierCoeff_congr_ae hfg]
  exact TauCeti.fourierCoeff_ofContinuous_eq_intervalIntegral g (n : ℤ)

/-- Inner product against `TauCeti.hardyBasis n` as a `[-π, π]` interval integral. -/
theorem hardyBasis_inner_eq_intervalIntegral_symm (f : TauCeti.HardySpace) (g : ℂ → ℂ)
    (hfg : (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ g (AddCircle.toCircle t : ℂ)) (n : ℕ) :
    ⟪TauCeti.hardyBasis n, f⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      g (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (n : ℂ) * θ) := by
  rw [hardyBasis_inner_eq_intervalIntegral f g hfg n]; congr 1
  have hper := (periodic_circle_fourier_integrand g (n : ℤ)).intervalIntegral_add_eq (-Real.pi) 0
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [hpi, zero_add, Int.cast_natCast] using hper.symm

/-- Contour-integral identity for `fourierCoeff` on the unit circle with measure `dz / z`. -/
theorem fourierCoeff_continuous_circle_eq_contour (g : ℂ → ℂ) (n : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (Complex.exp (Complex.I * θ)) * starRingEnd ℂ ((Complex.exp (Complex.I * θ)) ^ n) *
          (Complex.exp (Complex.I * θ))⁻¹ * (Complex.I * Complex.exp (Complex.I * θ)) =
      fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t : ℂ)) (n : ℤ) := by
  rw [TauCeti.fourierCoeff_ofContinuous_eq_intervalIntegral]
  have hint : (fun θ : ℝ ↦
      g (Complex.exp (Complex.I * θ)) * starRingEnd ℂ ((Complex.exp (Complex.I * θ)) ^ n) *
        (Complex.exp (Complex.I * θ))⁻¹ * (Complex.I * Complex.exp (Complex.I * θ))) =
      fun θ : ℝ ↦ Complex.I *
        (g (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ)) := by
    funext θ
    have hconj : starRingEnd ℂ ((Complex.exp (Complex.I * θ)) ^ n) =
        Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ) := by
      rw [map_pow, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hconj, show g (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ) *
        (Complex.exp (Complex.I * θ))⁻¹ * (Complex.I * Complex.exp (Complex.I * θ)) =
        Complex.I * (g (Complex.exp (Complex.I * θ)) *
          Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ)) *
          ((Complex.exp (Complex.I * θ))⁻¹ * Complex.exp (Complex.I * θ)) by ring,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rw [hint, intervalIntegral.integral_const_mul, mul_inv, mul_assoc]
  congr 1; rw [← mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
/-- Cauchy-contour `∮` form of `fourierCoeff_continuous_circle_eq_contour`. -/
theorem two_pi_I_inv_circleIntegral_eq_fourierCoeff (g : ℂ → ℂ) (n : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(0, 1), g z * starRingEnd ℂ (z ^ n) * z⁻¹) =
      fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t : ℂ)) (n : ℤ) := by
  rw [← fourierCoeff_continuous_circle_eq_contour g n]; congr 1; rw [circleIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [deriv_circleMap, circleMap, zero_add, Complex.ofReal_one, one_mul,
    mul_comm (θ : ℂ) Complex.I, smul_eq_mul]; ring
/-- The `n`-th Hardy coefficient of `rationalTransfer` equals `∑ k, c k * conj(lam k)^n`. -/
theorem inner_hardyBasis_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ⟪TauCeti.hardyBasis n, rationalTransfer c lam hlam⟫_ℂ =
      ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ n := by
  rw [← HilbertBasis.repr_apply_apply, rationalTransfer_def,
    Complex.hardyBasis_repr_wienerToHardySpace, exponentialImpulse_apply]
/-- Unit-circle contour-integral Fourier coefficient identity for `rationalTransfer c lam hlam`
with `z⁻¹`. -/
theorem contour_rationalTransfer_eq_exponentialImpulse {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(0, 1),
        (rationalTransfer c lam hlam).diskFunction z * starRingEnd ℂ (z ^ n) * z⁻¹) =
      ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ n := by
  rw [two_pi_I_inv_circleIntegral_eq_fourierCoeff,
    ← fourierCoeff_congr_ae (rationalTransfer_ae_eq_diskFunction_circle c lam hlam),
    ← TauCeti.hardyBasis_repr, HilbertBasis.repr_apply_apply, inner_hardyBasis_rationalTransfer]
/-- Counterexample showing that omitting `z⁻¹` in the unit-circle contour Fourier integral yields
`0 ≠ 1` for `n = 0` on `f(z) = (1 - (1 / 2) z)⁻¹`. -/
theorem eq_fcoeff_unrepaired_counterexample :
    let lam : Fin 1 → ℂ := ![1 / 2]
    let c : Fin 1 → ℂ := ![1]
    have hlam : ∀ k : Fin 1, lam k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
      fin_cases k; simp only [Metric.mem_ball, dist_zero_right, lam]; norm_num
    (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        (∮ z in C(0, 1), (rationalTransfer c lam hlam).diskFunction z * starRingEnd ℂ (z ^ 0)) = 0 ∧
      ⟪TauCeti.hardyBasis 0, rationalTransfer c lam hlam⟫_ℂ = 1 := by
  intro lam c hlam; refine ⟨?_, ?_⟩
  · have hcong : (∮ z in C(0, 1), (rationalTransfer c lam hlam).diskFunction z *
        starRingEnd ℂ (z ^ 0)) = ∮ z in C(0, 1), (1 - (1 / 2 : ℂ) * z)⁻¹ := by
      refine circleIntegral.integral_congr zero_le_one fun z hz ↦ ?_
      rw [pow_zero, map_one, mul_one,
        diskFunction_rationalTransfer c lam hlam (Metric.sphere_subset_closedBall hz)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Matrix.cons_val_zero, div_eq_mul_inv, one_mul, c, lam]; rw [map_inv₀, map_ofNat]
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - (1 / 2 : ℂ) * z)⁻¹)
        (Metric.closedBall 0 1) := by
      refine ((differentiableOn_const 1).sub
        ((differentiableOn_const _).mul differentiableOn_id)).inv fun z hz h0 ↦ ?_
      have hz1 : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      have hnorm : ‖(1 / 2 : ℂ)‖ * ‖z‖ = 1 := by
        rw [← norm_mul, (sub_eq_zero.mp h0).symm, norm_one]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf] at hnorm; linarith
    rw [hcong, Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      Set.countable_empty hdiff.continuousOn (fun z hz ↦
        hdiff.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)), mul_zero]
  · rw [inner_hardyBasis_rationalTransfer]; simp [c]
end SISOAndZTransform

section BackwardShift
/-- Each Szegő kernel `r_w` is an eigenvector of `TauCeti.hardyBackwardShift`. -/
theorem hardyBackwardShift_reproducingKernel {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.hardyBackwardShift (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩) =
      starRingEnd ℂ w • TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩ := by
  rw [← TauCeti.HardySpace.genSzegoKernel_zero ⟨w, hw⟩]
  exact TauCeti.hardyBackwardShift_genSzegoKernel_zero ⟨w, hw⟩
/-- Backward shift difference-quotient formula on `Metric.ball 0 1` via `dslope`. -/
theorem diskFunction_hardyBackwardShift_eq_dslope (f : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.hardyBackwardShift f).diskFunction z =
      if z = 0 then deriv f.diskFunction 0 else (f.diskFunction z - f.diskFunction 0) / z := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hdslope : (TauCeti.hardyBackwardShift f).diskFunction z = dslope f.diskFunction 0 z := by
    rcases eq_or_ne z 0 with rfl | hne
    · rw [dslope_same]
      have hlim_slope := hasDerivAt_iff_tendsto_slope.mp
        (f.differentiableOn_diskFunction.hasDerivAt (isOpen_ball.mem_nhds h0_mem))
      have hlim_shift : Tendsto (TauCeti.hardyBackwardShift f).diskFunction (𝓝[≠] 0)
          (𝓝 ((TauCeti.hardyBackwardShift f).diskFunction 0)) :=
        ((TauCeti.hardyBackwardShift f).differentiableOn_diskFunction.continuousOn.continuousAt
          (isOpen_ball.mem_nhds h0_mem)).continuousWithinAt
      have hev : (TauCeti.hardyBackwardShift f).diskFunction =ᶠ[𝓝[≠] 0] slope f.diskFunction 0 := by
        refine eventually_nhdsWithin_iff.mpr ?_
        filter_upwards [isOpen_ball.mem_nhds h0_mem] with w hw hwne
        have hshift := TauCeti.diskFunction_hardyBackwardShift f (mem_ball_zero_iff.mp hw)
        rw [slope_def_field, sub_zero]; exact (eq_div_iff hwne).mpr (by rw [mul_comm]; exact hshift)
      exact tendsto_nhds_unique hlim_shift (hlim_slope.congr' hev.symm)
    · rw [dslope_of_ne f.diskFunction hne, slope_def_field, sub_zero]
      exact (eq_div_iff hne).mpr (by
        rw [mul_comm]; exact TauCeti.diskFunction_hardyBackwardShift f (mem_ball_zero_iff.mp hz))
  rw [hdslope]; split_ifs with h0
  · subst h0; exact dslope_same _ _
  · rw [dslope_of_ne _ h0, slope_def_field, sub_zero]
/-- Action of `TauCeti.hardyBackwardShift` on `rationalTransfer c lam hlam`. -/
theorem hardyBackwardShift_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.hardyBackwardShift (rationalTransfer c lam hlam) =
      ∑ k : Fin M, (c k * starRingEnd ℂ (lam k)) •
        TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩ := by
  rw [rationalTransfer_eq_sum_reproducingKernel, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, hardyBackwardShift_reproducingKernel (hlam k), smul_smul]
end BackwardShift

section MeanEvaluation

/-- Boundary mean evaluation functional `𝔉 f = f.diskFunction 0`. -/
def meanEval : TauCeti.HardySpace →ₗ[ℂ] ℂ :=
  (TauCeti.HardySpace.diskEvaluation ⟨0, Metric.mem_ball_self zero_lt_one⟩).toLinearMap
theorem meanEval_def : meanEval =
    (TauCeti.HardySpace.diskEvaluation ⟨0, Metric.mem_ball_self zero_lt_one⟩).toLinearMap := rfl
@[simp] theorem meanEval_apply (f : TauCeti.HardySpace) : meanEval f = f.diskFunction 0 :=
  TauCeti.HardySpace.diskEvaluation_apply ⟨0, Metric.mem_ball_self zero_lt_one⟩ f

/-- `meanEval f` equals the `0`-th Hardy Fourier inner product `⟪hardyBasis 0, f⟫_ℂ`. -/
theorem meanEval_eq_inner_hardyBasis_zero (f : TauCeti.HardySpace) :
    meanEval f = ⟪TauCeti.hardyBasis 0, f⟫_ℂ := by
  rw [meanEval_apply, TauCeti.HardySpace.diskFunction_apply_zero, ← Nat.cast_zero,
    ← TauCeti.hardyBasis_repr, HilbertBasis.repr_apply_apply]

theorem meanEval_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    meanEval (TauCeti.HardySpace.reproducingKernel w) = 1 := by
  rw [meanEval_apply, TauCeti.HardySpace.diskFunction_reproducingKernel w (by simp)]; simp

/-- Circle-integral formula for `meanEval f` over `[-π, π]`. -/
theorem meanEval_of_continuous_circle (f : TauCeti.HardySpace) (g : ℂ → ℂ)
    (hfg : (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ g (AddCircle.toCircle t : ℂ)) :
    meanEval f =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, g (Complex.exp (Complex.I * θ)) := by
  rw [meanEval_eq_inner_hardyBasis_zero, hardyBasis_inner_eq_intervalIntegral_symm f g hfg 0]
  simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]

/-- `meanEval` on a rational transfer function sums its linear coefficients. -/
theorem meanEval_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    meanEval (rationalTransfer c lam hlam) = ∑ k : Fin M, c k := by
  rw [rationalTransfer_eq_sum_reproducingKernel, map_sum]
  simp only [map_smul, meanEval_reproducingKernel, smul_eq_mul, mul_one]

private lemma hardyBackwardShift_pow_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (m : ℕ) :
    (TauCeti.hardyBackwardShift ^ m) (rationalTransfer c lam hlam) =
      rationalTransfer (fun k ↦ c k * (starRingEnd ℂ (lam k)) ^ m) lam hlam := by
  apply TauCeti.hardyBasis.repr.injective; ext n
  have hpow : ∀ k n : ℕ, ∀ f : TauCeti.HardySpace,
      TauCeti.hardyBasis.repr ((TauCeti.hardyBackwardShift ^ k) f) n =
        TauCeti.hardyBasis.repr f (n + k) := fun k ↦ by
    induction k with
    | zero => intro n f; simp
    | succ k ih =>
      intro n f
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        TauCeti.hardyBasis_repr_hardyBackwardShift, ih (n + 1) f, add_assoc, add_comm 1 k]
  rw [hpow m n, rationalTransfer_def, rationalTransfer_def,
    Complex.hardyBasis_repr_wienerToHardySpace, Complex.hardyBasis_repr_wienerToHardySpace]
  simp only [exponentialImpulse_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring

/-- Iterated backward-shift moment `meanEval ((S^* ^ m) H)`. -/
theorem meanEval_hardyBackwardShift_pow_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (m : ℕ) :
    meanEval ((TauCeti.hardyBackwardShift ^ m) (rationalTransfer c lam hlam)) =
      ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ m := by
  rw [hardyBackwardShift_pow_rationalTransfer, meanEval_rationalTransfer]

/-- Normalized boundary-integral formula for the iterated backward-shift moments:
`(2π)⁻¹ ∫_{-π}^π ((S^* ^ m) H)(e^{iθ}) dθ = ∑ k, c k * conj(lam k)^m`. -/
theorem meanEval_hardyBackwardShift_pow_rationalTransfer_eq_intervalIntegral {M : ℕ}
    (c lam : Fin M → ℂ) (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (m : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ((TauCeti.hardyBackwardShift ^ m) (rationalTransfer c lam hlam)).diskFunction
          (Complex.exp (Complex.I * θ)) =
      ∑ k : Fin M, c k * (starRingEnd ℂ (lam k)) ^ m := by
  rw [hardyBackwardShift_pow_rationalTransfer, ← meanEval_of_continuous_circle _ _
      (rationalTransfer_ae_eq_diskFunction_circle _ lam hlam), meanEval_rationalTransfer]

/-- Counterexample refuting an extra `(2π)⁻¹` factor on the iterated shift boundary integral. -/
theorem line333_unrepaired_counterexample :
    let lam : Fin 1 → ℂ := ![0]
    let c : Fin 1 → ℂ := ![1]
    have hlam : ∀ k : Fin 1, lam k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
      fin_cases k; simp [lam]
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ((TauCeti.hardyBackwardShift ^ 0) (rationalTransfer c lam hlam)).diskFunction
          (Complex.exp (Complex.I * θ)) = 1 ∧
      (2 * Real.pi : ℂ)⁻¹ * ∑ k : Fin 1, c k * (starRingEnd ℂ (lam k)) ^ 0 ≠ 1 := by
  intro lam c hlam; refine ⟨?_, ?_⟩
  · simpa [c, lam] using
      meanEval_hardyBackwardShift_pow_rationalTransfer_eq_intervalIntegral c lam hlam 0
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero,
      pow_zero, mul_one, Finset.sum_singleton, c]
    intro h
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) = (1 : ℝ) := by push_cast; exact inv_eq_one.mp h
    linarith [Complex.ofReal_injective h2pi, Real.two_le_pi]

end MeanEvaluation

section GROPConnection

/-- Szegő reproducing kernel Prony atom `r_{lam k}` in `TauCeti.HardySpace`. -/
def modelKernelAtom {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (k : Fin M) : TauCeti.HardySpace :=
  TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩
theorem modelKernelAtom_def {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (k : Fin M) :
    modelKernelAtom lam hlam k = TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩ := rfl

/-- Distinct mirror-image poles in `ball 0 1` yield linearly independent Szegő kernel atoms. -/
theorem modelKernelAtom_linearIndependent {M : ℕ} {lam : Fin M → ℂ}
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam) :
    LinearIndependent ℂ (modelKernelAtom lam hlam) :=
  TauCeti.linearIndependent_reproducingKernel hlam hlam_inj

/-- For injective `lam`, `signalSpace (modelKernelAtom lam hlam)` equals
`TauCeti.modelSpace lam hlam`. -/
theorem signalSpace_modelKernelAtom_eq_modelSpace {M : ℕ} {lam : Fin M → ℂ}
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam) :
    signalSpace (modelKernelAtom lam hlam) = TauCeti.modelSpace lam hlam := by
  rw [signalSpace_def]; exact (TauCeti.modelSpace_eq_span_reproducingKernel hlam hlam_inj).symm

/-- Every `rationalTransfer c lam hlam` lies in `signalSpace (modelKernelAtom lam hlam)`. -/
theorem rationalTransfer_mem_signalSpace {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalTransfer c lam hlam ∈ signalSpace (modelKernelAtom lam hlam) := by
  rw [rationalTransfer_eq_sum_reproducingKernel]
  exact sum_smul_mem_signalSpace (modelKernelAtom lam hlam) c

/-- Rational transfer function in `signalSpace (modelKernelAtom lam hlam)`. -/
def rationalTransferAtom {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    signalSpace (modelKernelAtom lam hlam) :=
  ⟨rationalTransfer c lam hlam, rationalTransfer_mem_signalSpace c lam hlam⟩

/-- Expansion of `rationalTransferAtom c lam hlam` in `atom (modelKernelAtom lam hlam)`. -/
theorem rationalTransferAtom_eq_sum {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalTransferAtom c lam hlam = ∑ k : Fin M, c k • atom (modelKernelAtom lam hlam) k :=
  Subtype.ext (by
    change rationalTransfer c lam hlam = ((∑ k : Fin M, c k • atom (modelKernelAtom lam hlam) k :
      signalSpace (modelKernelAtom lam hlam)) : TauCeti.HardySpace)
    rw [sum_smul_atom_coe, rationalTransfer_eq_sum_reproducingKernel]; rfl)

/-- Restriction of `TauCeti.hardyBackwardShift` to `signalSpace (modelKernelAtom lam hlam)`. -/
def rationalBackwardOp {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    signalSpace (modelKernelAtom lam hlam) →ₗ[ℂ] signalSpace (modelKernelAtom lam hlam) :=
  LinearMap.restrict TauCeti.hardyBackwardShift.toLinearMap
    (signalSpace_invariant_generator (v := modelKernelAtom lam hlam)
      TauCeti.hardyBackwardShift.toLinearMap (starRingEnd ℂ ∘ lam)
      fun k ↦ hardyBackwardShift_reproducingKernel (hlam k))
theorem rationalBackwardOp_def {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalBackwardOp lam hlam = LinearMap.restrict TauCeti.hardyBackwardShift.toLinearMap
      (signalSpace_invariant_generator (v := modelKernelAtom lam hlam)
        TauCeti.hardyBackwardShift.toLinearMap (starRingEnd ℂ ∘ lam)
        fun k ↦ hardyBackwardShift_reproducingKernel (hlam k)) := rfl
@[simp] theorem rationalBackwardOp_coe {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1)
    (f : signalSpace (modelKernelAtom lam hlam)) :
    (rationalBackwardOp lam hlam f : TauCeti.HardySpace) =
      TauCeti.hardyBackwardShift (f : TauCeti.HardySpace) := rfl
@[simp] theorem rationalBackwardOp_pow_coe {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (m : ℕ)
    (f : signalSpace (modelKernelAtom lam hlam)) :
    ((rationalBackwardOp lam hlam ^ m) f : TauCeti.HardySpace) =
      (TauCeti.hardyBackwardShift ^ m) (f : TauCeti.HardySpace) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, rationalBackwardOp_coe, ih]
/-- `rationalBackwardOp lam hlam` is a GOP iteration operator with symbol `starRingEnd ℂ`. -/
theorem isIterationOp_rationalBackwardOp {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    IsIterationOp lam (starRingEnd ℂ) (rationalBackwardOp lam hlam) :=
  ⟨(starRingEnd ℂ).injective.injOn, fun k ↦
    Subtype.ext (hardyBackwardShift_reproducingKernel (hlam k))⟩
/-- Canonical evaluation scheme `m ↦ meanEval ∘ (rationalBackwardOp ^ m)`. -/
def rationalEvalScheme {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    ℕ → signalSpace (modelKernelAtom lam hlam) →ₗ[ℂ] ℂ :=
  canonicalEvalScheme (meanEval.comp (signalSpace (modelKernelAtom lam hlam)).subtype)
    (rationalBackwardOp lam hlam)
theorem rationalEvalScheme_def {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalEvalScheme lam hlam = canonicalEvalScheme
      (meanEval.comp (signalSpace (modelKernelAtom lam hlam)).subtype)
      (rationalBackwardOp lam hlam) := rfl
@[simp] theorem rationalEvalScheme_apply {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (m : ℕ)
    (f : signalSpace (modelKernelAtom lam hlam)) :
    rationalEvalScheme lam hlam m f =
      meanEval ((TauCeti.hardyBackwardShift ^ m) (f : TauCeti.HardySpace)) := by
  rw [rationalEvalScheme_def, canonicalEvalScheme_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, rationalBackwardOp_pow_coe]

/-- Admissibility of `rationalEvalScheme lam hlam` for injective `lam : Fin M → B(0, 1)`. -/
theorem isAdmissibleEvalScheme_rational {M : ℕ} {lam : Fin M → ℂ}
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam) :
    IsAdmissibleEvalScheme (modelKernelAtom lam hlam) (rationalEvalScheme lam hlam) :=
  isAdmissibleEvalScheme_canonical hlam_inj (isIterationOp_rationalBackwardOp lam hlam)
    (meanEval.comp (signalSpace (modelKernelAtom lam hlam)).subtype)
    fun k ↦ by simp [modelKernelAtom_def]

/-- Rational Hankel matrix `𝓧_{N, M-1}` with entries `meanEval ((S^* ^ (m + j)) H)`. -/
def rationalHankelMatrix (M N : ℕ) (H : TauCeti.HardySpace) : Matrix (Fin (N + 1)) (Fin M) ℂ :=
  Matrix.of fun m j ↦ meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + j.1)) H)
theorem rationalHankelMatrix_def (M N : ℕ) (H : TauCeti.HardySpace) :
    rationalHankelMatrix M N H =
      Matrix.of fun m j ↦ meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + j.1)) H) := rfl
@[simp] theorem rationalHankelMatrix_apply (M N : ℕ) (H : TauCeti.HardySpace)
    (m : Fin (N + 1)) (j : Fin M) :
    rationalHankelMatrix M N H m j = meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + j.1)) H) := rfl
/-- `samplingMatrixRect` for `rationalEvalScheme` and `rationalBackwardOp` equals
`rationalHankelMatrix`. -/
theorem samplingMatrixRect_rational_eq_rationalHankelMatrix {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (N : ℕ)
    (H : signalSpace (modelKernelAtom lam hlam)) :
    samplingMatrixRect (rationalEvalScheme lam hlam) (rationalBackwardOp lam hlam) N H =
      rationalHankelMatrix M N (H : TauCeti.HardySpace) := by
  ext m j
  rw [samplingMatrixRect_apply, rationalEvalScheme_apply, rationalBackwardOp_pow_coe,
    rationalHankelMatrix_apply, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← pow_add]
/-- GROP uniqueness in `TauCeti.modelSpace lam hlam` for `M ≤ N + 1`. -/
theorem rational_gop_unique {M : ℕ} {lam : Fin M → ℂ}
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    {N : ℕ} (hN : M ≤ N + 1) {H₁ H₂ : TauCeti.HardySpace}
    (hH₁ : H₁ ∈ TauCeti.modelSpace lam hlam) (hH₂ : H₂ ∈ TauCeti.modelSpace lam hlam)
    (h : rationalHankelMatrix M N H₁ = rationalHankelMatrix M N H₂) : H₁ = H₂ := by
  have hmem₁ : H₁ ∈ signalSpace (modelKernelAtom lam hlam) :=
    (signalSpace_modelKernelAtom_eq_modelSpace hlam hlam_inj).symm ▸ hH₁
  have hmem₂ : H₂ ∈ signalSpace (modelKernelAtom lam hlam) :=
    (signalSpace_modelKernelAtom_eq_modelSpace hlam hlam_inj).symm ▸ hH₂
  have hsamp : samplingMatrixRect (rationalEvalScheme lam hlam) (rationalBackwardOp lam hlam) N
        ⟨H₁, hmem₁⟩ = samplingMatrixRect (rationalEvalScheme lam hlam)
        (rationalBackwardOp lam hlam) N ⟨H₂, hmem₂⟩ := by
    rw [samplingMatrixRect_rational_eq_rationalHankelMatrix,
      samplingMatrixRect_rational_eq_rationalHankelMatrix, h]
  exact congrArg Subtype.val <| gop_unique (modelKernelAtom_linearIndependent hlam hlam_inj)
    hlam_inj (isIterationOp_rationalBackwardOp lam hlam)
    (isAdmissibleEvalScheme_rational hlam hlam_inj) hN hsamp
private lemma rational_hankel_rhs_eq {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (N : ℕ) :
    -(fun m : Fin (N + 1) ↦ rationalEvalScheme lam hlam m.1
        ((rationalBackwardOp lam hlam ^ M) (rationalTransferAtom c lam hlam))) =
      -(fun m : Fin (N + 1) ↦
        meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + M)) (rationalTransfer c lam hlam))) := by
  ext m; simp [rationalTransferAtom, rationalBackwardOp_pow_coe, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def, ← pow_add]
/-- Rational Hankel linear system for the rational Prony polynomial `pronyPoly lam (starRingEnd ℂ)`.
-/
theorem rational_hankel_eq {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (N : ℕ) :
    rationalHankelMatrix M N (rationalTransfer c lam hlam) *ᵥ
        (fun k : Fin M ↦ (pronyPoly lam (starRingEnd ℂ)).coeff k.1) =
      -(fun m : Fin (N + 1) ↦
        meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + M)) (rationalTransfer c lam hlam))) := by
  have h := hankel_mulVec_pronyPoly (rationalEvalScheme lam hlam)
    (isIterationOp_rationalBackwardOp lam hlam) N (rationalTransferAtom c lam hlam)
  rw [samplingMatrixRect_rational_eq_rationalHankelMatrix, rational_hankel_rhs_eq] at h; exact h
/-- Unique recovery of `pronyPoly lam (starRingEnd ℂ)` from the rational Hankel system when all
residues `c k ≠ 0` and `M ≤ N + 1`. -/
theorem rational_hankel_unique_solution {M : ℕ} {c lam : Fin M → ℂ}
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    (hc : ∀ k : Fin M, c k ≠ 0) {N : ℕ} (hN : M ≤ N + 1) {q : Fin M → ℂ}
    (hq : rationalHankelMatrix M N (rationalTransfer c lam hlam) *ᵥ q =
      -(fun m : Fin (N + 1) ↦
        meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + M)) (rationalTransfer c lam hlam)))) :
    q = fun k : Fin M ↦ (pronyPoly lam (starRingEnd ℂ)).coeff k.1 := by
  refine hankel_unique_solution (rationalTransferAtom_eq_sum c lam hlam) hc hlam_inj
    (isIterationOp_rationalBackwardOp lam hlam) (isAdmissibleEvalScheme_rational hlam hlam_inj)
    hN ?_
  rw [samplingMatrixRect_rational_eq_rationalHankelMatrix, rational_hankel_rhs_eq]; exact hq
/-- Residue Vandermonde equation: choosing `ω = Pi.single 0 1` yields
`(samplingMatrixRect ...)ᵀ *ᵥ Pi.single 0 1 = (Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ *ᵥ c`. -/
theorem rational_vandermonde_eq {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (N : ℕ) :
    (samplingMatrixRect (rationalEvalScheme lam hlam) (rationalBackwardOp lam hlam) N
        (rationalTransferAtom c lam hlam))ᵀ *ᵥ (Pi.single 0 (1 : ℂ) : Fin (N + 1) → ℂ) =
      (Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ *ᵥ c := by
  classical
  rw [vandermonde_eq_transpose_samplingMatrixRect_mulVec (rationalEvalScheme lam hlam)
    (isIterationOp_rationalBackwardOp lam hlam) N (rationalTransferAtom_eq_sum c lam hlam)
    (Pi.single 0 (1 : ℂ) : Fin (N + 1) → ℂ)]
  congr 1; ext k
  have h0 : ∑ m : Fin (N + 1), (Pi.single 0 (1 : ℂ) : Fin (N + 1) → ℂ) m *
        rationalEvalScheme lam hlam m.1 (atom (modelKernelAtom lam hlam) k) = 1 := by
    rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [modelKernelAtom_def]
  rw [h0, mul_one]
/-- Explicit right-hand side of the residue Vandermonde system: multiplying the transposed
rectangular sampling matrix by `Pi.single 0 1` yields the backward-shift moments
`j ↦ meanEval ((S^* ^ j) H)`. -/
theorem rational_vandermonde_rhs {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (N : ℕ) :
    (samplingMatrixRect (rationalEvalScheme lam hlam) (rationalBackwardOp lam hlam) N
        (rationalTransferAtom c lam hlam))ᵀ *ᵥ (Pi.single 0 (1 : ℂ) : Fin (N + 1) → ℂ) =
      fun j : Fin M ↦ meanEval ((TauCeti.hardyBackwardShift ^ j.1) (rationalTransfer c lam hlam))
        := by
  classical
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [rationalTransferAtom]
/-- Unique recovery of the residues `c` from the residue Vandermonde system. -/
theorem existsUnique_residues_of_rational_vandermonde {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    (N : ℕ) :
    ∃! c' : Fin M → ℂ,
      (Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ *ᵥ c' =
        (samplingMatrixRect (rationalEvalScheme lam hlam) (rationalBackwardOp lam hlam) N
          (rationalTransferAtom c lam hlam))ᵀ *ᵥ (Pi.single 0 (1 : ℂ) : Fin (N + 1) → ℂ) := by
  classical
  refine ⟨c, (rational_vandermonde_eq c lam hlam N).symm, fun c' hc' ↦ ?_⟩
  rw [rational_vandermonde_eq] at hc'
  have hdet : ((Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ((starRingEnd ℂ).injective.comp hlam_inj)
  exact Matrix.mulVec_injective_of_det_ne_zero hdet hc'

/-- Direct square `M × M` residue Vandermonde system recovering the residues `c` from the
backward-shift moments `j ↦ meanEval ((S^* ^ j) H)`. -/
theorem existsUnique_residues_of_rational_vandermonde_eq {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam) :
    ∃! c' : Fin M → ℂ,
      (Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ *ᵥ c' =
        fun j : Fin M ↦ meanEval ((TauCeti.hardyBackwardShift ^ j.1) (rationalTransfer c lam hlam))
        := by
  rw [← rational_vandermonde_rhs c lam hlam 0]
  exact existsUnique_residues_of_rational_vandermonde c lam hlam hlam_inj 0

end GROPConnection

section TwoPoleWitness

/-- Concrete 2-pole mirror-image pole tuple `![1/4, -1/3]` inside `Metric.ball (0 : ℂ) 1`. -/
def twoPolePoles : Fin 2 → ℂ := ![1 / 4, -1 / 3]
/-- Concrete 2-pole residue tuple `![1, 2]`. -/
def twoPoleCoeffs : Fin 2 → ℂ := ![1, 2]
/-- Both poles `1 / 4` and `-1 / 3` lie strictly inside the open unit disk. -/
theorem twoPolePoles_mem_ball (k : Fin 2) : twoPolePoles k ∈ Metric.ball (0 : ℂ) 1 := by
  fin_cases k <;> simp only [twoPolePoles, Metric.mem_ball, dist_zero_right] <;> norm_num
/-- The 2-pole tuple `![1/4, -1/3]` is injective. -/
theorem twoPolePoles_injective : Function.Injective twoPolePoles := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [twoPolePoles] at hij ⊢ <;> norm_num at hij
/-- Non-degenerate 2-pole rational SISO LTI transfer function in `TauCeti.HardySpace`. -/
def twoPoleTransfer : TauCeti.HardySpace :=
  rationalTransfer twoPoleCoeffs twoPolePoles twoPolePoles_mem_ball
/-- `twoPoleTransfer` belongs to the 2-pole model space `TauCeti.modelSpace`. -/
theorem twoPoleTransfer_mem_modelSpace :
    twoPoleTransfer ∈ TauCeti.modelSpace twoPolePoles twoPolePoles_mem_ball :=
  rationalTransfer_mem_modelSpace twoPoleCoeffs twoPolePoles twoPolePoles_mem_ball
/-- The canonical rational evaluation scheme on the 2-pole model space is admissible. -/
theorem twoPole_isAdmissibleEvalScheme :
    IsAdmissibleEvalScheme (modelKernelAtom twoPolePoles twoPolePoles_mem_ball)
      (rationalEvalScheme twoPolePoles twoPolePoles_mem_ball) :=
  isAdmissibleEvalScheme_rational twoPolePoles_mem_ball twoPolePoles_injective
/-- Exact backward-shift moment `meanEval ((S^* ^ m) twoPoleTransfer)`. -/
theorem twoPole_meanEval_pow (m : ℕ) :
    meanEval ((TauCeti.hardyBackwardShift ^ m) twoPoleTransfer) =
      (1 / 4 : ℂ) ^ m + 2 * (-1 / 3 : ℂ) ^ m := by
  rw [twoPoleTransfer, meanEval_hardyBackwardShift_pow_rationalTransfer, Fin.sum_univ_two]
  simp only [twoPoleCoeffs, twoPolePoles, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, one_div, map_inv₀, map_neg, map_div₀, map_one, map_ofNat]
/-- Unique Hankel recovery of the Prony polynomial for `twoPoleTransfer`. -/
theorem twoPole_hankel_unique_solution {q : Fin 2 → ℂ}
    (hq : rationalHankelMatrix 2 1 twoPoleTransfer *ᵥ q =
      -(fun m : Fin 2 ↦ meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + 2)) twoPoleTransfer))) :
    q = fun k : Fin 2 ↦ (pronyPoly twoPolePoles (starRingEnd ℂ)).coeff k.1 :=
  rational_hankel_unique_solution twoPolePoles_mem_ball twoPolePoles_injective
    (fun k ↦ by fin_cases k <;> simp [twoPoleCoeffs]) (le_refl 2) hq
/-- Unique Vandermonde recovery of the residues `twoPoleCoeffs` for `twoPoleTransfer`. -/
theorem twoPole_vandermonde_unique :
    ∃! c' : Fin 2 → ℂ,
      (Matrix.vandermonde (starRingEnd ℂ ∘ twoPolePoles))ᵀ *ᵥ c' =
        (samplingMatrixRect (rationalEvalScheme twoPolePoles twoPolePoles_mem_ball)
          (rationalBackwardOp twoPolePoles twoPolePoles_mem_ball) 1
          (rationalTransferAtom twoPoleCoeffs twoPolePoles twoPolePoles_mem_ball))ᵀ *ᵥ
          (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) :=
  existsUnique_residues_of_rational_vandermonde twoPoleCoeffs twoPolePoles
    twoPolePoles_mem_ball twoPolePoles_injective 1

end TwoPoleWitness
end
end
end Papers.arxiv_2510_03510
