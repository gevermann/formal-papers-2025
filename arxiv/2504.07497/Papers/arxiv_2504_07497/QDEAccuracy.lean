module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Agerskov, K. Splittorff, "Quantum
   Determinant Estimation", arXiv:2504.07497, https://arxiv.org/abs/2504.07497. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07497.QDEAlgorithm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-Estimation Accuracy Bounds for Quantum Determinant Estimation

This module proves the exact and general $t$-bit binary accuracy guarantees of the Quantum
Determinant Estimation (QDE) algorithm (`arXiv:2504.07497`, Section 2, `main.tex` lines 90,
125, 158, and 190):

* `Papers.arxiv_2504_07497.qdeMeasureProb_eq_one_of_exact_phase`: exact certainty when
  $\det(U) = e^{2\pi i k_0 / 2^t}$.
* `Papers.arxiv_2504_07497.norm_qpeRegisterState_eq_sin_div`: Dirichlet-kernel closed form
  $|\sin(\pi \delta)| / (2^t |\sin(\pi \delta / 2^t)|)$.
* `Papers.arxiv_2504_07497.qdeMeasureProb_nearest_ge_four_div_pi_sq`: peak probability
  $\ge 4 / \pi^2$ at the nearest $t$-bit integer.
* `Papers.arxiv_2504_07497.qdeMeasureProb_le_inv_four_sq` and `qdeMeasureProb_close_ge`:
  inverse-square tail bound and high-probability $n$-bit accuracy ($\ge 1 - \frac{1}{2(e-1)}$).
-/

public section

namespace Papers.arxiv_2504_07497

open Matrix Finset
open scoped BigOperators Real

/-! ### Exact and General `t`-Bit Accuracy of QPE / QDE -/

/-- Helper: exact evaluation of `qpeRegisterState t φ` when `φ = 2π k₀ / 2^t`. -/
theorem qpeRegisterState_exact (t : ℕ) (k₀ : ZMod (2 ^ t)) :
    qpeRegisterState t (2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ)) = Cslib.Quantum.ket k₀ := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  ext k
  rw [qpeRegisterState_apply, Cslib.Quantum.ket_apply]
  have h2t : (2 ^ t : ℂ) ≠ 0 := pow_ne_zero t two_ne_zero
  by_cases hk : k = k₀
  · subst hk
    push_cast
    simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast
    exact one_div_mul_cancel h2t
  · simp only [hk, ↓reduceIte]
    have hsum : (∑ j : ZMod (2 ^ t),
        Complex.exp (Complex.I *
          (((2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) : ℝ) : ℂ) -
            2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ))) =
        ∑ j : ZMod (2 ^ t), ZMod.stdAddChar (j * (k₀ - k)) := by
      refine sum_congr rfl fun j _ ↦ ?_
      have hstd := Cslib.Quantum.qft_apply_eq_exp j (k₀ - k)
      have hstd2 := Cslib.Quantum.qft_apply j (k₀ - k)
      rw [hstd2] at hstd
      have hsqrt_ne : (Real.sqrt (2 ^ t : ℕ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
      have hchar : ZMod.stdAddChar (j * (k₀ - k)) =
          Complex.exp (2 * π * Complex.I * (j.val : ℂ) * ((k₀ - k).val : ℂ) / (2 ^ t : ℕ)) := by
        have hmul := congrArg ((Real.sqrt (2 ^ t : ℕ) : ℂ) * ·) hstd
        have hleft : (Real.sqrt (2 ^ t : ℕ) : ℂ) * (((Real.sqrt (2 ^ t : ℕ))⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne',
            Complex.ofReal_one]
        rw [← mul_assoc, hleft, one_mul, mul_div_cancel₀ _ hsqrt_ne] at hmul
        exact hmul
      rw [hchar]
      have hmod : ∃ m : ℤ, ((k₀.val : ℤ) - (k.val : ℤ)) = ((k₀ - k).val : ℤ) + m * (2 ^ t : ℤ) := by
        have hcong : ((k₀.val : ℤ) - (k.val : ℤ) : ℤ) ≡ ((k₀ - k).val : ℤ)
            [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simp
        obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong.symm
        push_cast at hm
        exact ⟨m, by linarith⟩
      obtain ⟨m, hm⟩ := hmod
      have hmC : ((k₀.val : ℂ) - (k.val : ℂ)) = ((k₀ - k).val : ℂ) + (m : ℂ) * (2 ^ t : ℂ) := by
        exact_mod_cast hm
      have hexp : Complex.I * (((2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) : ℝ) : ℂ) -
            2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ) =
          2 * π * Complex.I * (j.val : ℂ) * ((k₀ - k).val : ℂ) / (2 ^ t : ℕ) +
            ((m * (j.val : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast
        have hstep : (2 * (π : ℂ) * (k₀.val : ℂ) / (2 ^ t : ℂ) -
            2 * (π : ℂ) * (k.val : ℂ) / (2 ^ t : ℂ)) =
            2 * (π : ℂ) * ((k₀.val : ℂ) - (k.val : ℂ)) / (2 ^ t : ℂ) := by ring
        rw [hstep, hmC]
        field_simp [h2t]
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (2 ^ t))]
    have hne : k₀ - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    simp [hne]

/-- **Exact `t`-bit phase QDE theorem**: if `det(U) = exp(2π i k₀ / 2^t)` for some
`k₀ : ZMod (2 ^ t)`, then QDE prepares the exact product state `|k₀⟩ ⊗ |ASYM⟩` and outputs `k₀`
with probability `1` (`main.tex:125,158`). -/
theorem qdeMeasureProb_eq_one_of_exact_phase {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ)
    (k₀ : ZMod (2 ^ t))
    (hdet : (U : Matrix (Fin N) (Fin N) ℂ).det =
      Complex.exp (Complex.I * (2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ)))) :
    qdeFinalState U t = Cslib.Quantum.prodState (Cslib.Quantum.ket k₀) (asymState N) ∧
      qdeMeasureProb U t k₀ = 1 ∧
      ∀ k : ZMod (2 ^ t), k ≠ k₀ → qdeMeasureProb U t k = 0 := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hphase : detPhase U = 2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) := by
    have heq : Complex.exp (Complex.I * detPhase U) =
        Complex.exp (Complex.I * (2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ))) := by
      rw [← det_eq_exp_I_mul_detPhase, hdet]
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨m, hm⟩ := heq
    have hm_real : detPhase U = 2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) + m * (2 * π) := by
      have hm' : Complex.I * (detPhase U : ℂ) =
          Complex.I * ((2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) + (m : ℝ) * (2 * π) : ℝ) : ℂ) := by
        push_cast at hm ⊢
        linear_combination hm
      have him := congrArg Complex.im hm'
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        one_mul, mul_zero, zero_add] at him
      exact him
    have hlt1 : 0 ≤ 2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) := by positivity
    have hlt2 : 2 * π * (k₀.val : ℝ) / (2 ^ t : ℝ) < 2 * π := by
      have hklt : (k₀.val : ℝ) < (2 ^ t : ℝ) := by exact_mod_cast ZMod.val_lt k₀
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hdp0 := detPhase_nonneg U
    have hdp1 := detPhase_lt_two_pi U
    have hm0 : m = 0 := by
      by_contra hne
      have habs : (1 : ℝ) ≤ |(m : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      rcases le_or_gt 0 m with hpos | hneg
      · have hposR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by rwa [abs_of_nonneg hposR] at habs
        nlinarith [Real.pi_pos]
      · have hnegR : (m : ℝ) < 0 := by exact_mod_cast hneg
        have h1 : (m : ℝ) ≤ -1 := by
          have : -(m : ℝ) ≥ 1 := by rwa [abs_of_neg hnegR] at habs
          linarith
        nlinarith [Real.pi_pos]
    subst hm0
    simpa using hm_real
  have hreg : qpeRegisterState t (detPhase U) = Cslib.Quantum.ket k₀ := by
    rw [hphase, qpeRegisterState_exact]
  refine ⟨?_, ?_, ?_⟩
  · rw [qdeFinalState_eq, hreg]
  · simp [qdeMeasureProb_eq_norm_sq, hreg]
  · intro k hk
    simp [qdeMeasureProb_eq_norm_sq, hreg, hk]

/-- Norm of `exp(i θ) - 1` equals `2 * |sin(θ / 2)|`. -/
private theorem norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]
  have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1' : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [h1', ← neg_mul]
    have hrhs : 2 * Complex.I *
        ((Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.I ^ 2 *
          (Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hrhs, Complex.I_sq]
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Geometric-sum formula for `‖(qpeRegisterState t φ).ofLp k‖`: writing
`δ = 2^t * (φ / (2π)) - k.val - m * 2^t` for any integer `m`, if `sin(π δ / 2^t) ≠ 0` then
`‖(qpeRegisterState t φ).ofLp k‖ = |sin(π δ)| / (2^t * |sin(π δ / 2^t)|)`. -/
theorem norm_qpeRegisterState_eq_sin_div (t : ℕ) (φ : ℝ) (k : ZMod (2 ^ t)) (m : ℤ)
    (δ : ℝ) (hδ : δ = (2 ^ t : ℝ) * (φ / (2 * π)) - (k.val : ℝ) - (m : ℝ) * (2 ^ t : ℝ))
    (hsin_ne : Real.sin (π * δ / (2 ^ t : ℝ)) ≠ 0) :
    ‖(qpeRegisterState t φ).ofLp k‖ =
      |Real.sin (π * δ)| / ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|) := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  rw [qpeRegisterState_apply]
  have hα : ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) =
      ((2 * π * δ / (2 ^ t : ℝ) : ℝ) : ℂ) + (m : ℂ) * (2 * π) := by
    rw [hδ]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2t : (2 ^ t : ℂ) ≠ 0 := pow_ne_zero t two_ne_zero
    field_simp [hpi, h2t]
    ring
  set θ : ℝ := 2 * π * δ / (2 ^ t : ℝ) with hθ
  have hsum : (∑ j : ZMod (2 ^ t),
      Complex.exp (Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ))) =
      ∑ j ∈ Finset.range (2 ^ t), (Complex.exp (Complex.I * (θ : ℂ))) ^ j := by
    have hbij : (∑ j : ZMod (2 ^ t),
        Complex.exp (Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (j.val : ℂ))) =
        ∑ n ∈ Finset.range (2 ^ t),
          Complex.exp (Complex.I * ((φ : ℂ) - 2 * π * (k.val : ℂ) / (2 ^ t : ℂ)) * (n : ℂ)) := by
      refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
        ?_ ?_ (fun _ _ ↦ rfl)
      · intro j₁ _ j₂ _ h
        exact ZMod.val_injective (2 ^ t) h
      · intro n hn
        refine ⟨(n : ZMod (2 ^ t)), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hn)⟩
    rw [hbij]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [hα, ← Complex.exp_nat_mul]
    have hexp : Complex.I * ((θ : ℂ) + (m : ℂ) * (2 * π)) * (n : ℂ) =
        (n : ℂ) * (Complex.I * (θ : ℂ)) + ((m * (n : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hsum]
  have hne_one : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
    intro h1
    have h0 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 0 := by simp [h1]
    rw [norm_exp_I_mul_sub_one] at h0
    have hhalf : θ / 2 = π * δ / (2 ^ t : ℝ) := by rw [hθ]; ring
    rw [hhalf] at h0
    have : |Real.sin (π * δ / (2 ^ t : ℝ))| = 0 := by linarith
    exact hsin_ne (abs_eq_zero.mp this)
  rw [geom_sum_eq hne_one, ← Complex.exp_nat_mul]
  have hnum_arg : ((2 ^ t : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
      Complex.I * ((2 * π * δ : ℝ) : ℂ) := by
    rw [hθ]
    push_cast
    have h2t : (2 ^ t : ℂ) ≠ 0 := pow_ne_zero t two_ne_zero
    field_simp [h2t]
  rw [hnum_arg, norm_mul, norm_div, norm_div, norm_exp_I_mul_sub_one, norm_exp_I_mul_sub_one]
  have h1 : 2 * π * δ / 2 = π * δ := by ring
  have h2 : θ / 2 = π * δ / (2 ^ t : ℝ) := by rw [hθ]; ring
  rw [h1, h2, norm_one, norm_pow, Complex.norm_ofNat]
  have hsin_pos : (0 : ℝ) < |Real.sin (π * δ / (2 ^ t : ℝ))| := abs_pos.mpr hsin_ne
  field_simp [hsin_pos.ne']

/-- **General QPE / QDE peak lower bound (`4 / π²`)**: for any unitary `U ∈ U(N)` and any
`b : ZMod (2 ^ t)` within distance `1 / 2` (modulo `2 ^ t`) of `2^t · φ_U / (2π)`, the QDE
algorithm outputs `b` with probability at least `4 / π²` (`≈ 0.405`). -/
theorem qdeMeasureProb_nearest_ge_four_div_pi_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (t : ℕ) (b : ZMod (2 ^ t)) (m : ℤ)
    (hnear : |(2 ^ t : ℝ) * (detPhase U / (2 * π)) - (b.val : ℝ) - (m : ℝ) * (2 ^ t : ℝ)| ≤
      1 / 2) :
    4 / π ^ 2 ≤ qdeMeasureProb U t b := by
  rw [qdeMeasureProb_eq_norm_sq]
  set δ : ℝ := (2 ^ t : ℝ) * (detPhase U / (2 * π)) - (b.val : ℝ) - (m : ℝ) * (2 ^ t : ℝ)
    with hδ
  by_cases hδ0 : δ = 0
  · have hphase : detPhase U = 2 * π * (b.val : ℝ) / (2 ^ t : ℝ) + m * (2 * π) := by
      have h2t : (2 ^ t : ℝ) ≠ 0 := by positivity
      have hpi : π ≠ 0 := Real.pi_ne_zero
      rw [hδ] at hδ0
      have hlin : (2 ^ t : ℝ) * (detPhase U / (2 * π)) =
          (b.val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by linarith
      field_simp [h2t, hpi] at hlin ⊢
      linarith
    have hreg : (qpeRegisterState t (detPhase U)).ofLp b = 1 := by
      rw [qpeRegisterState_apply]
      have hterm : ∀ j : ZMod (2 ^ t),
          Complex.exp (Complex.I * ((detPhase U : ℂ) - 2 * π * (b.val : ℂ) / (2 ^ t : ℂ)) *
            (j.val : ℂ)) = 1 := by
        intro j
        rw [hphase]
        push_cast
        have hexp : Complex.I * (2 * ↑π * ↑b.val / 2 ^ t + ↑m * (2 * ↑π) -
            2 * ↑π * ↑b.val / 2 ^ t) * ↑j.val =
            ((m * (j.val : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast
          ring
        rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [hterm]
      have : NeZero (2 ^ t) := ⟨by positivity⟩
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast
      exact one_div_mul_cancel (pow_ne_zero t two_ne_zero)
    rw [hreg, norm_one, one_pow]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    rw [div_le_one (by positivity)]
    nlinarith
  · have hδpos : 0 < |δ| := abs_pos.mpr hδ0
    have h2t_ge : (1 : ℝ) ≤ (2 ^ t : ℝ) := one_le_pow₀ (by norm_num)
    have harg_pos : 0 < π * |δ| / (2 ^ t : ℝ) := by positivity
    have harg_le : π * |δ| / (2 ^ t : ℝ) ≤ π / 2 := by
      have h1 : π * |δ| / (2 ^ t : ℝ) ≤ π * |δ| := div_le_self (by positivity) h2t_ge
      have h2 : π * |δ| ≤ π / 2 := by nlinarith [Real.pi_pos]
      linarith
    have hsin_ne : Real.sin (π * δ / (2 ^ t : ℝ)) ≠ 0 := by
      have hpos_sin : 0 < Real.sin (π * |δ| / (2 ^ t : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
      intro hzero
      have habs : |Real.sin (π * δ / (2 ^ t : ℝ))| = 0 := by simp [hzero]
      have hsin_abs : |Real.sin (π * δ / (2 ^ t : ℝ))| = Real.sin (π * |δ| / (2 ^ t : ℝ)) := by
        rcases le_or_gt 0 δ with h | h
        · rw [abs_of_nonneg h, abs_of_pos (by simpa [abs_of_nonneg h] using hpos_sin)]
        · rw [abs_of_neg h,
            show π * -δ / (2 ^ t : ℝ) = -(π * δ / (2 ^ t : ℝ)) by ring, Real.sin_neg] at hpos_sin ⊢
          rw [abs_of_neg (by linarith)]
      linarith
    rw [norm_qpeRegisterState_eq_sin_div t (detPhase U) b m δ hδ hsin_ne]
    -- Lower bound numerator via Jordan's inequality: `2 * |δ| ≤ |sin (π * δ)|`
    have hnum : 2 * |δ| ≤ |Real.sin (π * δ)| := by
      have hpi_δ_nonneg : 0 ≤ π * |δ| := by positivity
      have hpi_δ_le : π * |δ| ≤ π / 2 := by nlinarith [Real.pi_pos]
      have hjordan : 2 / π * (π * |δ|) ≤ Real.sin (π * |δ|) :=
        Real.mul_le_sin hpi_δ_nonneg hpi_δ_le
      have hsimp : 2 / π * (π * |δ|) = 2 * |δ| := by
        field_simp [Real.pi_ne_zero]
      rw [hsimp] at hjordan
      have hsin_eq : |Real.sin (π * δ)| = Real.sin (π * |δ|) := by
        rcases le_or_gt 0 δ with h | h
        · rw [abs_of_nonneg h]
          exact abs_of_nonneg
            (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by nlinarith [Real.pi_pos, abs_of_nonneg h]))
        · rw [abs_of_neg h, mul_neg, Real.sin_neg, ← abs_neg]
          refine abs_of_nonneg ?_
          rw [← Real.sin_neg, ← mul_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
            (by nlinarith [Real.pi_pos, abs_of_neg h])
      rw [hsin_eq]
      exact hjordan
    -- Upper bound denominator via `|sin x| ≤ |x|`: `2^t * |sin(π δ / 2^t)| ≤ π * |δ|`
    have hden : (2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))| ≤ π * |δ| := by
      have hsin_le := Real.abs_sin_le_abs (x := π * δ / (2 ^ t : ℝ))
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t)]
        at hsin_le
      have hmul := mul_le_mul_of_nonneg_left hsin_le (by positivity : (0 : ℝ) ≤ 2 ^ t)
      rwa [mul_div_cancel₀ _ (by positivity : (2 ^ t : ℝ) ≠ 0)] at hmul
    have hratio : 2 / π ≤
      |Real.sin (π * δ)| / ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|) := by
      have hden_pos : 0 < (2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))| :=
        mul_pos (by positivity) (abs_pos.mpr hsin_ne)
      rw [div_le_div_iff₀ Real.pi_pos hden_pos]
      calc 2 * ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|)
          ≤ 2 * (π * |δ|) := mul_le_mul_of_nonneg_left hden (by norm_num)
        _ = π * (2 * |δ|) := by ring
        _ ≤ π * |Real.sin (π * δ)| := mul_le_mul_of_nonneg_left hnum Real.pi_pos.le
        _ = |Real.sin (π * δ)| * π := mul_comm _ _
    calc 4 / π ^ 2 = (2 / π) ^ 2 := by ring
      _ ≤ (|Real.sin (π * δ)| / ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio 2

/-- **Inverse-square QPE / QDE tail bound**: for any nonzero wrapped phase offset `δ` with
`0 < |δ| ≤ 2^t / 2`, `qdeMeasureProb U t k ≤ 1 / (4 * δ^2)`. -/
theorem qdeMeasureProb_le_inv_four_sq {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t : ℕ)
    (k : ZMod (2 ^ t)) (m : ℤ) (δ : ℝ)
    (hδ : δ = (2 ^ t : ℝ) * (detPhase U / (2 * π)) - (k.val : ℝ) - (m : ℝ) * (2 ^ t : ℝ))
    (hδ_pos : 0 < |δ|) (hδ_le : |δ| ≤ (2 ^ t : ℝ) / 2) :
    qdeMeasureProb U t k ≤ 1 / (4 * δ ^ 2) := by
  rw [qdeMeasureProb_eq_norm_sq]
  have harg_pos : 0 < π * |δ| / (2 ^ t : ℝ) := by positivity
  have harg_le : π * |δ| / (2 ^ t : ℝ) ≤ π / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_jordan : 2 * |δ| / (2 ^ t : ℝ) ≤ Real.sin (π * |δ| / (2 ^ t : ℝ)) := by
    have hj := Real.mul_le_sin harg_pos.le harg_le
    have hsimp : 2 / π * (π * |δ| / (2 ^ t : ℝ)) = 2 * |δ| / (2 ^ t : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rwa [hsimp] at hj
  have hsin_abs : |Real.sin (π * δ / (2 ^ t : ℝ))| = Real.sin (π * |δ| / (2 ^ t : ℝ)) := by
    have hpos : 0 < Real.sin (π * |δ| / (2 ^ t : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [Real.pi_pos])
    rcases le_or_gt 0 δ with h | h
    · rw [abs_of_nonneg h, abs_of_pos (by simpa [abs_of_nonneg h] using hpos)]
    · rw [abs_of_neg h] at hpos ⊢
      rw [show π * (-δ) / (2 ^ t : ℝ) = -(π * δ / (2 ^ t : ℝ)) by ring, Real.sin_neg] at hpos ⊢
      rw [abs_of_neg (by linarith)]
  have hsin_ne : Real.sin (π * δ / (2 ^ t : ℝ)) ≠ 0 := by
    intro h0
    have := hsin_abs
    rw [h0, abs_zero] at this
    linarith [show (0 : ℝ) < 2 * |δ| / (2 ^ t : ℝ) by positivity]
  rw [norm_qpeRegisterState_eq_sin_div t (detPhase U) k m δ hδ hsin_ne]
  have hden_ge : 2 * |δ| ≤ (2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))| := by
    rw [hsin_abs]
    have hmul := mul_le_mul_of_nonneg_left hsin_jordan (by positivity : (0 : ℝ) ≤ 2 ^ t)
    rwa [mul_div_cancel₀ _ (by positivity : (2 ^ t : ℝ) ≠ 0)] at hmul
  have hnum_le : |Real.sin (π * δ)| ≤ 1 := Real.abs_sin_le_one _
  have hratio : |Real.sin (π * δ)| / ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|) ≤
      1 / (2 * |δ|) := by
    have hden_pos : 0 < (2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))| := by linarith
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    calc |Real.sin (π * δ)| * (2 * |δ|) ≤ 1 * (2 * |δ|) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ ≤ 1 * ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|) := by linarith
  calc (|Real.sin (π * δ)| / ((2 ^ t : ℝ) * |Real.sin (π * δ / (2 ^ t : ℝ))|)) ^ 2
      ≤ (1 / (2 * |δ|)) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
    _ = 1 / (4 * δ ^ 2) := by
      rw [div_pow, one_pow, mul_pow, sq_abs]
      ring

/-- Telescoping bound `∑_{r = e}^{M} 1 / r^2 ≤ 1 / (e - 1)` for integers `e ≥ 2`. -/
private theorem sum_inv_sq_le {e M : ℕ} (he : 2 ≤ e) :
    ∑ r ∈ Finset.Icc e M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((e : ℝ) - 1) := by
  by_cases hM : M < e
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have : (0 : ℝ) < (e : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      linarith
    positivity
  · have hle : e ≤ M := by omega
    have hstep : ∀ r ∈ Finset.Icc e M,
        (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
      intro r hr
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast le_trans he (Finset.mem_Icc.mp hr).1
      have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hr1.ne' hr0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine (Finset.sum_le_sum hstep).trans ?_
    have htele : ∀ n : ℕ, e ≤ n →
        ∑ r ∈ Finset.Icc e n, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
          1 / ((e : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hn
        by_cases hne : e = n + 1
        · subst hne
          simp
        · have hen : e ≤ n := by omega
          have hIcc : Finset.Icc e (n + 1) = insert (n + 1) (Finset.Icc e n) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp), ih hen]
          push_cast
          ring
    rw [htele M hle]
    have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- **High-probability QDE accuracy theorem (`main.tex:90,125,158,190`)**:
Let `U ∈ U(N)` and let `θ = detPhase U / (2π) ∈ [0, 1)`. For any `t ≥ 1` and integer error
tolerance `e ≥ 2` with `e < 2 ^ (t - 1)`, the probability that QDE measures an outcome
`k : ZMod (2 ^ t)` within circular distance `≤ e` of `2^t · θ` is at least
`1 - 1 / (2 * (e - 1))`.
In particular, taking `t = n + p` qubits and `e = 2 ^ p - 1` (`p ≥ 2`) estimates `φ_U / (2π)` to
`n` binary digits (`≤ 2^{-n}` circular error) with probability at least
`1 - 1 / (2 * (2 ^ p - 2))`. -/
theorem qdeMeasureProb_close_ge {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) (t e : ℕ)
    (ht : 1 ≤ t) (he : 2 ≤ e) :
    1 - 1 / (2 * ((e : ℝ) - 1)) ≤
      ∑ k : ZMod (2 ^ t),
        Set.indicator
          {k : ZMod (2 ^ t) | ∃ m : ℤ,
            |(2 ^ t : ℝ) * (detPhase U / (2 * π)) - (k.val : ℝ) -
              (m : ℝ) * (2 ^ t : ℝ)| ≤ (e : ℝ)}
          (qdeMeasureProb U t) k := by
  classical
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  set S : Finset (ZMod (2 ^ t)) := Finset.univ.filter fun k : ZMod (2 ^ t) ↦
    ∃ m : ℤ, |(2 ^ t : ℝ) * (detPhase U / (2 * π)) - (k.val : ℝ) -
      (m : ℝ) * (2 ^ t : ℝ)| ≤ (e : ℝ)
  have hsum_ind : ∑ k : ZMod (2 ^ t),
      Set.indicator
        {k : ZMod (2 ^ t) | ∃ m : ℤ,
          |(2 ^ t : ℝ) * (detPhase U / (2 * π)) - (k.val : ℝ) -
            (m : ℝ) * (2 ^ t : ℝ)| ≤ (e : ℝ)}
        (qdeMeasureProb U t) k = ∑ k ∈ S, qdeMeasureProb U t k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [Set.indicator]
  rw [hsum_ind]
  have hsum_one : ∑ k : ZMod (2 ^ t), qdeMeasureProb U t k = 1 := by
    have h1 := norm_qdeFinalState U t
    rw [qdeFinalState_eq, Cslib.Quantum.norm_prodState, norm_asymState, mul_one] at h1
    have hsq := EuclideanSpace.norm_sq_eq (qpeRegisterState t (detPhase U))
    rw [h1, one_pow] at hsq
    simpa [qdeMeasureProb_eq_norm_sq] using hsq.symm
  have hcompl : ∑ k ∈ S, qdeMeasureProb U t k = 1 - ∑ k ∈ Sᶜ, qdeMeasureProb U t k := by
    have hadd := Finset.sum_add_sum_compl S (fun k ↦ qdeMeasureProb U t k)
    linarith
  rw [hcompl]
  suffices htail : ∑ k ∈ Sᶜ, qdeMeasureProb U t k ≤ 1 / (2 * ((e : ℝ) - 1)) by linarith
  -- Parameterize every `k : ZMod (2 ^ t)` by a unique integer offset `l ∈ [-(2^(t-1) - 1),
  -- 2^(t-1)]`
  -- relative to `b = ⌊2^t θ⌋`.
  set x : ℝ := (2 ^ t : ℝ) * (detPhase U / (2 * π)) with hx
  set b : ℤ := ⌊x⌋ with hb
  set α : ℝ := x - (b : ℝ) with hα
  have hα0 : 0 ≤ α := Int.fract_nonneg x
  have hα1 : α < 1 := Int.fract_lt_one x
  set H : ℕ := 2 ^ (t - 1) with hH
  have h2H : 2 * H = 2 ^ t := by
    rw [hH, ← pow_succ', Nat.sub_add_cancel ht]
  have hH_pos : 0 < H := by positivity
  have h2t_eq : ((2 ^ t : ℕ) : ℤ) = 2 * (H : ℤ) := by exact_mod_cast h2H.symm
  have h2t_eq' : (2 ^ t : ℤ) = 2 * (H : ℤ) := by exact_mod_cast h2H.symm
  -- Partition `k ∈ Sᶜ` by `l ∈ Icc (-(H - 1 : ℤ)) (H : ℤ)` via `k = ((b + l : ℤ) : ZMod (2 ^ t))`.
  let φ_idx : ℤ → ZMod (2 ^ t) := fun l ↦ ((b + l : ℤ) : ZMod (2 ^ t))
  have hbij_univ : ∑ k ∈ Sᶜ, qdeMeasureProb U t k =
      ∑ l ∈ (Finset.Icc (-(H - 1 : ℤ)) (H : ℤ)).filter (fun l ↦ φ_idx l ∈ Sᶜ),
        qdeMeasureProb U t (φ_idx l) := by
    symm
    refine Finset.sum_bij (fun l _ ↦ φ_idx l) (fun l hl ↦ (Finset.mem_filter.mp hl).2) ?_ ?_
      (fun _ _ ↦ rfl)
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hl₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hl₂).1
      have hdvd : ((2 ^ t : ℕ) : ℤ) ∣ (b + l₁) - (b + l₂) := by
        rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
        simpa [φ_idx] using heq.symm
      have hdiff : (b + l₁) - (b + l₂) = l₁ - l₂ := by ring
      rw [hdiff] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by
        by_contra hne
        have h1q : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
        have hge : ((2 ^ t : ℕ) : ℤ) ≤ |l₁ - l₂| := by
          rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 ^ t : ℕ) : ℤ))]
          nlinarith [show (0 : ℤ) < ((2 ^ t : ℕ) : ℤ) by positivity]
        have hlt : |l₁ - l₂| < ((2 ^ t : ℕ) : ℤ) := by
          rw [abs_lt, h2t_eq]
          omega
        omega
      subst hq0
      omega
    · intro k hk
      let r : ℤ := (((k : ZMod (2 ^ t)) - (b : ZMod (2 ^ t))).val : ℤ)
      have hr0 : 0 ≤ r := by positivity
      have hrlt : r < ((2 ^ t : ℕ) : ℤ) := by
        change ((k - (b : ZMod (2 ^ t))).val : ℤ) < ((2 ^ t : ℕ) : ℤ)
        exact_mod_cast ZMod.val_lt ((k : ZMod (2 ^ t)) - (b : ZMod (2 ^ t)))
      let l : ℤ := if r ≤ (H : ℤ) then r else r - ((2 ^ t : ℕ) : ℤ)
      have hl_mem : l ∈ Finset.Icc (-(H - 1 : ℤ)) (H : ℤ) := by
        rw [Finset.mem_Icc]
        dsimp only [l]
        split_ifs <;> omega
      have hφ : φ_idx l = k := by
        dsimp only [φ_idx, l]
        split_ifs
        · simp [r]
        · push_cast
          have hzero : (2 : ZMod (2 ^ t)) ^ t = 0 := by
            exact_mod_cast ZMod.natCast_self (2 ^ t)
          simp [r, hzero]
      exact ⟨l, Finset.mem_filter.mpr ⟨hl_mem, hφ.symm ▸ hk⟩, hφ⟩
  rw [hbij_univ]
  -- Split into positive `l ≥ e + 1` (since `l ≤ e` gives `|α - l| ≤ e` when `l ≥ 0`)
  -- and negative `l ≤ -e` (since `-e + 1 ≤ l ≤ -1` gives `|α - l| = α - l ≤ 1 + (e - 1) = e`).
  let posSet := (Finset.Icc (-(H - 1 : ℤ)) (H : ℤ)).filter (fun l ↦ φ_idx l ∈ Sᶜ ∧ 0 ≤ l)
  let negSet := (Finset.Icc (-(H - 1 : ℤ)) (H : ℤ)).filter (fun l ↦ φ_idx l ∈ Sᶜ ∧ l < 0)
  have hsplit : (Finset.Icc (-(H - 1 : ℤ)) (H : ℤ)).filter (fun l ↦ φ_idx l ∈ Sᶜ) =
      posSet ∪ negSet := by
    ext l
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt 0 l with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    have := (Finset.mem_filter.mp h1).2.2
    have := (Finset.mem_filter.mp h2).2.2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have he_sub_ne : ((e : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
    linarith
  -- Bound each `l ∈ posSet` by `1 / (4 * (l - 1)^2)` with `l - 1 ≥ e`.
  have hpos_bound : ∑ l ∈ posSet, qdeMeasureProb U t (φ_idx l) ≤
      1 / (4 * ((e : ℝ) - 1)) := by
    have hle_sum : ∑ l ∈ posSet, qdeMeasureProb U t (φ_idx l) ≤
        ∑ l ∈ posSet, (1 : ℝ) / (4 * ((l : ℝ) - 1) ^ 2) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
      have hlSc := (Finset.mem_filter.mp hl).2.1
      have hl0 := (Finset.mem_filter.mp hl).2.2
      -- Find `m : ℤ` such that `(φ_idx l).val + m * 2^t = b + l`
      have hcong : ((φ_idx l).val : ℤ) ≡ b + l [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp [φ_idx]
      obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
      push_cast at hm
      have hm_eq : (b + l : ℤ) = ((φ_idx l).val : ℤ) + m * (2 ^ t : ℤ) := by linarith
      set δ : ℝ := x - ((φ_idx l).val : ℝ) - (m : ℝ) * (2 ^ t : ℝ) with hδ
      have hδ_eq : δ = α - (l : ℝ) := by
        have hmR : ((b : ℝ) + (l : ℝ)) = ((φ_idx l).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
          exact_mod_cast hm_eq
        linarith [hδ, hα]
      have hnotS : ¬ |(2 ^ t : ℝ) * (detPhase U / (2 * π)) - ((φ_idx l).val : ℝ) -
          (m : ℝ) * (2 ^ t : ℝ)| ≤ (e : ℝ) := by
        intro hle
        exact (Finset.mem_compl.mp hlSc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, hle⟩⟩)
      have hδ_gt_e : (e : ℝ) < |δ| := lt_of_not_ge hnotS
      have hl_ge : (e : ℝ) + 1 ≤ (l : ℝ) := by
        have h1 : (e : ℝ) < (l : ℝ) - α := by
          have : δ ≤ 0 := by
            by_contra hpos
            push Not at hpos
            have : (l : ℝ) < 1 := by linarith
            have hlz : l = 0 := by
              have : (l : ℤ) < 1 := by exact_mod_cast this
              omega
            subst hlz
            have : |δ| = α := by rw [hδ_eq, Int.cast_zero, sub_zero, abs_of_nonneg hα0]
            have he1 : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
            linarith
          rwa [abs_of_nonpos this, hδ_eq, neg_sub] at hδ_gt_e
        have hl_int : (e : ℤ) < l := by
          have : (e : ℝ) < (l : ℝ) := by linarith
          exact_mod_cast this
        exact_mod_cast (by omega : (e : ℤ) + 1 ≤ l)
      have hδ_le_half : |δ| ≤ (2 ^ t : ℝ) / 2 := by
        rw [hδ_eq, abs_of_nonpos (by linarith)]
        have hH_le : (l : ℝ) ≤ (H : ℝ) := by exact_mod_cast hlIcc.2
        have h2HR : (2 : ℝ) * (H : ℝ) = (2 ^ t : ℝ) := by exact_mod_cast h2H
        linarith
      have hδ_abs_pos : 0 < |δ| := by linarith [show (0 : ℝ) ≤ (e : ℝ) by positivity]
      have hq := qdeMeasureProb_le_inv_four_sq U t (φ_idx l) m δ hδ hδ_abs_pos hδ_le_half
      refine hq.trans ?_
      have hsub_le : (l : ℝ) - 1 ≤ |δ| := by
        rw [hδ_eq, abs_of_nonpos (by linarith)]
        linarith
      have hl1_pos : (0 : ℝ) < (l : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
        linarith
      have h4δ2_pos : 0 < 4 * δ ^ 2 := by
        have hne : δ ≠ 0 := abs_pos.mp hδ_abs_pos
        positivity
      rw [div_le_div_iff₀ h4δ2_pos (by positivity)]
      have hsq : ((l : ℝ) - 1) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs δ]
        exact pow_le_pow_left₀ hl1_pos.le hsub_le 2
      linarith
    refine hle_sum.trans ?_
    have hmap : ∑ l ∈ posSet, (1 : ℝ) / (4 * ((l : ℝ) - 1) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc e H, (1 : ℝ) / (r : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      have hsub : posSet.image (fun l : ℤ ↦ (l - 1).toNat) ⊆ Finset.Icc e H := by
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
        have hlIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
        have hlSc := (Finset.mem_filter.mp hl).2.1
        have hl0 := (Finset.mem_filter.mp hl).2.2
        have hcong : ((φ_idx l).val : ℤ) ≡ b + l [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp [φ_idx]
        obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
        push_cast at hm
        have hmR : ((b : ℝ) + (l : ℝ)) = ((φ_idx l).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
          exact_mod_cast (by linarith : (b + l : ℤ) = ((φ_idx l).val : ℤ) + m * (2 ^ t : ℤ))
        have hnotS : (e : ℝ) < |α - (l : ℝ)| := by
          by_contra hle
          push Not at hle
          apply (Finset.mem_compl.mp hlSc)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
          have : (2 ^ t : ℝ) * (detPhase U / (2 * π)) - ((φ_idx l).val : ℝ) -
              (m : ℝ) * (2 ^ t : ℝ) = α - (l : ℝ) := by linarith [hα]
          rwa [this]
        have hl_gt_e : (e : ℤ) < l := by
          by_contra hle
          push Not at hle
          have hleR : (l : ℝ) ≤ (e : ℝ) := by exact_mod_cast hle
          have hl0R : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl0
          have he1 : (1 : ℝ) ≤ (e : ℝ) := by
            have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
            linarith
          have : |α - (l : ℝ)| ≤ (e : ℝ) := by
            rw [abs_le]
            constructor <;> linarith
          linarith
        rw [Finset.mem_Icc]
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans' ?_
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl0 := (Finset.mem_filter.mp hl).2.2
        have hl1 : 1 ≤ l := by
          by_contra hlt
          have hlz : l = 0 := by omega
          subst hlz
          have hlSc := (Finset.mem_filter.mp hl).2.1
          have hcong : ((φ_idx 0).val : ℤ) ≡ b + 0 [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [φ_idx]
          obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
          push_cast at hm
          have hmR : (b : ℝ) = ((φ_idx 0).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
            exact_mod_cast (by linarith : (b : ℤ) = ((φ_idx 0).val : ℤ) + m * (2 ^ t : ℤ))
          apply (Finset.mem_compl.mp hlSc)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
          have : (2 ^ t : ℝ) * (detPhase U / (2 * π)) - ((φ_idx 0).val : ℝ) -
              (m : ℝ) * (2 ^ t : ℝ) = α := by linarith [hα]
          rw [this, abs_of_nonneg hα0]
          have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
          linarith
        have hcast : (((l - 1).toNat : ℕ) : ℝ) = (l : ℝ) - 1 := by
          have : ((l - 1).toNat : ℤ) = l - 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]
        apply le_of_eq
        field_simp
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 : 1 ≤ l₁ := by
          by_contra hlt
          have h0 := (Finset.mem_filter.mp hl₁).2.2
          have hz : l₁ = 0 := by omega
          subst hz
          have hlSc := (Finset.mem_filter.mp hl₁).2.1
          have hcong : ((φ_idx 0).val : ℤ) ≡ b [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [φ_idx]
          obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
          push_cast at hm
          have hmR : (b : ℝ) = ((φ_idx 0).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
            exact_mod_cast (by linarith : (b : ℤ) = ((φ_idx 0).val : ℤ) + m * (2 ^ t : ℤ))
          apply (Finset.mem_compl.mp hlSc)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
          have : (2 ^ t : ℝ) * (detPhase U / (2 * π)) - ((φ_idx 0).val : ℝ) -
              (m : ℝ) * (2 ^ t : ℝ) = α := by linarith [hα]
          rw [this, abs_of_nonneg hα0]
          have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
          linarith
        have h2 : 1 ≤ l₂ := by
          by_contra hlt
          have h0 := (Finset.mem_filter.mp hl₂).2.2
          have hz : l₂ = 0 := by omega
          subst hz
          have hlSc := (Finset.mem_filter.mp hl₂).2.1
          have hcong : ((φ_idx 0).val : ℤ) ≡ b [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [φ_idx]
          obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
          push_cast at hm
          have hmR : (b : ℝ) = ((φ_idx 0).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
            exact_mod_cast (by linarith : (b : ℤ) = ((φ_idx 0).val : ℤ) + m * (2 ^ t : ℤ))
          apply (Finset.mem_compl.mp hlSc)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
          have : (2 ^ t : ℝ) * (detPhase U / (2 * π)) - ((φ_idx 0).val : ℝ) -
              (m : ℝ) * (2 ^ t : ℝ) = α := by linarith [hα]
          rw [this, abs_of_nonneg hα0]
          have : (2 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
          linarith
        dsimp only at heq
        omega
    refine hmap.trans ?_
    have htele := sum_inv_sq_le (M := H) he
    have hmul := mul_le_mul_of_nonneg_left htele (by norm_num : (0 : ℝ) ≤ 1 / 4)
    convert hmul using 1
    field_simp [he_sub_ne]
  -- Bound each `l ∈ negSet` by `1 / (4 * (-l)^2)` with `-l ≥ e`.
  have hneg_bound : ∑ l ∈ negSet, qdeMeasureProb U t (φ_idx l) ≤
      1 / (4 * ((e : ℝ) - 1)) := by
    have hle_sum : ∑ l ∈ negSet, qdeMeasureProb U t (φ_idx l) ≤
        ∑ l ∈ negSet, (1 : ℝ) / (4 * (-(l : ℝ)) ^ 2) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
      have hlSc := (Finset.mem_filter.mp hl).2.1
      have hlneg := (Finset.mem_filter.mp hl).2.2
      have hcong : ((φ_idx l).val : ℤ) ≡ b + l [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp [φ_idx]
      obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
      push_cast at hm
      have hm_eq : (b + l : ℤ) = ((φ_idx l).val : ℤ) + m * (2 ^ t : ℤ) := by linarith
      set δ : ℝ := x - ((φ_idx l).val : ℝ) - (m : ℝ) * (2 ^ t : ℝ) with hδ
      have hδ_eq : δ = α - (l : ℝ) := by
        have hmR : ((b : ℝ) + (l : ℝ)) = ((φ_idx l).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
          exact_mod_cast hm_eq
        linarith [hδ, hα]
      have hlnegR : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
      have hδ_pos : 0 < δ := by linarith
      have hδ_le_half : |δ| ≤ (2 ^ t : ℝ) / 2 := by
        rw [abs_of_pos hδ_pos, hδ_eq]
        have hH_lb : -((H : ℝ) - 1) ≤ (l : ℝ) := by
          have : -(H - 1 : ℤ) ≤ l := hlIcc.1
          have : -((H : ℤ) - 1) ≤ l := by omega
          exact_mod_cast this
        have h2HR : (2 : ℝ) * (H : ℝ) = (2 ^ t : ℝ) := by exact_mod_cast h2H
        linarith
      have hq := qdeMeasureProb_le_inv_four_sq U t (φ_idx l) m δ hδ
        (abs_pos.mpr hδ_pos.ne') hδ_le_half
      refine hq.trans ?_
      have hsub_le : -(l : ℝ) ≤ δ := by linarith
      have h4l2_pos : 0 < 4 * (-(l : ℝ)) ^ 2 := by
        have : 0 < -(l : ℝ) := by linarith
        positivity
      rw [div_le_div_iff₀ (by positivity) h4l2_pos]
      have hsq : (-(l : ℝ)) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by linarith) hsub_le 2
      linarith
    refine hle_sum.trans ?_
    have hmap : ∑ l ∈ negSet, (1 : ℝ) / (4 * (-(l : ℝ)) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ r ∈ Finset.Icc e H, (1 : ℝ) / (r : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      have hsub : negSet.image (fun l : ℤ ↦ (-l).toNat) ⊆ Finset.Icc e H := by
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hr
        have hlIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
        have hlSc := (Finset.mem_filter.mp hl).2.1
        have hlneg := (Finset.mem_filter.mp hl).2.2
        have hcong : ((φ_idx l).val : ℤ) ≡ b + l [ZMOD ((2 ^ t : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp [φ_idx]
        obtain ⟨m, hm⟩ := Int.ModEq.dvd hcong
        push_cast at hm
        have hmR : ((b : ℝ) + (l : ℝ)) = ((φ_idx l).val : ℝ) + (m : ℝ) * (2 ^ t : ℝ) := by
          exact_mod_cast (by linarith : (b + l : ℤ) = ((φ_idx l).val : ℤ) + m * (2 ^ t : ℤ))
        have hnotS : (e : ℝ) < α - (l : ℝ) := by
          by_contra hle
          push Not at hle
          apply (Finset.mem_compl.mp hlSc)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, ?_⟩⟩
          have hlnegR : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
          have : (2 ^ t : ℝ) * (detPhase U / (2 * π)) - ((φ_idx l).val : ℝ) -
              (m : ℝ) * (2 ^ t : ℝ) = α - (l : ℝ) := by linarith [hα]
          rw [this, abs_of_pos (by linarith)]
          exact hle
        have hneg_l_ge : (e : ℤ) ≤ -l := by
          have : (e : ℝ) - 1 < -(l : ℝ) := by linarith
          have : (e : ℤ) - 1 < -l := by exact_mod_cast this
          omega
        rw [Finset.mem_Icc]
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans' ?_
      rw [Finset.sum_image]
      · refine Finset.sum_le_sum fun l hl ↦ ?_
        have hlneg := (Finset.mem_filter.mp hl).2.2
        have hcast : (((-l).toNat : ℕ) : ℝ) = -(l : ℝ) := by
          have : ((-l).toNat : ℤ) = -l := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        rw [hcast]
        apply le_of_eq
        field_simp
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := (Finset.mem_filter.mp hl₁).2.2
        have h2 := (Finset.mem_filter.mp hl₂).2.2
        dsimp only at heq
        omega
    refine hmap.trans ?_
    have htele := sum_inv_sq_le (M := H) he
    have hmul := mul_le_mul_of_nonneg_left htele (by norm_num : (0 : ℝ) ≤ 1 / 4)
    convert hmul using 1
    field_simp [he_sub_ne]
  calc ∑ l ∈ posSet, qdeMeasureProb U t (φ_idx l) +
        ∑ l ∈ negSet, qdeMeasureProb U t (φ_idx l)
      ≤ 1 / (4 * ((e : ℝ) - 1)) + 1 / (4 * ((e : ℝ) - 1)) := add_le_add hpos_bound hneg_bound
    _ = 1 / (2 * ((e : ℝ) - 1)) := by field_simp [he_sub_ne]; ring

/-! ### Non-degenerate `2 × 2` unitary QDE witness -/

/-- A non-scalar `2 × 2` unitary matrix `diag(1, i) ∈ U(2)` with determinant `i = exp(i π / 2)`. -/
noncomputable def phaseGateUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else Complex.I, by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> funext i <;> fin_cases i <;> simp⟩

/-- Concrete non-degenerate witness: for `U = diag(1, i) ∈ U(2)` with `t = 2`,
`det(U) = i = exp(2π i · 1 / 4)`, so QDE outputs `k₀ = 1 : ZMod 4` with probability `1`. -/
theorem phaseGateUnitary_qde_witness :
    (phaseGateUnitary : Matrix (Fin 2) (Fin 2) ℂ).det = Complex.I ∧
      qdeMeasureProb phaseGateUnitary 2 1 = 1 ∧
      ∀ k : ZMod (2 ^ 2), k ≠ 1 → qdeMeasureProb phaseGateUnitary 2 k = 0 := by
  have hdet : (phaseGateUnitary : Matrix (Fin 2) (Fin 2) ℂ).det = Complex.I := by
    change (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else Complex.I).det = Complex.I
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp
  have hexp : (phaseGateUnitary : Matrix (Fin 2) (Fin 2) ℂ).det =
      Complex.exp (Complex.I * (2 * π * ((1 : ZMod (2 ^ 2)).val : ℝ) / (2 ^ 2 : ℝ))) := by
    rw [hdet]
    have hval : ((1 : ZMod (2 ^ 2)).val : ℝ) = 1 := by
      have : (1 : ZMod (2 ^ 2)).val = 1 := rfl
      exact_mod_cast this
    rw [hval]
    have harg : Complex.I * (2 * (π : ℂ) * (1 : ℂ) / ((2 ^ 2 : ℝ) : ℂ)) =
        (π / 2 : ℂ) * Complex.I := by
      push_cast
      ring
    push_cast
    rw [show Complex.I * (2 * (π : ℂ) * 1 / 2 ^ 2) = (π / 2 : ℂ) * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hres := qdeMeasureProb_eq_one_of_exact_phase phaseGateUnitary 2 1 hexp
  exact ⟨hdet, hres.2.1, hres.2.2⟩

end Papers.arxiv_2504_07497
