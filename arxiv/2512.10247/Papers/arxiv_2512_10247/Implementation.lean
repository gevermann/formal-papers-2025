module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.CompactBump
public import Papers.arxiv_2512_10247.CompactBumpAnalysis
public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.GaussianFilter

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riemann-Sum LCU Block-Encoding of Filtered Operators (`arXiv:2512.10247`, Appendix A)

This module formalizes Appendix A (`app:implementation`) of Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`), including Figure `fig:A_LCU`
and Lemma `lem:implement_Af`.

## Main definitions

* `timeGridStep`, `timeGrid`: uniform discretized time register
  `S_{t_0} = { -T + j * (2T / 2^k) : j ∈ Fin (2^k) }` (lines 583–586).
* `riemannSumOp`, `riemannSumWeight`: Riemann sum approximation `∑ f(t_j) A(t_j) t_0` and
  normalization weight `Z = (2π)^{-1/2} ∑ f(t_j) t_0`.
* `realStatePrepUnitary`: explicit Hermitian unitary `Prep` preparing a real nonnegative unit
  amplitude vector `v` from `|0⟩` via Householder reflection.
* `lcuBlockEncoding`: explicit LCU circuit `(Prep† ⊗ I) W_+ (I ⊗ V_A) W_- (Prep ⊗ I)` from
  Figure `fig:A_LCU` using one call to `V_A` and controlled Heisenberg evolution `e^{± i H t_j}`.

## Main results

* `riemann_sum_error_le`: eq. (603) Riemann sum discretization error bound
  `‖∑ A(t_j) f(t_j) t_0 - ∫_{-T}^T A(t) f(t) dt‖ ≤ (2 T^2 / 2^k) (‖[A, H]‖ M_0 + M_1)`.
* `lcuBlockEncoding_mem_unitaryGroup`, `isHermitian_lcuBlockEncoding`,
  `topLeftBlock_lcuBlockEncoding`, `lcuBlockEncoding_approx_filteredOp`: unitarity, Hermiticity
  preservation, exact top-left block formula, and approximation error bound for the LCU circuit.
* `implement_filteredOp_gaussian`, `implement_filteredOp_compactBump`: Lemma `lem:implement_Af`
  (lines 588–616) for both Gaussian and compactly supported bump filters.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker NNReal
open Matrix MeasureTheory

section TimeGridAndRiemannSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Grid spacing `t_0 = 2T / 2^k` for the `2^k`-point discretization of `[-T, T]`. -/
noncomputable def timeGridStep (T : ℝ) (k : ℕ) : ℝ :=
  2 * T / (2 ^ k : ℝ)

/-- Grid spacing is nonnegative for `0 ≤ T`. -/
theorem timeGridStep_nonneg {T : ℝ} (hT : 0 ≤ T) (k : ℕ) : 0 ≤ timeGridStep T k := by
  unfold timeGridStep; positivity

/-- Grid spacing is strictly positive for `0 < T`. -/
theorem timeGridStep_pos {T : ℝ} (hT : 0 < T) (k : ℕ) : 0 < timeGridStep T k := by
  unfold timeGridStep; positivity

/-- Discretized time points `t_j = -T + j * t_0` on `[-T, T)` (Appendix A, line 585). -/
noncomputable def timeGrid (T : ℝ) (k : ℕ) (j : Fin (2 ^ k)) : ℝ :=
  -T + (j : ℝ) * timeGridStep T k

/-- Every grid point lies in `[-T, T]`, so `|timeGrid T k j| ≤ T` for `0 ≤ T`. -/
theorem abs_timeGrid_le {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (j : Fin (2 ^ k)) :
    |timeGrid T k j| ≤ T := by
  unfold timeGrid timeGridStep
  rw [abs_le]
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hj_lt : (j : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast j.isLt
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  constructor
  · have : 0 ≤ (j : ℝ) * (2 * T / (2 ^ k : ℝ)) := by positivity
    linarith
  · have hdiv : (j : ℝ) * (2 * T / (2 ^ k : ℝ)) ≤ 2 * T := by
      rw [mul_div_assoc', div_le_iff₀ h2k]
      nlinarith
    linarith

/-- Riemann sum operator `∑_{t̄ ∈ S_{t_0}} f(t̄) t_0 A(t̄)` (Appendix A, eq. 598). -/
noncomputable def riemannSumOp (H A : Matrix ι ι ℂ) (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    Matrix ι ι ℂ :=
  ∑ j : Fin (2 ^ k), ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
    heisenbergEvol H A (timeGrid T k j)

/-- Sum formula for `riemannSumOp`. -/
theorem riemannSumOp_eq (H A : Matrix ι ι ℂ) (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    riemannSumOp H A f T k =
      ∑ j : Fin (2 ^ k), ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) •
        heisenbergEvol H A (timeGrid T k j) := by rfl

/-- Scalar normalization weight `Z = (2π)^{-1/2} ∑_{t̄ ∈ S_{t_0}} f(t̄) t_0`. -/
noncomputable def riemannSumWeight (f : ℝ → ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k

/-- Sum formula for `riemannSumWeight`. -/
theorem riemannSumWeight_eq (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    riemannSumWeight f T k =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k := by
  rfl

/-- `riemannSumWeight f T k` is strictly positive whenever `f > 0` everywhere and `T > 0`. -/
theorem riemannSumWeight_pos_of_pos {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < f t) {T : ℝ} (hT : 0 < T)
    (k : ℕ) : 0 < riemannSumWeight f T k := by
  rw [riemannSumWeight_eq]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  have hne : (Finset.univ : Finset (Fin (2 ^ k))).Nonempty :=
    ⟨⟨0, pow_pos (by norm_num) k⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hf _) (timeGridStep_pos hT k)) hne

/-- Lipschitz continuity of Heisenberg evolution:
`‖A(t) - A(s)‖ ≤ ‖A H - H A‖ * |t - s|` for Hermitian `H`. -/
theorem l2_opNorm_heisenbergEvol_sub_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (A : Matrix ι ι ℂ) (t s : ℝ) :
    ‖heisenbergEvol H A t - heisenbergEvol H A s‖ ≤ ‖A * H - H * A‖ * |t - s| := by
  have hftc : ∫ u in s..t, Complex.I • heisenbergEvol H (H * A - A * H) u =
      heisenbergEvol H A t - heisenbergEvol H A s := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_heisenbergEvol H A u) ?_
    exact ((continuous_const (y := Complex.I)).smul
      (continuous_heisenbergEvol H (H * A - A * H))).intervalIntegrable s t
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := fun u : ℝ ↦ Complex.I • heisenbergEvol H (H * A - A * H) u)
    (C := ‖A * H - H * A‖) fun u _ ↦ by
      rw [norm_smul, Complex.norm_I, one_mul, l2_opNorm_heisenbergEvol hH, norm_sub_rev]
  linarith

/-- **Riemann sum error bound** (Appendix A, eq. 603):
for Hermitian `H`, `‖A‖ ≤ 1`, `T ≥ 0`, and continuous `f : ℝ → ℝ` with `|f(t)| ≤ M₀` and
Lipschitz constant `M₁`,
`‖∑ A(t_j) f(t_j) t_0 - ∫_{-T}^{T} A(t) f(t) dt‖ ≤ (2 T^2 / 2^k) * (‖[A, H]‖ M₀ + M₁)`. -/
theorem riemann_sum_error_le {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hAnorm : ‖A‖ ≤ 1)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {M₀ M₁ T : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hT : 0 ≤ T)
    (hf_bd : ∀ t : ℝ, |f t| ≤ M₀) (hf_lip : ∀ t s : ℝ, |f t - f s| ≤ M₁ * |t - s|) (k : ℕ) :
    ‖riemannSumOp H A f T k - ∫ t in -T..T, (f t : ℂ) • heisenbergEvol H A t‖ ≤
      (2 * T ^ 2 / (2 ^ k : ℝ)) * (‖A * H - H * A‖ * M₀ + M₁) := by
  set N : ℕ := 2 ^ k
  set t₀ : ℝ := timeGridStep T k
  have ht₀_nn : 0 ≤ t₀ := div_nonneg (by linarith) (by positivity)
  set pts : ℕ → ℝ := fun j ↦ -T + (j : ℝ) * t₀
  have hpts_0 : pts 0 = -T := by simp [pts]
  have hpts_N : pts N = T := by
    simp only [pts, t₀, timeGridStep, N]
    have hN_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hN_ne]
    ring
  set g : ℝ → Matrix ι ι ℂ := fun t ↦ (f t : ℂ) • heisenbergEvol H A t
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp hf_cont).smul (continuous_heisenbergEvol H A)
  have hpart : ∫ t in -T..T, g t = ∑ j ∈ Finset.range N, ∫ t in pts j..pts (j + 1), g t := by
    rw [← hpts_0, ← hpts_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N)
      fun j _ ↦ hg_cont.intervalIntegrable (pts j) (pts (j + 1))).symm
  have hriem_eq : riemannSumOp H A f T k =
      ∑ j ∈ Finset.range N, ∫ _t in pts j..pts (j + 1), g (pts j) := by
    unfold riemannSumOp
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    rw [intervalIntegral.integral_const]
    have hlen : pts (j + 1) - pts j = t₀ := by simp only [pts]; push_cast; ring
    have hsmul : t₀ • g (pts j) = (t₀ : ℂ) • g (pts j) := by
      ext i₁ i₂; simp [Complex.real_smul]
    rw [hlen, hsmul]
    simp only [g, timeGrid, pts, t₀, smul_smul]
    congr 1
    rw [Complex.ofReal_mul]; ring
  rw [hriem_eq, hpart, ← Finset.sum_sub_distrib]
  set M : ℝ := ‖A * H - H * A‖ * M₀ + M₁
  have hM_nn : 0 ≤ M := by positivity
  have hterm_le : ∀ j ∈ Finset.range N,
      ‖(∫ _t in pts j..pts (j + 1), g (pts j)) - ∫ t in pts j..pts (j + 1), g t‖ ≤
        M * (t₀ ^ 2 / 2) := by
    intro j _
    rw [← intervalIntegral.integral_sub (intervalIntegrable_const)
      (hg_cont.intervalIntegrable _ _)]
    have hle_pts : pts j ≤ pts (j + 1) := by
      simp only [pts]; push_cast; linarith
    have hpt_bd : ∀ t ∈ Set.Icc (pts j) (pts (j + 1)),
        ‖g (pts j) - g t‖ ≤ M * (t - pts j) := by
      intro t ht
      have hsplit : g (pts j) - g t =
          (((f (pts j) - f t) : ℝ) : ℂ) • heisenbergEvol H A (pts j) +
            (f t : ℂ) • (heisenbergEvol H A (pts j) - heisenbergEvol H A t) := by
        simp only [g, Complex.ofReal_sub, sub_smul, smul_sub]
        abel
      rw [hsplit]
      have h1 : ‖(((f (pts j) - f t) : ℝ) : ℂ) • heisenbergEvol H A (pts j)‖ ≤
          M₁ * (t - pts j) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, l2_opNorm_heisenbergEvol hH]
        have hlip := hf_lip (pts j) t
        have habs : |pts j - t| = t - pts j := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        rw [habs] at hlip
        calc
          |f (pts j) - f t| * ‖A‖ ≤ (M₁ * (t - pts j)) * 1 :=
            mul_le_mul hlip hAnorm (norm_nonneg _) (mul_nonneg hM₁ (sub_nonneg.mpr ht.1))
          _ = M₁ * (t - pts j) := mul_one _
      have h2 : ‖(f t : ℂ) • (heisenbergEvol H A (pts j) - heisenbergEvol H A t)‖ ≤
          ‖A * H - H * A‖ * M₀ * (t - pts j) := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hheis := l2_opNorm_heisenbergEvol_sub_le hH A (pts j) t
        have habs : |pts j - t| = t - pts j := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        rw [habs] at hheis
        calc
          |f t| * ‖heisenbergEvol H A (pts j) - heisenbergEvol H A t‖
            ≤ M₀ * (‖A * H - H * A‖ * (t - pts j)) :=
              mul_le_mul (hf_bd t) hheis (norm_nonneg _) hM₀
          _ = ‖A * H - H * A‖ * M₀ * (t - pts j) := by ring
      calc
        ‖(((f (pts j) - f t) : ℝ) : ℂ) • heisenbergEvol H A (pts j) +
            (f t : ℂ) • (heisenbergEvol H A (pts j) - heisenbergEvol H A t)‖
          ≤ ‖(((f (pts j) - f t) : ℝ) : ℂ) • heisenbergEvol H A (pts j)‖ +
              ‖(f t : ℂ) • (heisenbergEvol H A (pts j) - heisenbergEvol H A t)‖ :=
            norm_add_le _ _
        _ ≤ M₁ * (t - pts j) + ‖A * H - H * A‖ * M₀ * (t - pts j) := add_le_add h1 h2
        _ = M * (t - pts j) := by simp only [M]; ring
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ g (pts j) - g t) hle_pts
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hle_pts
      ((continuous_const.sub hg_cont).norm.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      hpt_bd
    have hint_lin : ∫ t in pts j..pts (j + 1), M * (t - pts j) = M * (t₀ ^ 2 / 2) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ M * ((x - pts j) ^ 2 / 2)) (M * (t -
        pts j)) t := by
        intro t
        have h1 := ((hasDerivAt_id t).sub_const (pts j)).pow 2
        have h2 := (h1.div_const 2).const_mul M
        simpa [Pi.pow_apply] using h2.congr_deriv (by simp)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := pts j) (b := pts (j + 1))
        (fun t _ ↦ hd t)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      rw [hftc]
      have hlen : pts (j + 1) - pts j = t₀ := by simp only [pts]; push_cast; ring
      rw [hlen, sub_self]
      ring
    exact (hnorm_le.trans hmono).trans_eq hint_lin
  calc
    ‖∑ j ∈ Finset.range N,
        ((∫ _t in pts j..pts (j + 1), g (pts j)) - ∫ t in pts j..pts (j + 1), g t)‖
      ≤ ∑ j ∈ Finset.range N,
          ‖(∫ _t in pts j..pts (j + 1), g (pts j)) - ∫ t in pts j..pts (j + 1), g t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, M * (t₀ ^ 2 / 2) := Finset.sum_le_sum hterm_le
    _ = (N : ℝ) * (M * (t₀ ^ 2 / 2)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (2 * T ^ 2 / (2 ^ k : ℝ)) * M := by
        simp only [N, t₀, timeGridStep]
        have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [h2k]

/-- Scalar Riemann sum error bound:
`|∑ f(t_j) t_0 - ∫_{-T}^T f(t) dt| ≤ (2 T^2 / 2^k) * M₁`. -/
theorem scalar_riemann_sum_error_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    {M₁ T : ℝ} (hT : 0 ≤ T)
    (hf_lip : ∀ t s : ℝ, |f t - f s| ≤ M₁ * |t - s|) (k : ℕ) :
    |(∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k) - ∫ t in -T..T, f t| ≤
      (2 * T ^ 2 / (2 ^ k : ℝ)) * M₁ := by
  set N : ℕ := 2 ^ k
  set t₀ : ℝ := timeGridStep T k
  set pts : ℕ → ℝ := fun j ↦ -T + (j : ℝ) * t₀
  have hpts_0 : pts 0 = -T := by simp [pts]
  have hpts_N : pts N = T := by
    simp only [pts, t₀, timeGridStep, N]
    have hN_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hN_ne]; ring
  have hpart : ∫ t in -T..T, f t = ∑ j ∈ Finset.range N, ∫ t in pts j..pts (j + 1), f t := by
    rw [← hpts_0, ← hpts_N]
    exact (intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N)
      fun j _ ↦ hf_cont.intervalIntegrable (pts j) (pts (j + 1))).symm
  have hriem_eq : ∑ j : Fin (2 ^ k), f (timeGrid T k j) * t₀ =
      ∑ j ∈ Finset.range N, ∫ _t in pts j..pts (j + 1), f (pts j) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < 2 ^ k := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : pts (j + 1) - pts j = t₀ := by simp only [pts]; push_cast; ring
    rw [hlen, mul_comm]
    rfl
  rw [hriem_eq, hpart, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range N,
      |(∫ _t in pts j..pts (j + 1), f (pts j)) - ∫ t in pts j..pts (j + 1), f t| ≤
        M₁ * (t₀ ^ 2 / 2) := by
    intro j _
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable _ _)]
    have hle_pts : pts j ≤ pts (j + 1) := by
      have ht₀ : 0 ≤ t₀ := div_nonneg (by linarith) (by positivity)
      simp only [pts]; push_cast; linarith
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ f (pts j) - f t) hle_pts
    rw [Real.norm_eq_abs] at hnorm
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hle_pts
      ((continuous_const.sub hf_cont).norm.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have h := hf_lip (pts j) t
        have habs : |pts j - t| = t - pts j := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        rwa [habs] at h
    have hint_lin : ∫ t in pts j..pts (j + 1), M₁ * (t - pts j) = M₁ * (t₀ ^ 2 / 2) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ M₁ * ((x - pts j) ^ 2 / 2)) (M₁ * (t -
        pts j)) t := by
        intro t
        have h1 := ((hasDerivAt_id t).sub_const (pts j)).pow 2
        have h2 := (h1.div_const 2).const_mul M₁
        simpa [Pi.pow_apply] using h2.congr_deriv (by simp)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := pts j) (b := pts (j + 1))
        (fun t _ ↦ hd t)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      rw [hftc]
      have hlen : pts (j + 1) - pts j = t₀ := by simp only [pts]; push_cast; ring
      rw [hlen, sub_self]; ring
    exact (hnorm.trans hmono).trans_eq hint_lin
  calc
    |∑ j ∈ Finset.range N, ((∫ _t in pts j..pts (j + 1), f (pts j)) -
        ∫ t in pts j..pts (j + 1), f t)|
      ≤ ∑ j ∈ Finset.range N,
          |(∫ _t in pts j..pts (j + 1), f (pts j)) - ∫ t in pts j..pts (j + 1), f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, M₁ * (t₀ ^ 2 / 2) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * (M₁ * (t₀ ^ 2 / 2)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (2 * T ^ 2 / (2 ^ k : ℝ)) * M₁ := by
        simp only [N, t₀, timeGridStep]
        have h2k : (2 ^ k : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h2k]

end TimeGridAndRiemannSum

section LCUBlockEncoding

variable {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype ι] [DecidableEq ι]

/-- Explicit Hermitian Householder state-preparation unitary `Prep = 2 |w⟩⟨w| - I` mapping
`|a₀⟩` to any real nonnegative unit vector `v : EuclideanSpace ℂ α`. -/
noncomputable def realStatePrepUnitary (v : EuclideanSpace ℂ α) (a₀ : α) : Matrix α α ℂ :=
  let u : EuclideanSpace ℂ α := Cslib.Quantum.ket a₀ + v
  let w : EuclideanSpace ℂ α := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  (2 : ℂ) • Cslib.Quantum.pureState w - 1

/-- `realStatePrepUnitary v a₀` is Hermitian. -/
theorem isHermitian_realStatePrepUnitary (v : EuclideanSpace ℂ α) (a₀ : α) :
    (realStatePrepUnitary v a₀).IsHermitian := by
  unfold realStatePrepUnitary
  dsimp only
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (isHermitian_pureState _).eq]
  simp

/-- `realStatePrepUnitary v a₀` is unitary and maps `|a₀⟩` to `v` whenever `v` is a unit vector
with `(v.ofLp a₀).im = 0` and `0 ≤ (v.ofLp a₀).re`. -/
theorem realStatePrepUnitary_spec {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) (a₀ : α)
    (hre : 0 ≤ (v.ofLp a₀).re) (him : (v.ofLp a₀).im = 0) :
    realStatePrepUnitary v a₀ ∈ Matrix.unitaryGroup α ℂ ∧
      (realStatePrepUnitary v a₀).toEuclideanLin (Cslib.Quantum.ket a₀) = v := by
  set u : EuclideanSpace ℂ α := Cslib.Quantum.ket a₀ + v
  have hinner_ev : inner ℂ (Cslib.Quantum.ket a₀) v = v.ofLp a₀ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Cslib.Quantum.ket_apply]
  have hu_sq : ‖u‖ ^ 2 = 2 * (1 + (v.ofLp a₀).re) := by
    rw [show u = Cslib.Quantum.ket a₀ + v from rfl, norm_add_sq (𝕜 := ℂ),
      Cslib.Quantum.norm_ket, hv, hinner_ev, RCLike.re_to_complex]
    ring
  have hu_pos : 0 < ‖u‖ := by
    have : 2 ≤ ‖u‖ ^ 2 := by linarith
    nlinarith [norm_nonneg u]
  set w : EuclideanSpace ℂ α := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have hw_norm : ‖w‖ = 1 := by
    rw [show w = ((‖u‖⁻¹ : ℝ) : ℂ) • u from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hunit : realStatePrepUnitary v a₀ ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      (isHermitian_realStatePrepUnitary v a₀).eq]
    change ((2 : ℂ) • Cslib.Quantum.pureState w - 1) *
      ((2 : ℂ) • Cslib.Quantum.pureState w - 1) = 1
    have hsq := Cslib.Quantum.pureState_mul_self_of_norm_eq_one w hw_norm
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hsq, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    have h4 : ((2 : ℂ) * 2) • Cslib.Quantum.pureState w - (2 : ℂ) • Cslib.Quantum.pureState w -
        ((2 : ℂ) • Cslib.Quantum.pureState w - 1) = 1 := by
      norm_num
      rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul]
      abel
    exact h4
  have hmap : (realStatePrepUnitary v a₀).toEuclideanLin (Cslib.Quantum.ket a₀) = v := by
    change ((2 : ℂ) • Cslib.Quantum.pureState w - 1).toEuclideanLin (Cslib.Quantum.ket a₀) = v
    have h1 : (1 : Matrix α α ℂ).toEuclideanLin (Cslib.Quantum.ket a₀) = Cslib.Quantum.ket a₀ := by
      ext i; simp
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1,
      pureState_toEuclideanLin]
    have hv_real : v.ofLp a₀ = ((v.ofLp a₀).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hinner_ue : inner ℂ u (Cslib.Quantum.ket a₀) = ((‖u‖ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [show u = Cslib.Quantum.ket a₀ + v from rfl, inner_add_left,
        inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket, ← inner_conj_symm, hinner_ev,
        hv_real, Complex.conj_ofReal, hu_sq]
      push_cast; ring
    have hinner_we : inner ℂ w (Cslib.Quantum.ket a₀) = ((‖u‖ / 2 : ℝ) : ℂ) := by
      rw [show w = ((‖u‖⁻¹ : ℝ) : ℂ) • u from rfl, inner_smul_left, Complex.conj_ofReal,
        hinner_ue]
      push_cast
      have hne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      field_simp [hne]
    rw [hinner_we, show w = ((‖u‖⁻¹ : ℝ) : ℂ) • u from rfl, smul_smul, smul_smul]
    have hcoef : (2 : ℂ) * (((‖u‖ / 2 : ℝ) : ℂ) * ((‖u‖⁻¹ : ℝ) : ℂ)) = 1 := by
      push_cast
      have hne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu_pos.ne'
      field_simp [hne]
    rw [mul_assoc, hcoef, one_smul]
    simp [u]
  exact ⟨hunit, hmap⟩

/-- Controlled forward/backward Hamiltonian evolution on the `(Fin (2^k) × β) × ι` register,
controlled by the time register `Fin (2^k)` (`W_±` in Figure `fig:A_LCU`). -/
noncomputable def lcuControlledEvol (H : Matrix ι ι ℂ) (T : ℝ) (k : ℕ) (sgn : ℝ) :
    Matrix ((Fin (2 ^ k) × β) × ι) ((Fin (2 ^ k) × β) × ι) ℂ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then timeEvolution H (sgn * timeGrid T k p.1.1) p.2 q.2 else 0

omit [Fintype β] in
/-- Entry formula for `lcuControlledEvol`. -/
theorem lcuControlledEvol_apply (H : Matrix ι ι ℂ) (T : ℝ) (k : ℕ) (sgn : ℝ)
    (p q : (Fin (2 ^ k) × β) × ι) :
    lcuControlledEvol (β := β) H T k sgn p q =
      if p.1 = q.1 then timeEvolution H (sgn * timeGrid T k p.1.1) p.2 q.2 else 0 := by
  rfl

/-- `lcuControlledEvol` is unitary for Hermitian `H`. -/
theorem lcuControlledEvol_mem_unitaryGroup {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (T : ℝ) (k : ℕ) (sgn : ℝ) :
    lcuControlledEvol (β := β) H T k sgn ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × β) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lcuControlledEvol, Matrix.of_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases hpq : p.1 = q.1
  · have hsum : ∑ tb : Fin (2 ^ k) × β, ∑ j : ι,
        (if p.1 = tb then timeEvolution H (sgn * timeGrid T k p.1.1) p.2 j else 0) *
        star (if q.1 = tb then timeEvolution H (sgn * timeGrid T k q.1.1) q.2 j else 0) =
        ∑ j : ι, timeEvolution H (sgn * timeGrid T k p.1.1) p.2 j *
          star (timeEvolution H (sgn * timeGrid T k p.1.1) q.2 j) := by
      rw [Finset.sum_eq_single p.1]
      · simp [hpq]
      · intro tb _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ p.1) h
    rw [hsum]
    have hunit := Matrix.mem_unitaryGroup_iff.mp
      (timeEvolution_mem_unitaryGroup hH (sgn * timeGrid T k p.1.1))
    have hent := congrFun (congrFun hunit p.2) q.2
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hent
    rw [hent]
    by_cases hp2 : p.2 = q.2 <;> simp [Prod.ext_iff, hpq, hp2]
  · have hne : p ≠ q := fun h ↦ hpq (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun tb _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : p.1 = tb
    · have h2 : q.1 ≠ tb := fun h ↦ hpq (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

omit [Fintype β] in
/-- Adjoint of `lcuControlledEvol H T k sgn` equals `lcuControlledEvol H T k (-sgn)`. -/
theorem lcuControlledEvol_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (T : ℝ) (k : ℕ) (sgn : ℝ) :
    (lcuControlledEvol (β := β) H T k sgn)ᴴ = lcuControlledEvol (β := β) H T k (-sgn) := by
  ext p q
  simp only [Matrix.conjTranspose_apply, lcuControlledEvol, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hpq.symm hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hpq hn), hpq]
    have h := congrFun (congrFun
      (timeEvolution_conjTranspose hH (sgn * timeGrid T k q.1.1)) p.2) q.2
    simpa [Matrix.conjTranspose_apply, neg_mul] using h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hpq),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hpq), star_zero]

/-- Lifted block-encoding `I_T ⊗ V_A` acting on `(Fin (2^k) × β) × ι`. -/
def liftBlockEncoding (k : ℕ) (V_A : Matrix (β × ι) (β × ι) ℂ) :
    Matrix ((Fin (2 ^ k) × β) × ι) ((Fin (2 ^ k) × β) × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then V_A (p.1.2, p.2) (q.1.2, q.2) else 0

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] in
/-- Entry formula for `liftBlockEncoding`. -/
theorem liftBlockEncoding_apply (k : ℕ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (p q : (Fin (2 ^ k) × β) × ι) :
    liftBlockEncoding k V_A p q =
      if p.1.1 = q.1.1 then V_A (p.1.2, p.2) (q.1.2, q.2) else 0 := by
  rfl

/-- `liftBlockEncoding k V_A` is unitary when `V_A` is unitary. -/
theorem liftBlockEncoding_mem_unitaryGroup (k : ℕ) {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ) :
    liftBlockEncoding k V_A ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × β) × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftBlockEncoding, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hpq : p.1.1 = q.1.1
  · have hsum : ∑ t : Fin (2 ^ k), ∑ b : β, ∑ j : ι,
        (if p.1.1 = t then V_A (p.1.2, p.2) (b, j) else 0) *
        star (if q.1.1 = t then V_A (q.1.2, q.2) (b, j) else 0) =
        ∑ r : β × ι, V_A (p.1.2, p.2) r * star (V_A (q.1.2, q.2) r) := by
      rw [Finset.sum_eq_single p.1.1]
      · simp [hpq, Fintype.sum_prod_type]
      · intro t _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ p.1.1) h
    rw [hsum]
    have hunit := Matrix.mem_unitaryGroup_iff.mp hV
    have hent := congrFun (congrFun hunit (p.1.2, p.2)) (q.1.2, q.2)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hent
    rw [hent]
    by_cases h2 : (p.1.2, p.2) = (q.1.2, q.2)
    · have hpq' : p = q := by
        cases p with | mk p1 p2 => cases q with | mk q1 q2 =>
        cases p1; cases q1; simp at hpq h2; simp [hpq, h2]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hpq' hn)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by cases h; rfl) h2)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (congrArg (fun x ↦ x.1.1) h) hpq)]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : p.1.1 = t
    · have h2 : q.1.1 ≠ t := fun h ↦ hpq (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

omit [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι] in
/-- `liftBlockEncoding k V_A` is Hermitian when `V_A` is Hermitian. -/
theorem isHermitian_liftBlockEncoding (k : ℕ) {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hV : V_A.IsHermitian) : (liftBlockEncoding k V_A).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, liftBlockEncoding, Matrix.of_apply]
  by_cases h : p.1.1 = q.1.1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h.symm hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    exact congrFun (congrFun hV.eq (p.1.2, p.2)) (q.1.2, q.2)
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm h),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), star_zero]

/-- Lifted state-preparation unitary `(Prep ⊗ I_B) ⊗ I_ι` on `(Fin (2^k) × β) × ι`. -/
def liftTimePrep {k : ℕ} (Prep : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix ((Fin (2 ^ k) × β) × ι) ((Fin (2 ^ k) × β) × ι) ℂ :=
  (Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)

omit [Fintype β] [Fintype ι] in
/-- Expansion formula for `liftTimePrep`. -/
theorem liftTimePrep_eq {k : ℕ} (Prep : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    liftTimePrep (β := β) (ι := ι) Prep =
      (Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  rfl

/-- Amplitude vector `v_j = √(f(t_j) t_0 / (Z √(2π)))` for the LCU state preparation circuit. -/
noncomputable def lcuAmplitudeVec (f : ℝ → ℝ) (T : ℝ) (k : ℕ) : EuclideanSpace ℂ (Fin (2 ^ k)) :=
  WithLp.toLp 2 fun j : Fin (2 ^ k) ↦
    ((Real.sqrt (f (timeGrid T k j) * timeGridStep T k /
      (Real.sqrt (2 * Real.pi) * riemannSumWeight f T k)) : ℝ) : ℂ)

/-- The LCU amplitude vector is a real nonnegative unit vector whenever `f ≥ 0` and `Z > 0`. -/
theorem lcuAmplitudeVec_spec {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    ‖lcuAmplitudeVec f T k‖ = 1 ∧
    ∀ j : Fin (2 ^ k), 0 ≤ ((lcuAmplitudeVec f T k).ofLp j).re ∧
      ((lcuAmplitudeVec f T k).ofLp j).im = 0 := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ht0 : 0 ≤ timeGridStep T k := div_nonneg (by linarith) (by positivity)
  have hnorm : ‖lcuAmplitudeVec f T k‖ = 1 := by
    have hsq : ‖lcuAmplitudeVec f T k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [lcuAmplitudeVec, WithLp.ofLp_toLp, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hterm : ∀ j : Fin (2 ^ k),
          (Real.sqrt (f (timeGrid T k j) * timeGridStep T k /
            (Real.sqrt (2 * Real.pi) * riemannSumWeight f T k))) ^ 2 =
          f (timeGrid T k j) * timeGridStep T k /
            (Real.sqrt (2 * Real.pi) * riemannSumWeight f T k) := fun j ↦
        Real.sq_sqrt (div_nonneg (mul_nonneg (hf_nn _) ht0) (mul_pos hpi hZ).le)
      simp_rw [hterm, ← Finset.sum_div]
      have hsum_eq : ∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k =
          Real.sqrt (2 * Real.pi) * riemannSumWeight f T k := by
        unfold riemannSumWeight
        rw [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
      rw [hsum_eq, div_self (mul_pos hpi hZ).ne']
    nlinarith [norm_nonneg (lcuAmplitudeVec f T k)]
  refine ⟨hnorm, fun j ↦ ⟨?_, ?_⟩⟩
  · simp [lcuAmplitudeVec, Real.sqrt_nonneg]
  · simp [lcuAmplitudeVec]

/-- Explicit LCU block-encoding circuit of Figure `fig:A_LCU` (Appendix A, line 615):
`U_LCU = (Prep† ⊗ I_B ⊗ I) W_+ (I_T ⊗ V_A) W_- (Prep ⊗ I_B ⊗ I)`,
using exactly 1 call to `V_A` and controlled Heisenberg evolution `e^{± i H t_j}`. -/
noncomputable def lcuBlockEncoding (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    Matrix ((Fin (2 ^ k) × β) × ι) ((Fin (2 ^ k) × β) × ι) ℂ :=
  let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let Prep := realStatePrepUnitary (lcuAmplitudeVec f T k) t0
  let P_lift := liftTimePrep (β := β) (ι := ι) Prep
  P_liftᴴ * lcuControlledEvol H T k 1 * liftBlockEncoding k V_A *
    lcuControlledEvol H T k (-1) * P_lift

/-- Product expansion formula for `lcuBlockEncoding`. -/
theorem lcuBlockEncoding_eq (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
    let P_lift := liftTimePrep (β := β) (ι := ι) (realStatePrepUnitary (lcuAmplitudeVec f T k) t0)
    lcuBlockEncoding H V_A f T k =
      P_liftᴴ * lcuControlledEvol H T k 1 * liftBlockEncoding k V_A *
        lcuControlledEvol H T k (-1) * P_lift := by
  rfl

/-- `lcuBlockEncoding` is unitary whenever `H` is Hermitian, `V_A` is unitary, `f ≥ 0`,
`T ≥ 0`, and `riemannSumWeight f T k > 0`. -/
theorem lcuBlockEncoding_mem_unitaryGroup {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    lcuBlockEncoding H V_A f T k ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × β) × ι) ℂ := by
  set t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  have hamp := lcuAmplitudeVec_spec hf_nn hT hZ
  have hprep := (realStatePrepUnitary_spec hamp.1 t0 (hamp.2 t0).1 (hamp.2 t0).2).1
  have hPlift : liftTimePrep (β := β) (ι := ι) (realStatePrepUnitary (lcuAmplitudeVec f T k) t0) ∈
      Matrix.unitaryGroup ((Fin (2 ^ k) × β) × ι) ℂ := by
    unfold liftTimePrep
    have h1 : (realStatePrepUnitary (lcuAmplitudeVec f T k) t0 ⊗ₖ (1 : Matrix β β ℂ)) ∈
        Matrix.unitaryGroup (Fin (2 ^ k) × β) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hP := Matrix.mem_unitaryGroup_iff.mp hprep
      rw [Matrix.star_eq_conjTranspose] at hP
      rw [hP, Matrix.one_kronecker_one]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have h1' := Matrix.mem_unitaryGroup_iff.mp h1
    rw [Matrix.star_eq_conjTranspose] at h1'
    rw [h1', Matrix.one_kronecker_one]
  have hPliftH : (liftTimePrep (β := β) (ι := ι)
      (realStatePrepUnitary (lcuAmplitudeVec f T k) t0))ᴴ ∈
      Matrix.unitaryGroup ((Fin (2 ^ k) × β) × ι) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hPlift
  have hW1 := lcuControlledEvol_mem_unitaryGroup (β := β) hH T k 1
  have hW2 := lcuControlledEvol_mem_unitaryGroup (β := β) hH T k (-1)
  have hVA := liftBlockEncoding_mem_unitaryGroup k hV
  unfold lcuBlockEncoding
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Submonoid.mul_mem _ hPliftH hW1) hVA) hW2) hPlift

/-- `lcuBlockEncoding` is Hermitian whenever `H` and `V_A` are Hermitian. -/
theorem isHermitian_lcuBlockEncoding {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A.IsHermitian) (f : ℝ → ℝ) (T : ℝ) (k : ℕ) :
    (lcuBlockEncoding H V_A f T k).IsHermitian := by
  unfold lcuBlockEncoding
  dsimp only
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    lcuControlledEvol_conjTranspose hH T k (-1), neg_neg,
    lcuControlledEvol_conjTranspose hH T k 1,
    (isHermitian_liftBlockEncoding k hV).eq, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- Exact top-left block formula for Figure `fig:A_LCU`:
`(⟨0_T, b₀| ⊗ I) U_LCU (|0_T, b₀⟩ ⊗ I) = Z⁻¹ (2π)^{-1/2} ∑ f(t_j) t_0 A(t_j)`. -/
theorem topLeftBlock_lcuBlockEncoding {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {b₀ : β}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
    topLeftBlock (lcuBlockEncoding H V_A f T k) (t0, b₀) =
      ((riemannSumWeight f T k)⁻¹ : ℂ) •
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H (topLeftBlock V_A b₀) f T k) := by
  intro t0
  set v := lcuAmplitudeVec f T k
  set Prep := realStatePrepUnitary v t0
  have hamp := lcuAmplitudeVec_spec hf_nn hT hZ
  have hprep_spec := realStatePrepUnitary_spec hamp.1 t0 (hamp.2 t0).1 (hamp.2 t0).2
  have hPrep_col : ∀ j : Fin (2 ^ k), Prep j t0 = v.ofLp j := by
    intro j
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin (2 ^ k)) ↦ w.ofLp j) hprep_spec.2
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using h
  have hPrepH_row : ∀ j : Fin (2 ^ k), Prepᴴ t0 j = star (v.ofLp j) := by
    intro j
    rw [Matrix.conjTranspose_apply, hPrep_col j]
  have hv_sq : ∀ j : Fin (2 ^ k), star (v.ofLp j) * v.ofLp j =
      ((riemannSumWeight f T k)⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ((f (timeGrid T k j) * timeGridStep T k : ℝ) : ℂ) := by
    intro j
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have ht0 : 0 ≤ timeGridStep T k := div_nonneg (by linarith) (by positivity)
    have harg : 0 ≤ f (timeGrid T k j) * timeGridStep T k /
        (Real.sqrt (2 * Real.pi) * riemannSumWeight f T k) :=
      div_nonneg (mul_nonneg (hf_nn _) ht0) (mul_pos hpi hZ).le
    simp only [v, lcuAmplitudeVec, WithLp.ofLp_toLp, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt harg]
    push_cast
    field_simp [hpi.ne', hZ.ne']
  ext i₁ i₂
  simp only [topLeftBlock_apply, lcuBlockEncoding, liftTimePrep, Matrix.smul_apply, smul_eq_mul,
    riemannSumOp, Matrix.sum_apply, Finset.mul_sum]
  -- Evaluate the matrix product `(P† * W₊ * V_lift * W₋ * P) ((t0, b₀), i₁) ((t0, b₀), i₂)`.
  have hP_entry : ∀ (p : (Fin (2 ^ k) × β) × ι),
      ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) p ((t0, b₀), i₂) =
        if p.1.2 = b₀ ∧ p.2 = i₂ then v.ofLp p.1.1 else 0 := by
    intro p
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, hPrep_col]
    split_ifs <;> simp_all
  have hPH_entry : ∀ (p : (Fin (2 ^ k) × β) × ι),
      ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ ((t0, b₀), i₁) p =
        if p.1.2 = b₀ ∧ p.2 = i₁ then star (v.ofLp p.1.1) else 0 := by
    intro p
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hPrep_col,
      star_mul']
    split_ifs <;> simp_all
  -- Collapse the outer sums over `P†` and `P` using the Kronecker deltas!
  have hmiddle : ∀ (j : Fin (2 ^ k)),
      (lcuControlledEvol (β := β) H T k 1 * liftBlockEncoding k V_A *
        lcuControlledEvol (β := β) H T k (-1))
        ((j, b₀), i₁) ((j, b₀), i₂) =
      heisenbergEvol H (topLeftBlock V_A b₀) (timeGrid T k j) i₁ i₂ := by
    intro j
    simp only [Matrix.mul_apply, lcuControlledEvol, liftBlockEncoding, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hsum1 :
        ∑ a : Fin (2 ^ k), ∑ b : β, ∑ x : ι,
          (∑ c : Fin (2 ^ k), ∑ d : β, ∑ y : ι,
            (if (j, b₀) = (c, d) then timeEvolution H (1 * timeGrid T k j) i₁ y else 0) *
            (if c = a then V_A (d, y) (b, x) else 0)) *
          (if (a, b) = (j, b₀) then timeEvolution H (-1 * timeGrid T k a) x i₂ else 0) =
        ∑ x : ι, (∑ y : ι, timeEvolution H (timeGrid T k j) i₁ y * V_A (b₀, y) (b₀, x)) *
          timeEvolution H (-timeGrid T k j) x i₂ := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single b₀]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [↓reduceIte, neg_one_mul]
          congr 1
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single b₀]
            · refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp
            · intro d _ hd; simp [Ne.symm hd]
            · intro h; exact absurd (Finset.mem_univ b₀) h
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsum1]
    simp [heisenbergEvol_eq_mul, Matrix.mul_apply, topLeftBlock_apply]
  -- Now evaluate the full 5-factor matrix product entry `((t0, b₀), i₁), ((t0, b₀), i₂)`:
  have houter :
      (((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ *
        lcuControlledEvol (β := β) H T k 1 * liftBlockEncoding k V_A *
        lcuControlledEvol (β := β) H T k (-1) *
        ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)))
        ((t0, b₀), i₁) ((t0, b₀), i₂) =
      ∑ j : Fin (2 ^ k), star (v.ofLp j) * v.ofLp j *
        heisenbergEvol H (topLeftBlock V_A b₀) (timeGrid T k j) i₁ i₂ := by
    set M := lcuControlledEvol (β := β) H T k 1 * liftBlockEncoding k V_A *
      lcuControlledEvol (β := β) H T k (-1)
    have hM_diag : ∀ (j₁ j₂ : Fin (2 ^ k)), j₁ ≠ j₂ →
        M ((j₁, b₀), i₁) ((j₂, b₀), i₂) = 0 := by
      intro j₁ j₂ hj
      simp only [M, Matrix.mul_apply, lcuControlledEvol, liftBlockEncoding, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ ↦
        Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases ha : a = j₂
      · subst ha
        have hinner : ∑ c : Fin (2 ^ k), ∑ d : β, ∑ y : ι,
            (if (j₁, b₀) = (c, d) then timeEvolution H (1 * timeGrid T k j₁) i₁ y else 0) *
            (if c = a then V_A (d, y) (b, x) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦
            Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hc : c = a
          · subst hc; simp [hj]
          · simp [hc]
        rw [hinner, zero_mul]
      · simp [ha]
    have hassoc :
        ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ *
          lcuControlledEvol H T k 1 * liftBlockEncoding k V_A *
          lcuControlledEvol H T k (-1) *
          ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) =
        ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ * M *
          ((Prep ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) := by
      simp only [M, Matrix.mul_assoc]
    rw [hassoc]
    simp only [Matrix.mul_apply, hP_entry, hPH_entry, Fintype.sum_prod_type]
    calc
      ∑ j₂ : Fin (2 ^ k), ∑ b₂ : β, ∑ x₂ : ι,
          (∑ j₁ : Fin (2 ^ k), ∑ b₁ : β, ∑ x₁ : ι,
            (if b₁ = b₀ ∧ x₁ = i₁ then star (v.ofLp j₁) else 0) * M ((j₁, b₁), x₁) ((j₂, b₂), x₂)) *
          (if b₂ = b₀ ∧ x₂ = i₂ then v.ofLp j₂ else 0)
        = ∑ j₂ : Fin (2 ^ k),
            (∑ j₁ : Fin (2 ^ k), star (v.ofLp j₁) * M ((j₁, b₀), i₁) ((j₂, b₀),
              i₂)) * v.ofLp j₂ := by
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_eq_single b₀]
          · rw [Finset.sum_eq_single i₂]
            · simp only [and_self, ↓reduceIte]
              congr 1
              refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
              rw [Finset.sum_eq_single b₀]
              · rw [Finset.sum_eq_single i₁]
                · simp
                · intro x₁ _ hx₁; simp [hx₁]
                · intro h; exact absurd (Finset.mem_univ i₁) h
              · intro b₁ _ hb₁; simp [hb₁]
              · intro h; exact absurd (Finset.mem_univ b₀) h
            · intro x₂ _ hx₂; simp [hx₂]
            · intro h; exact absurd (Finset.mem_univ i₂) h
          · intro b₂ _ hb₂; simp [hb₂]
          · intro h; exact absurd (Finset.mem_univ b₀) h
      _ = ∑ j : Fin (2 ^ k), star (v.ofLp j) * v.ofLp j *
            heisenbergEvol H (topLeftBlock V_A b₀) (timeGrid T k j) i₁ i₂ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · rw [hmiddle j]; ring
          · intro j₁ _ hj₁; rw [hM_diag j₁ j hj₁, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
  rw [houter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hv_sq j]
  ring

/-- Error bound for `lcuBlockEncoding`: if `V_A` is an exact block-encoding of `A` (`‖A‖ ≤ 1`),
`f ≥ 0`, `T ≥ 0`, and `Z = riemannSumWeight f T k > 0`, then
`‖topLeftBlock U_LCU (0, b₀) - Â_f‖ ≤ |1 - Z| + ‖(2π)^{-1/2} riemannSumOp - Â_f‖`. -/
theorem lcuBlockEncoding_approx_filteredOp {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {b₀ : β}
    (hH : H.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
    ‖topLeftBlock (lcuBlockEncoding H V_A f T k) (t0, b₀) -
        filteredOp H A (fun t ↦ (f t : ℂ))‖ ≤
      |1 - riemannSumWeight f T k| +
        ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A f T k -
          filteredOp H A (fun t ↦ (f t : ℂ))‖ := by
  intro t0
  set Z := riemannSumWeight f T k
  set S : Matrix ι ι ℂ := ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A f T k
  have hS_norm : ‖S‖ ≤ Z := by
    rw [show S = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A f T k from rfl,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hriem : ‖riemannSumOp H A f T k‖ ≤
        ∑ j : Fin (2 ^ k), f (timeGrid T k j) * timeGridStep T k := by
      unfold riemannSumOp
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have ht0 : 0 ≤ timeGridStep T k := div_nonneg (by linarith) (by positivity)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hf_nn _) ht0),
        l2_opNorm_heisenbergEvol hH]
      calc
        f (timeGrid T k j) * timeGridStep T k * ‖A‖
          ≤ f (timeGrid T k j) * timeGridStep T k * 1 :=
            mul_le_mul_of_nonneg_left hAnorm (mul_nonneg (hf_nn _) ht0)
        _ = f (timeGrid T k j) * timeGridStep T k := mul_one _
    unfold Z riemannSumWeight
    exact mul_le_mul_of_nonneg_left hriem (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [topLeftBlock_lcuBlockEncoding hf_nn hT hZ, hVA.topLeftBlock_eq]
  have hsplit : (Z : ℂ)⁻¹ • S - filteredOp H A (fun t ↦ (f t : ℂ)) =
      (((Z⁻¹ - 1 : ℝ) : ℂ) • S) + (S - filteredOp H A (fun t ↦ (f t : ℂ))) := by
    rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_smul, one_smul]
    abel
  change ‖(Z : ℂ)⁻¹ • S - filteredOp H A (fun t ↦ (f t : ℂ))‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have habs_eq : |Z⁻¹ - 1| = |1 - Z| / Z := by
    have h1 : Z⁻¹ - 1 = (1 - Z) / Z := by field_simp [hZ.ne']
    rw [h1, abs_div, abs_of_pos hZ]
  rw [habs_eq]
  calc
    |1 - Z| / Z * ‖S‖ ≤ |1 - Z| / Z * Z :=
      mul_le_mul_of_nonneg_left hS_norm (div_nonneg (abs_nonneg _) hZ.le)
    _ = |1 - Z| := div_mul_cancel₀ _ hZ.ne'

end LCUBlockEncoding

section ImplementFilteredOp

variable {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- **Lemma `lem:implement_Af` (Gaussian case)** (Appendix A, lines 588–616 of `arXiv:2512.10247`):
for any Hermitian `H`, observable `‖A‖ ≤ 1` with exact block-encoding `V_A`, Gaussian width
`σ > 0`, and precision `ε ∈ (0, 1/2]`, there exist truncation time `T > 0` and grid resolution `k`
such that the 1-call LCU circuit `lcuBlockEncoding H V_A (gaussianFilter σ) T k` is an
`ε`-approximate block-encoding of `Â_f` with total controlled Heisenberg evolution time
`2 * T ≤ 6 * √(log(1 / ε)) / σ`. -/
theorem implement_filteredOp_gaussian {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    {b₀ : β} {σ ε : ℝ}
    (hH : H.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hσ : 0 < σ) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ (T : ℝ) (k : ℕ), 0 < T ∧
      2 * T ≤ 6 * Real.sqrt (Real.log (1 / ε)) / σ ∧
      IsBlockEncoding (lcuBlockEncoding H V_A (gaussianFilter σ) T k)
        (⟨0, pow_pos (by norm_num) k⟩, b₀)
        (filteredOp H A (gaussianFilterC σ)) ε := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 / ε) := by
    have h2 : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]; linarith
    have := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith
  set T : ℝ := 3 * Real.sqrt (Real.log (1 / ε)) / σ
  have hT_pos : 0 < T := by positivity
  have h2T : 2 * T ≤ 6 * Real.sqrt (Real.log (1 / ε)) / σ := by
    simp only [T]; ring_nf; exact le_refl _
  -- Tail integral bound: `(2π)^{-1/2} ∫_{|t|>T} f(t) dt ≤ ε / 4`.
  have htail : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t ≤ ε / 4 := by
    have htb := tail_integral_gaussianFilter_le hσ hT_pos
    have hσT : σ * T = 3 * Real.sqrt (Real.log (1 / ε)) := by
      simp only [T]; field_simp [hσ.ne']
    have hσT_ge1 : (2 : ℝ) ≤ σ * T := by
      rw [hσT]
      have hrt : (2 / 3 : ℝ) ≤ Real.sqrt (Real.log (1 / ε)) := by
        rw [Real.le_sqrt (by norm_num) hlog_pos.le]; linarith
      linarith
    have hsq : σ ^ 2 * T ^ 2 / 2 = (9 / 2 : ℝ) * Real.log (1 / ε) := by
      have : σ ^ 2 * T ^ 2 = (σ * T) ^ 2 := by ring
      rw [this, hσT, mul_pow, Real.sq_sqrt hlog_pos.le]
      ring
    have hexp_le : Real.exp (-(σ ^ 2 * T ^ 2 / 2)) ≤ ε / 4 := by
      rw [hsq]
      have h1 : (9 / 2 : ℝ) * Real.log (1 / ε) ≥ Real.log (4 / ε) := by
        have h4 : Real.log 4 ≤ 3 * Real.log (1 / ε) := by
          have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          have h2le : Real.log 2 ≤ Real.log (1 / ε) :=
            Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
          linarith [Real.log_two_gt_d9]
        have hdiv : Real.log (4 / ε) = Real.log 4 + Real.log (1 / ε) := by
          rw [one_div, Real.log_div (by norm_num) hε.ne', Real.log_inv]
          ring
        linarith
      have h2 := Real.exp_le_exp.mpr (neg_le_neg h1)
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε), inv_div] at h2
      rwa [← Real.exp_neg] at h2
    have hpref : (Real.sqrt (2 * Real.pi))⁻¹ * (2 / (σ * T)) ≤ 1 := by
      have hpi1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three]
      have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi1
      have hdiv1 : 2 / (σ * T) ≤ 1 := (div_le_one (by linarith)).mpr hσT_ge1
      nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)),
        div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ σ * T)]
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((2 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left htb (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (2 / (σ * T))) * Real.exp (-(σ ^ 2 * T ^ 2 / 2)) := by
          ring
      _ ≤ 1 * (ε / 4) := mul_le_mul hpref hexp_le (Real.exp_nonneg _) zero_le_one
      _ = ε / 4 := one_mul _
  -- Choose `k` large enough that both scalar and operator Riemann sum errors are `≤ ε / 4`.
  set M_op : ℝ := ‖A * H - H * A‖ * σ + σ ^ 2
  have hM_op_pos : 0 < M_op := by positivity
  set targetN : ℝ := 8 * T ^ 2 * (M_op + σ ^ 2) / ε + 1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, targetN ≤ (2 ^ k : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt targetN
    refine ⟨n, le_trans hn.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hriem_small : (2 * T ^ 2 / (2 ^ k : ℝ)) * (M_op + σ ^ 2) ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2k_pos]
    have h1 : 8 * T ^ 2 * (M_op + σ ^ 2) / ε ≤ (2 ^ k : ℝ) := by
      simp only [targetN] at hk; linarith
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  have hf_lip : ∀ t s : ℝ, |gaussianFilter σ t - gaussianFilter σ s| ≤ σ ^ 2 * |t - s| := by
    intro t s
    have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (s := Set.univ) (C := Real.toNNReal (σ ^ 2))
      (fun x _ ↦ (hasDerivAt_gaussianFilter σ x).differentiableAt)
      (fun x _ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ (sq_nonneg σ)]
        exact abs_deriv_gaussianFilter_le σ x)
      convex_univ
    have hdist := hlip.dist_le_mul t (Set.mem_univ t) s (Set.mem_univ s)
    simpa [Real.dist_eq, Real.coe_toNNReal _ (sq_nonneg σ)] using hdist
  have hpi_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [Real.pi_gt_three]
  have hpi_inv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi_ge1
  -- Scalar weight error `|1 - Z| ≤ ε / 2`, so `Z ≥ 1 - ε / 2 ≥ 3 / 4 > 0`.
  have hZ_err : |1 - riemannSumWeight (gaussianFilter σ) T k| ≤ ε / 2 := by
    have hsc := scalar_riemann_sum_error_le (continuous_gaussianFilter σ) hT_pos.le
      hf_lip k
    have htrunc_eq : 1 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in -T..T, gaussianFilter σ t =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t := by
      have hfull := integral_gaussianFilter hσ
      have hint := integrable_gaussianFilter hσ
      have hadd := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hint
      have hae : {t : ℝ | T < |t|} =ᵐ[volume] (Set.Ioc (-T) T)ᶜ := by
        have hdiff : ({t : ℝ | T < |t|} : Set ℝ) ⊆ (Set.Ioc (-T) T)ᶜ := by
          intro t ht
          simp only [Set.mem_ofPred_eq] at ht
          simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le]
          rcases lt_or_ge t 0 with hneg | hpos
          · left; rw [abs_of_neg hneg] at ht; linarith
          · right; rw [abs_of_nonneg hpos] at ht; linarith
        have hcompl_sub : (Set.Ioc (-T) T)ᶜ \ {t : ℝ | T < |t|} ⊆ {-T} := by
          intro t ht
          simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
            Set.mem_ofPred_eq, not_lt] at ht
          have habs : -T ≤ t ∧ t ≤ T := abs_le.mp ht.2
          rcases ht.1 with h1 | h2
          · exact Set.mem_singleton_iff.mpr (le_antisymm h1 habs.1)
          · linarith
        refine (MeasureTheory.ae_eq_set).mpr ⟨?_, ?_⟩
        · simp [Set.sdiff_eq_empty.mpr hdiff]
        · exact measure_mono_null hcompl_sub (measure_singleton _)
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← hfull, ← mul_sub,
        (eq_sub_of_add_eq' hadd).symm, MeasureTheory.setIntegral_congr_set hae.symm]
    have hsplit : 1 - riemannSumWeight (gaussianFilter σ) T k =
        (1 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in -T..T, gaussianFilter σ t) -
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ((∑ j : Fin (2 ^ k), gaussianFilter σ (timeGrid T k j) * timeGridStep T k) -
              ∫ t in -T..T, gaussianFilter σ t) := by
      unfold riemannSumWeight; ring
    rw [hsplit, htrunc_eq]
    have htail_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
          fun t _ ↦ gaussianFilter_nonneg hσ.le t)
    calc
      |(Real.sqrt (2 * Real.pi))⁻¹ * (∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t) -
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ((∑ j : Fin (2 ^ k), gaussianFilter σ (timeGrid T k j) * timeGridStep T k) -
              ∫ t in -T..T, gaussianFilter σ t)|
        ≤ |(Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t| +
            |(Real.sqrt (2 * Real.pi))⁻¹ *
              ((∑ j : Fin (2 ^ k), gaussianFilter σ (timeGrid T k j) * timeGridStep T k) -
                ∫ t in -T..T, gaussianFilter σ t)| := abs_sub _ _
      _ ≤ ε / 4 + 1 * ((2 * T ^ 2 / (2 ^ k : ℝ)) * σ ^ 2) := by
          rw [abs_of_nonneg htail_nn, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact add_le_add htail (mul_le_mul hpi_inv_le1 hsc (abs_nonneg _) zero_le_one)
      _ ≤ ε / 4 + ε / 4 := by
          have : (2 * T ^ 2 / (2 ^ k : ℝ)) * σ ^ 2 ≤ (2 * T ^ 2 / (2 ^ k : ℝ)) * (M_op + σ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = ε / 2 := by ring
  have hZ_pos : 0 < riemannSumWeight (gaussianFilter σ) T k := by
    have := (abs_le.mp hZ_err).2
    linarith
  -- Operator error `‖S - Â_f‖ ≤ ε / 2`.
  have hop_err : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (gaussianFilter σ) T k -
      filteredOp H A (gaussianFilterC σ)‖ ≤ ε / 2 := by
    set trunc := truncatedFilteredOp H A (gaussianFilterC σ) T
    have hsplit : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (gaussianFilter σ) T k -
        filteredOp H A (gaussianFilterC σ) =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (gaussianFilter σ) T k - trunc) -
          (filteredOp H A (gaussianFilterC σ) - trunc) := by abel
    rw [hsplit]
    have h1 : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (gaussianFilter σ) T k -
        trunc‖ ≤ ε / 4 := by
      have htrunc_def : trunc = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
          ∫ t in -T..T, (gaussianFilter σ t : ℂ) • heisenbergEvol H A t := by
        rw [show trunc = truncatedFilteredOp H A (gaussianFilterC σ) T from rfl,
          truncatedFilteredOp_eq_integral]
        congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ by rw [gaussianFilterC_apply]
      rw [htrunc_def, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hre := riemann_sum_error_le hH hAnorm (continuous_gaussianFilter σ) hσ.le (sq_nonneg σ)
        hT_pos.le (abs_gaussianFilter_le hσ.le) hf_lip k
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ *
            ‖riemannSumOp H A (gaussianFilter σ) T k -
              ∫ t in -T..T, (gaussianFilter σ t : ℂ) • heisenbergEvol H A t‖
          ≤ 1 * ((2 * T ^ 2 / (2 ^ k : ℝ)) * M_op) :=
            mul_le_mul hpi_inv_le1 hre (norm_nonneg _) zero_le_one
        _ ≤ ε / 4 := by
            have : (2 * T ^ 2 / (2 ^ k : ℝ)) * M_op ≤
                (2 * T ^ 2 / (2 ^ k : ℝ)) * (M_op + σ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [sq_nonneg σ]) (by positivity)
            linarith
    have h2 : ‖filteredOp H A (gaussianFilterC σ) - trunc‖ ≤ ε / 4 := by
      have htr := l2_opNorm_filteredOp_sub_truncated_le hH A (integrable_gaussianFilterC hσ)
        hT_pos.le
      have hnorm_eq : ∫ t in {t : ℝ | T < |t|}, ‖gaussianFilterC σ t‖ =
          ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t := by
        refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
          fun t _ ↦ ?_
        rw [gaussianFilterC_apply, Complex.norm_real,
          Real.norm_of_nonneg (gaussianFilter_nonneg hσ.le t)]
      rw [hnorm_eq] at htr
      have htail_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
            fun t _ ↦ gaussianFilter_nonneg hσ.le t)
      calc
        ‖filteredOp H A (gaussianFilterC σ) - trunc‖
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t) * ‖A‖ :=
            htr
        _ ≤ (ε / 4) * 1 := mul_le_mul htail hAnorm (norm_nonneg _) (by positivity)
        _ = ε / 4 := mul_one _
    calc
      ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (gaussianFilter σ) T k - trunc) -
          (filteredOp H A (gaussianFilterC σ) - trunc)‖
        ≤ ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (gaussianFilter σ) T k - trunc‖ +
            ‖filteredOp H A (gaussianFilterC σ) - trunc‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
      _ = ε / 2 := by ring
  refine ⟨T, k, hT_pos, h2T,
    lcuBlockEncoding_mem_unitaryGroup hH hVA.unitary (gaussianFilter_nonneg hσ.le) hT_pos.le hZ_pos,
    ?_⟩
  have happrox := lcuBlockEncoding_approx_filteredOp hH hAnorm hVA (gaussianFilter_nonneg hσ.le)
    hT_pos.le hZ_pos
  have hfc : (fun t ↦ (gaussianFilter σ t : ℂ)) = gaussianFilterC σ :=
    funext fun t ↦ (gaussianFilterC_apply σ t).symm
  rw [hfc] at happrox
  linarith

/-- **Lemma `lem:implement_Af` (Compact bump case)** (Appendix A, lines 588–616 of
`arXiv:2512.10247`): there exists a universal constant `C > 0` such that for any Hermitian `H`,
observable `‖A‖ ≤ 1` with exact block-encoding `V_A`, gap `Δ > 0`, and precision
`ε ∈ (0, exp(-exp 1)]`, there exist truncation time `T > 0` and grid resolution `k` such that
`lcuBlockEncoding H V_A (compactBump Δ) T k` is an `ε`-approximate block-encoding of
`Â_{f_Δ}` with controlled Heisenberg evolution time
`2 * T ≤ C * log(1 / ε) * (log(log(1 / ε)))^3 / Δ`. -/
theorem implement_filteredOp_compactBump :
    ∃ C : ℝ, 0 < C ∧ ∀ {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
      {b₀ : β} {Δ ε : ℝ},
      H.IsHermitian → ‖A‖ ≤ 1 → IsBlockEncoding V_A b₀ A 0 →
      0 < Δ → 0 < ε → ε ≤ Real.exp (-Real.exp 1) →
      ∃ (T : ℝ) (k : ℕ), 0 < T ∧
        2 * T ≤ C * Real.log (1 / ε) * (Real.log (Real.log (1 / ε))) ^ 3 / Δ ∧
        IsBlockEncoding (lcuBlockEncoding H V_A (compactBump Δ) T k)
          (⟨0, pow_pos (by norm_num) k⟩, b₀)
          (filteredOp H A (compactBumpC Δ)) ε := by
  obtain ⟨C₀, hC₀_pos, htail_bd⟩ := exists_tail_integral_compactBump_bound
  set u : ℝ := max (Real.exp 1) (16 * (7 * (Real.log (4 * C₀ + 4) + 1)) + 1)
  have hu_ge_e : Real.exp 1 ≤ u := le_max_left _ _
  have hu_ge1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hu_ge_e
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  set A_fac : ℝ := u ^ 4
  have hA_ge_e4 : Real.exp 4 ≤ A_fac := by
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hu_ge_e 4
  have hA_pos : 0 < A_fac := by positivity
  refine ⟨2 * A_fac, by positivity, fun {H A V_A b₀ Δ ε} hH hAnorm hVA hΔ hε hε_small ↦ ?_⟩
  set L : ℝ := Real.log (1 / ε)
  have hL_ge_e : Real.exp 1 ≤ L := by
    have hinv : Real.exp (Real.exp 1) ≤ 1 / ε := by
      rw [le_div_iff₀ hε]
      have h1 := mul_le_mul_of_nonneg_left hε_small (Real.exp_pos (Real.exp 1)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have := Real.log_le_log (Real.exp_pos _) hinv
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge_e
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 1) hL_ge_e
    rwa [Real.log_exp] at this
  set U : ℝ := A_fac * L * (Real.log L) ^ 3
  set T : ℝ := U / Δ
  have hU_ge_e4 : Real.exp 4 ≤ U := by
    have h1 : A_fac ≤ U := by
      have hL1 : 1 ≤ L := (Real.one_le_exp zero_le_one).trans hL_ge_e
      have hcube : 1 ≤ (Real.log L) ^ 3 := one_le_pow₀ hlogL_ge1
      have hAL : A_fac ≤ A_fac * L := by nlinarith
      simp only [U]
      nlinarith
    exact hA_ge_e4.trans h1
  have hT_pos : 0 < T := div_pos (lt_of_lt_of_le (Real.exp_pos 4) hU_ge_e4) hΔ
  have h2T : 2 * T ≤ (2 * A_fac) * L * (Real.log L) ^ 3 / Δ := by
    simp only [T, U]; ring_nf; exact le_refl _
  have hlogA_nn : 0 ≤ Real.log A_fac :=
    Real.log_nonneg ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)).trans hA_ge_e4)
  have hlogU_le : Real.log U ≤ (Real.log A_fac + 4) * Real.log L := by
    have hU_eq : Real.log U = Real.log A_fac + Real.log L + 3 * Real.log (Real.log L) := by
      simp only [U]
      rw [Real.log_mul (mul_pos hA_pos hL_pos).ne' (pow_pos (by linarith) 3).ne',
        Real.log_mul hA_pos.ne' hL_pos.ne', Real.log_pow (Real.log L) 3]
      push_cast; ring
    have hloglog : Real.log (Real.log L) ≤ Real.log L := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log L)]
    nlinarith
  have hA_div_sq : 7 * (Real.log (4 * C₀ + 4) + 1) ≤ A_fac / (Real.log A_fac + 4) ^ 2 := by
    have hlogA_le : Real.log A_fac + 4 ≤ 4 * u := by
      simp only [A_fac, Real.log_pow]
      have hlu := Real.log_le_sub_one_of_pos hu_pos
      push_cast
      linarith
    have hsq_le : (Real.log A_fac + 4) ^ 2 ≤ 16 * u ^ 2 := by nlinarith
    have hdiv_ge : u ^ 2 / 16 ≤ A_fac / (Real.log A_fac + 4) ^ 2 := by
      have h1 : A_fac / (16 * u ^ 2) ≤ A_fac / (Real.log A_fac + 4) ^ 2 :=
        div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq_le
      have h2 : A_fac / (16 * u ^ 2) = u ^ 2 / 16 := by
        simp only [A_fac]
        field_simp [hu_pos.ne']
      linarith
    have hu_lb : 16 * (7 * (Real.log (4 * C₀ + 4) + 1)) ≤ u :=
      le_trans (by linarith) (le_max_right _ _)
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    linarith
  -- Tail integral bound ≤ ε / 4:
  have htail : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t in {t : ℝ | T < |t|}, compactBump Δ t ≤ ε / 4 := by
    have hT_ge : Real.exp 4 / Δ ≤ T := div_le_div_of_nonneg_right hU_ge_e4 hΔ.le
    have htb := htail_bd hΔ hT_ge
    have hΔT : Δ * T = U := mul_div_cancel₀ U hΔ.ne'
    rw [hΔT] at htb
    have hexp_arg : L + Real.log (4 * C₀ + 4) ≤ (1 / 7) * U / (Real.log U) ^ 2 := by
      have hlogU_pos : 0 < Real.log U := by
        have := Real.log_le_log (Real.exp_pos 4) hU_ge_e4
        rw [Real.log_exp] at this; linarith
      have hsq : (Real.log U) ^ 2 ≤ ((Real.log A_fac + 4) * Real.log L) ^ 2 := by nlinarith
      have hlb : (1 / 7) * U / ((Real.log A_fac + 4) * Real.log L) ^ 2 ≤
          (1 / 7) * U / (Real.log U) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hlogU_pos 2) hsq
      refine le_trans ?_ hlb
      have heq : (1 / 7) * U / ((Real.log A_fac + 4) * Real.log L) ^ 2 =
          (A_fac / (Real.log A_fac + 4) ^ 2) * (L * Real.log L / 7) := by
        simp only [U]
        have hne1 : Real.log A_fac + 4 ≠ 0 := by linarith
        have hne2 : Real.log L ≠ 0 := by linarith
        field_simp [hne1, hne2]
      rw [heq]
      have h1 : (Real.log (4 * C₀ + 4) + 1) * (L * Real.log L) ≤
          (A_fac / (Real.log A_fac + 4) ^ 2) * (L * Real.log L / 7) := by
        have := mul_le_mul_of_nonneg_right hA_div_sq (by positivity : 0 ≤ L * Real.log L / 7)
        linarith
      have hL1 : 1 ≤ L * Real.log L := by
        have hL_ge1 : 1 ≤ L := (Real.one_le_exp zero_le_one).trans hL_ge_e
        nlinarith
      have hlogC_nn : 0 ≤ Real.log (4 * C₀ + 4) := Real.log_nonneg (by linarith)
      nlinarith
    have hexp_le : Real.exp (-(1 / 7) * U / (Real.log U) ^ 2) ≤ ε / (4 * C₀ + 4) := by
      have hneg : -(1 / 7) * U / (Real.log U) ^ 2 ≤ -(L + Real.log (4 * C₀ + 4)) := by
        have hrew : -(1 / 7) * U / (Real.log U) ^ 2 = -(1 / 7 * U / (Real.log U) ^ 2) := by ring
        linarith
      have h1 := Real.exp_le_exp.mpr hneg
      have h2 : Real.exp (-(L + Real.log (4 * C₀ + 4))) = ε / (4 * C₀ + 4) := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
          show Real.exp L = 1 / ε from Real.exp_log (div_pos zero_lt_one hε),
          Real.exp_log (by linarith : 0 < 4 * C₀ + 4)]
        field_simp [hε.ne']
      linarith
    have hpi_inv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three])
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in {t : ℝ | T < |t|}, compactBump Δ t
        ≤ 1 * (C₀ * Real.exp (-(1 / 7) * U / (Real.log U) ^ 2)) :=
          mul_le_mul hpi_inv_le1 htb
            (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
              fun t _ ↦ compactBump_nonneg hΔ t) zero_le_one
      _ ≤ C₀ * (ε / (4 * C₀ + 4)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp_le hC₀_pos.le
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
          nlinarith
  -- Choose `k` large enough that Riemann sum errors are `≤ ε / 4`.
  set M₀ : ℝ := (2 / 3) * Real.sqrt (2 * Real.pi) * Δ
  set M₁ : ℝ := (2 / 3) * Real.sqrt (2 * Real.pi) * Δ ^ 2
  set M_op : ℝ := ‖A * H - H * A‖ * M₀ + M₁
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hM₁_nn : 0 ≤ M₁ := by positivity
  set targetN : ℝ := 8 * T ^ 2 * (M_op + M₁) / ε + 1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, targetN ≤ (2 ^ k : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt targetN
    refine ⟨n, le_trans hn.le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hriem_small : (2 * T ^ 2 / (2 ^ k : ℝ)) * (M_op + M₁) ≤ ε / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2k_pos]
    have h1 : 8 * T ^ 2 * (M_op + M₁) / ε ≤ (2 ^ k : ℝ) := by simp only [targetN] at hk; linarith
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  have hpi_inv_le1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three])
  have hZ_err : |1 - riemannSumWeight (compactBump Δ) T k| ≤ ε / 2 := by
    have hsc := scalar_riemann_sum_error_le (continuous_compactBump Δ) hT_pos.le
      (compactBump_lipschitz hΔ) k
    have htrunc_eq : 1 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in -T..T, compactBump Δ t =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in {t : ℝ | T < |t|}, compactBump Δ t := by
      have hfull := integral_compactBump hΔ
      have hint := integrable_compactBump hΔ
      have hadd := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hint
      have hae : {t : ℝ | T < |t|} =ᵐ[volume] (Set.Ioc (-T) T)ᶜ := by
        have hdiff : ({t : ℝ | T < |t|} : Set ℝ) ⊆ (Set.Ioc (-T) T)ᶜ := by
          intro t ht
          simp only [Set.mem_ofPred_eq] at ht
          simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le]
          rcases lt_or_ge t 0 with hneg | hpos
          · left; rw [abs_of_neg hneg] at ht; linarith
          · right; rw [abs_of_nonneg hpos] at ht; linarith
        have hcompl_sub : (Set.Ioc (-T) T)ᶜ \ {t : ℝ | T < |t|} ⊆ {-T} := by
          intro t ht
          simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le,
            Set.mem_ofPred_eq, not_lt] at ht
          have habs : -T ≤ t ∧ t ≤ T := abs_le.mp ht.2
          rcases ht.1 with h1 | h2
          · exact Set.mem_singleton_iff.mpr (le_antisymm h1 habs.1)
          · linarith
        refine (MeasureTheory.ae_eq_set).mpr ⟨?_, ?_⟩
        · simp [Set.sdiff_eq_empty.mpr hdiff]
        · exact measure_mono_null hcompl_sub (measure_singleton _)
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← hfull, ← mul_sub,
        (eq_sub_of_add_eq' hadd).symm, MeasureTheory.setIntegral_congr_set hae.symm]
    have hsplit : 1 - riemannSumWeight (compactBump Δ) T k =
        (1 - (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in -T..T, compactBump Δ t) -
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ((∑ j : Fin (2 ^ k), compactBump Δ (timeGrid T k j) * timeGridStep T k) -
              ∫ t in -T..T, compactBump Δ t) := by
      unfold riemannSumWeight; ring
    rw [hsplit, htrunc_eq]
    have htail_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in {t : ℝ | T < |t|}, compactBump Δ t :=
      mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
          fun t _ ↦ compactBump_nonneg hΔ t)
    calc
      |(Real.sqrt (2 * Real.pi))⁻¹ * (∫ t in {t : ℝ | T < |t|}, compactBump Δ t) -
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ((∑ j : Fin (2 ^ k), compactBump Δ (timeGrid T k j) * timeGridStep T k) -
              ∫ t in -T..T, compactBump Δ t)|
        ≤ |(Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in {t : ℝ | T < |t|}, compactBump Δ t| +
            |(Real.sqrt (2 * Real.pi))⁻¹ *
              ((∑ j : Fin (2 ^ k), compactBump Δ (timeGrid T k j) * timeGridStep T k) -
                ∫ t in -T..T, compactBump Δ t)| := abs_sub _ _
      _ ≤ ε / 4 + 1 * ((2 * T ^ 2 / (2 ^ k : ℝ)) * M₁) := by
          rw [abs_of_nonneg htail_nn, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          exact add_le_add htail (mul_le_mul hpi_inv_le1 hsc (abs_nonneg _) zero_le_one)
      _ ≤ ε / 4 + ε / 4 := by
          have : (2 * T ^ 2 / (2 ^ k : ℝ)) * M₁ ≤ (2 * T ^ 2 / (2 ^ k : ℝ)) * (M_op + M₁) :=
            mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ M_op by positivity]) (by positivity)
          linarith
      _ = ε / 2 := by ring
  have hε_lt1 : ε < 1 := by
    have h1 : Real.exp (-Real.exp 1) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith [Real.exp_pos 1])
    rw [Real.exp_zero] at h1
    linarith
  have hZ_pos : 0 < riemannSumWeight (compactBump Δ) T k := by
    have := (abs_le.mp hZ_err).2
    linarith
  have hop_err : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (compactBump Δ) T k -
      filteredOp H A (compactBumpC Δ)‖ ≤ ε / 2 := by
    set trunc := truncatedFilteredOp H A (compactBumpC Δ) T
    have hsplit : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (compactBump Δ) T k -
        filteredOp H A (compactBumpC Δ) =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (compactBump Δ) T k - trunc) -
          (filteredOp H A (compactBumpC Δ) - trunc) := by abel
    rw [hsplit]
    have h1 : ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (compactBump Δ) T k -
        trunc‖ ≤ ε / 4 := by
      have htrunc_def : trunc = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
          ∫ t in -T..T, (compactBump Δ t : ℂ) • heisenbergEvol H A t := by
        rw [show trunc = truncatedFilteredOp H A (compactBumpC Δ) T from rfl,
          truncatedFilteredOp_eq_integral]
        congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ by rw [compactBumpC_apply]
      rw [htrunc_def, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hre := riemann_sum_error_le hH hAnorm (continuous_compactBump Δ) hM₀_nn hM₁_nn
        hT_pos.le (abs_compactBump_le hΔ) (compactBump_lipschitz hΔ) k
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ *
            ‖riemannSumOp H A (compactBump Δ) T k -
              ∫ t in -T..T, (compactBump Δ t : ℂ) • heisenbergEvol H A t‖
          ≤ 1 * ((2 * T ^ 2 / (2 ^ k : ℝ)) * M_op) :=
            mul_le_mul hpi_inv_le1 hre (norm_nonneg _) zero_le_one
        _ ≤ ε / 4 := by
            have : (2 * T ^ 2 / (2 ^ k : ℝ)) * M_op ≤
                (2 * T ^ 2 / (2 ^ k : ℝ)) * (M_op + M₁) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            linarith
    have h2 : ‖filteredOp H A (compactBumpC Δ) - trunc‖ ≤ ε / 4 := by
      have htr := l2_opNorm_filteredOp_sub_truncated_le hH A (integrable_compactBumpC hΔ) hT_pos.le
      have hnorm_eq : ∫ t in {t : ℝ | T < |t|}, ‖compactBumpC Δ t‖ =
          ∫ t in {t : ℝ | T < |t|}, compactBump Δ t := by
        refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
          fun t _ ↦ ?_
        rw [compactBumpC_apply, Complex.norm_real,
          Real.norm_of_nonneg (compactBump_nonneg hΔ t)]
      rw [hnorm_eq] at htr
      calc
        ‖filteredOp H A (compactBumpC Δ) - trunc‖
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (∫ t in {t : ℝ | T < |t|}, compactBump Δ t) * ‖A‖ := htr
        _ ≤ (ε / 4) * 1 := mul_le_mul htail hAnorm (norm_nonneg _) (by positivity)
        _ = ε / 4 := mul_one _
    calc
      ‖(((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (compactBump Δ) T k - trunc) -
          (filteredOp H A (compactBumpC Δ) - trunc)‖
        ≤ ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • riemannSumOp H A (compactBump Δ) T k - trunc‖ +
            ‖filteredOp H A (compactBumpC Δ) - trunc‖ := norm_sub_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
      _ = ε / 2 := by ring
  refine ⟨T, k, hT_pos, h2T,
    lcuBlockEncoding_mem_unitaryGroup hH hVA.unitary (compactBump_nonneg hΔ) hT_pos.le hZ_pos,
    ?_⟩
  have happrox := lcuBlockEncoding_approx_filteredOp hH hAnorm hVA (compactBump_nonneg hΔ)
    hT_pos.le hZ_pos
  have hfc : (fun t ↦ (compactBump Δ t : ℂ)) = compactBumpC Δ :=
    funext fun t ↦ (compactBumpC_apply Δ t).symm
  rw [hfc] at happrox
  linarith

end ImplementFilteredOp

end Papers.arxiv_2512_10247
