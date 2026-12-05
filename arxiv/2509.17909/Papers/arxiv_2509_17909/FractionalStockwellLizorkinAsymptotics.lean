module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalStockwellAsymptotics

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lizorkin-Space Abelian Asymptotics (Theorem 3.1) and Taylor Remainder Infrastructure

This module proves Theorem 3.1 of Snježana Maksimović, *Asymptotic results
for the distributional fractional Stockwell and fractional wavelet transforms*
(`arXiv:2509.17909v1`) directly on the Lizorkin distribution space
`TemperedDistribution.LizorkinDistribution ℝ ℂ` (`𝓢₀'(ℝ)`) under standard Lean axioms, together
with reusable Taylor-remainder, moment-power, and Potter-bound infrastructure:

1. **Taylor remainders, moment multiplication, and Potter bounds**: `expTrunc`, `remFun`,
   `linRemFun`, `mulPowSchwartz`, `mulEvenPowSchwartz`, `potter_inv_bound_atZero`,
   `chirpCLM_dilateCLM_inv_sq`, `dilateLizorkinCLM`, and Lizorkin homogeneity
   `apply_dilateCLM_of_hasLizorkinQuasiasymptoticAtZero`.
2. **Lizorkin Stockwell test functions and abstract Abelian kernel convergence**:
   `stockwellTestLizorkin` and `abelian_lizorkin_kernel_family` over open domains `D ⊆ ySpace`.
3. **Lizorkin Theorem 3.1**:
   `frst_dilateSq_lizorkin_abelian_atZero_of_sin_ne_zero`,
   `frst_dilateSq_lizorkin_abelian_atZero`, `frst_dilateSq_lizorkin_abelian_atZero_pi_div_two`,
   and `frst_dilateSq_lizorkin_abelian_atZero_eq_stockwellDist`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 3.2 (Theorem 3.1 `\label{teab1}`, lines 240–272).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Taylor remainders, moment multiplication, and Potter bounds -/

/-- Taylor remainder `exp z - ∑_{k < N} z^k / k!` of the complex exponential. -/
def expTrunc (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (Nat.factorial k : ℂ)

theorem expTrunc_def (N : ℕ) (z : ℂ) : expTrunc N z =
    Complex.exp z - ∑ k ∈ Finset.range N, z ^ k / (Nat.factorial k : ℂ) := by rfl

@[simp]
theorem expTrunc_zero (z : ℂ) : expTrunc 0 z = Complex.exp z := by simp [expTrunc]

@[simp]
theorem expTrunc_zero_arg (N : ℕ) : expTrunc (N + 1) 0 = 0 := by
  simp [expTrunc, Finset.sum_range_succ']

/-- Derivative of `t ↦ expTrunc (N + 1) (h t)` along a differentiable complex curve `h`. -/
theorem hasDerivAt_expTrunc_comp (N : ℕ) {h : ℝ → ℂ} {h' : ℂ} {s : ℝ}
    (hh : HasDerivAt h h' s) :
    HasDerivAt (fun t : ℝ ↦ expTrunc (N + 1) (h t)) (h' * expTrunc N (h s)) s := by
  induction N with
  | zero =>
    rw [show (fun t : ℝ ↦ expTrunc 1 (h t)) = fun t : ℝ ↦ Complex.exp (h t) - 1 by
      ext t; simp [expTrunc]]
    refine (hh.cexp.sub (hasDerivAt_const s (1 : ℂ))).congr_deriv ?_
    rw [sub_zero, expTrunc_zero]; ring
  | succ N ih =>
    rw [show (fun t : ℝ ↦ expTrunc (N + 2) (h t)) = fun t : ℝ ↦ expTrunc (N + 1) (h t) -
        (h t) ^ (N + 1) / (Nat.factorial (N + 1) : ℂ) by
      ext t; simp only [expTrunc, Finset.sum_range_succ]; ring]
    have hpow : HasDerivAt (fun t : ℝ ↦ (h t) ^ (N + 1) / (Nat.factorial (N + 1) : ℂ))
        (h' * ((h s) ^ N / (Nat.factorial N : ℂ))) s := by
      refine ((hh.pow (N + 1)).div_const (Nat.factorial (N + 1) : ℂ)).congr_deriv ?_
      rw [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hn : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      simp only [Nat.add_sub_cancel]; field_simp [hn]
    refine (ih.sub hpow).congr_deriv ?_; simp only [expTrunc, Finset.sum_range_succ]; ring

/-- Uniform remainder bound `‖expTrunc N (i u)‖ ≤ |u|^N` for real `u`. -/
theorem norm_expTrunc_I_mul_le : ∀ (N : ℕ) (u : ℝ),
    ‖expTrunc N (Complex.I * (u : ℂ))‖ ≤ |u| ^ N := by
  intro N; induction N with
  | zero => intro u; rw [expTrunc_zero, Complex.norm_exp_I_mul_ofReal, pow_zero]
  | succ N ih =>
    intro u; let g : ℝ → ℂ := fun s ↦ expTrunc (N + 1) (Complex.I * (u : ℂ) * (s : ℂ))
    have hh (s : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.I * (u : ℂ) * (t : ℂ))
        (Complex.I * (u : ℂ)) s := by
      simpa using ((hasDerivAt_id (s : ℂ)).comp_ofReal).const_mul (Complex.I * (u : ℂ))
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ g s‖ ≤ |u| ^ (N + 1) := fun s hs ↦ by
      rw [← norm_deriv_eq_norm_fderiv, (hasDerivAt_expTrunc_comp N (hh s)).deriv, norm_mul,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (u : ℂ) * (s : ℂ) = Complex.I * ((u * s : ℝ) : ℂ) by push_cast; ring]
      have hus : |u * s| ≤ |u| := by
        rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_of_le_one_right (abs_nonneg u) hs.2
      calc |u| * ‖expTrunc N (Complex.I * ((u * s : ℝ) : ℂ))‖
          ≤ |u| * |u| ^ N := mul_le_mul_of_nonneg_left
              ((ih (u * s)).trans (pow_le_pow_left₀ (abs_nonneg _) hus N)) (abs_nonneg u)
        _ = |u| ^ (N + 1) := by rw [pow_succ']
    simpa [g, Real.norm_eq_abs] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun s _ ↦ (hasDerivAt_expTrunc_comp N (hh s)).differentiableAt) hbd
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

/-- Quadratic chirp Taylor remainder `remFun M a t = expTrunc M (i a t² / 2)`. -/
def remFun (M : ℕ) (a t : ℝ) : ℂ := expTrunc M (Complex.I * (a : ℂ) * (t : ℂ) ^ 2 / 2)

theorem remFun_def (M : ℕ) (a t : ℝ) :
    remFun M a t = expTrunc M (Complex.I * (a : ℂ) * (t : ℂ) ^ 2 / 2) := by rfl

/-- Expansion of `remFun M a t` as `chirpFun a t` minus its degree-`< M` Taylor polynomial. -/
theorem remFun_eq_chirpFun_sub (M : ℕ) (a t : ℝ) :
    remFun M a t = chirpFun a t -
      ∑ k ∈ Finset.range M,
        ((Complex.I * (a : ℂ) / 2) ^ k / (Nat.factorial k : ℂ)) * (t : ℂ) ^ (2 * k) := by
  simp only [remFun, expTrunc, chirpFun_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.I * (a : ℂ) * (t : ℂ) ^ 2 / 2 =
      (Complex.I * (a : ℂ) / 2) * (t : ℂ) ^ 2 by ring, mul_pow, ← pow_mul, div_mul_eq_mul_div]

/-- `remFun M a` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_remFun (M : ℕ) (a : ℝ) : (remFun M a).HasTemperateGrowth := by
  rw [funext (remFun_eq_chirpFun_sub M a)]
  exact (hasTemperateGrowth_chirpFun a).sub (.sum fun k _ ↦
    (Function.HasTemperateGrowth.const _).mul
      ((Complex.ofRealCLM.hasTemperateGrowth).pow (2 * k)))

private lemma deriv_remFun_succ (M : ℕ) (a : ℝ) :
    deriv (remFun (M + 1) a) = fun s : ℝ ↦ (Complex.I * (a : ℂ) * (s : ℂ)) * remFun M a s := by
  ext s
  have hr : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
    simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
  have hh : HasDerivAt (fun r : ℝ ↦ Complex.I * (a : ℂ) * (r : ℂ) ^ 2 / 2)
      (Complex.I * (a : ℂ) * (s : ℂ)) s :=
    (((hr.pow 2).const_mul (Complex.I * (a : ℂ))).div_const (2 : ℂ)).congr_deriv (by simp; ring)
  exact (hasDerivAt_expTrunc_comp M hh).deriv

private lemma linear_term_iteratedDeriv_bound (a t : ℝ) (i : ℕ) :
    ‖iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t‖ ≤
      (if i ≤ 1 then |a| * (1 + |t|) else 0) := by
  have hr (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := by
    simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
  rcases i with _ | _ | k
  · simp only [Nat.zero_le, ↓reduceIte, iteratedDeriv_zero, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]; gcongr; linarith [abs_nonneg t]
  · simp only [le_refl, ↓reduceIte, iteratedDeriv_succ, iteratedDeriv_zero,
      (hr t |>.const_mul (Complex.I * (a : ℂ))).deriv, mul_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg a) (by linarith [abs_nonneg t])
  · have hd1 : deriv (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) =
        fun _ ↦ Complex.I * (a : ℂ) :=
      funext fun s ↦ (hr s |>.const_mul (Complex.I * (a : ℂ))).deriv.trans (mul_one _)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, iteratedDeriv_succ', iteratedDeriv_succ', hd1]
    simp

/-- Derivative estimate for `remFun M a` when `|a| ≤ 1`. -/
theorem norm_iteratedDeriv_remFun_le :
    ∀ M : ℕ, ∃ B ≥ 0, ∀ n ≤ M, ∀ a : ℝ, |a| ≤ 1 → ∀ t : ℝ,
      ‖iteratedDeriv n (remFun M a) t‖ ≤ B * |a| ^ (M - n) * (1 + |t|) ^ (2 * M) := by
  intro M; induction M with
  | zero =>
    refine ⟨1, zero_le_one, fun n hn a _ t ↦ ?_⟩
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    have hz : Complex.I * (a : ℂ) * (t : ℂ) ^ 2 / 2 =
        Complex.I * ((a * t ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    simp only [Nat.sub_zero, pow_zero, mul_zero, mul_one, iteratedDeriv_zero, remFun,
      expTrunc_zero]
    rw [hz, Complex.norm_exp_I_mul_ofReal]
  | succ M ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    refine ⟨max 1 (2 * ((M : ℝ) + 1) * B), by positivity, fun n hn a ha t ↦ ?_⟩
    rcases n with _ | k
    · simp only [Nat.sub_zero, iteratedDeriv_zero, remFun]
      rw [show Complex.I * (a : ℂ) * (t : ℂ) ^ 2 / 2 =
          Complex.I * ((a * t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
      have harg : |a * t ^ 2 / 2| ≤ |a| * (1 + |t|) ^ 2 := by
        rw [abs_div, abs_mul, abs_pow, Nat.abs_ofNat]
        have ht2 : |t| ^ 2 ≤ (1 + |t|) ^ 2 := by gcongr; linarith [abs_nonneg t]
        exact (div_le_self (by positivity) (by norm_num)).trans (by gcongr)
      refine (norm_expTrunc_I_mul_le (M + 1) _).trans
        ((pow_le_pow_left₀ (abs_nonneg _) harg _).trans ?_)
      rw [mul_pow, ← pow_mul]
      exact (le_mul_of_one_le_left (by positivity) (le_max_left _ _)).trans_eq (by ring)
    · have hkM : k ≤ M := Nat.succ_le_succ_iff.mp hn
      rw [iteratedDeriv_succ', deriv_remFun_succ]
      have hf1 : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) :=
        contDiff_const.mul Complex.ofRealCLM.contDiff
      have hf2 : ContDiff ℝ ∞ (remFun M a) := (hasTemperateGrowth_remFun M a).1
      change ‖iteratedDeriv k ((fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) * remFun M a) t‖ ≤ _
      rw [iteratedDeriv_mul (hf1.contDiffAt.of_le (by simp)) (hf2.contDiffAt.of_le (by simp))]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) * iteratedDeriv i (fun s : ℝ ↦ Complex.I * (a : ℂ) * (s : ℂ)) t *
            iteratedDeriv (k - i) (remFun M a) t‖ ≤
            if i ≤ 1 then ((M : ℝ) + 1) * B * |a| ^ (M - k) * (1 + |t|) ^ (2 * (M + 1))
            else 0 := fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have h0 := linear_term_iteratedDeriv_bound a t i
        by_cases hi1 : i ≤ 1
        · simp only [hi1, ↓reduceIte] at h0 ⊢
          have hci : (k.choose i : ℝ) ≤ (M : ℝ) + 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl <;>
              [simp; simpa using Nat.cast_le.mpr (Nat.le_succ_of_le hkM)]
          have hri := hB (k - i) (by omega) a ha t
          have ha_pow : |a| * |a| ^ (M - (k - i)) ≤ |a| ^ (M - k) := by
            rw [← pow_succ']; exact pow_le_pow_of_le_one (abs_nonneg a) ha (by omega)
          have ht_pow : (1 + |t|) * (1 + |t|) ^ (2 * M) ≤ (1 + |t|) ^ (2 * (M + 1)) := by
            rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith [abs_nonneg t]) (by omega)
          calc (k.choose i : ℝ) * ‖iteratedDeriv i _ t‖ *
                ‖iteratedDeriv (k - i) (remFun M a) t‖
              ≤ ((M : ℝ) + 1) * B * (|a| * |a| ^ (M - (k - i))) *
                  ((1 + |t|) * (1 + |t|) ^ (2 * M)) :=
                (mul_le_mul (mul_le_mul hci h0 (norm_nonneg _) (by positivity)) hri
                  (norm_nonneg _) (by positivity)).trans_eq (by ring)
            _ ≤ _ := by gcongr
        · simp only [hi1, ↓reduceIte] at h0 ⊢
          rw [le_antisymm h0 (norm_nonneg _), mul_zero, zero_mul]
      refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range 2)
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega)
        (fun _ _ _ ↦ by positivity)).trans ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat,
        Nat.succ_sub_succ]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; gcongr; exact le_max_right _ _

private lemma seminorm_smulLeftCLM_le_of_deriv_bound {F : ℝ → ℂ}
    (hF : F.HasTemperateGrowth) {d k n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ n, ∀ u : ℝ, ‖iteratedDeriv j F u‖ ≤ B * (1 + |u|) ^ d) (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ F φ) ≤
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (2 ^ (k + d) : ℝ)) * B *
        ((Finset.Iic (k + d, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
  let Sφ : ℝ := (Finset.Iic (k + d, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ
  have hSφ : 0 ≤ Sφ := apply_nonneg _ _
  refine SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity) fun u ↦ ?_
  have hfun : (SchwartzMap.smulLeftCLM ℂ F φ : ℝ → ℂ) = F * (φ : ℝ → ℂ) := by
    ext s; simp [SchwartzMap.smulLeftCLM_apply_apply hF]
  rw [hfun, iteratedDeriv_mul (hF.1.contDiffAt.of_le (by simp)) (φ.smooth n).contDiffAt]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hrem_bd := hderiv j hjn u
  have hφ_bd : (1 + |u|) ^ (k + d) * ‖iteratedDeriv (n - j) φ u‖ ≤ (2 ^ (k + d) : ℝ) * Sφ := by
    have h0 := φ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + d, n))
      (k := k + d) (n := n - j) le_rfl (Nat.sub_le n j) u
    have hsup : ((Finset.Iic (k + d, n)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) φ = Sφ :=
      congrArg (fun S : Seminorm ℂ 𝓢(ℝ, ℂ) ↦ S φ) (Finset.sup_congr rfl fun m _ ↦
        (SchwartzMap.schwartzSeminormFamily_apply ℂ ℝ ℂ m.1 m.2).symm)
    simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Sφ, hsup] using h0
  have huk : |u| ^ k ≤ (1 + |u|) ^ k := pow_le_pow_left₀ (abs_nonneg u) (by linarith) k
  calc |u| ^ k * ((n.choose j : ℝ) * ‖iteratedDeriv j F u‖ * ‖iteratedDeriv (n - j) φ u‖)
      ≤ (1 + |u|) ^ k *
          ((n.choose j : ℝ) * (B * (1 + |u|) ^ d) * ‖iteratedDeriv (n - j) φ u‖) := by gcongr
    _ = (n.choose j : ℝ) * B * ((1 + |u|) ^ (k + d) * ‖iteratedDeriv (n - j) φ u‖) := by
        rw [pow_add]; ring
    _ ≤ (n.choose j : ℝ) * (2 ^ (k + d) : ℝ) * B * Sφ :=
        (mul_le_mul_of_nonneg_left hφ_bd (by positivity)).trans_eq (by ring)

private lemma seminorm_dilateCLM_inv_le (k n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (R : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k n (dilateCLM ε⁻¹ (inv_ne_zero hε.ne') R) ≤
      SchwartzMap.seminorm ℂ k n R * ε⁻¹ ^ n := by
  refine SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity) fun t ↦ ?_
  have hdc := congrFun (iteratedDeriv_comp_const_smul (n := n) (R.smooth n) ε⁻¹) t
  have hfun : (⇑(dilateCLM ε⁻¹ (inv_ne_zero hε.ne') R) : ℝ → ℂ) =
      fun s : ℝ ↦ (R : ℝ → ℂ) (ε⁻¹ * s) := by ext s; simp [dilateCLM_apply, dilateFun_apply]
  rw [hfun, hdc, norm_smul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
  have htk : |t| ^ k ≤ |ε⁻¹ * t| ^ k := by
    rw [show |t| = ε * |ε⁻¹ * t| by
      rw [abs_mul, abs_inv, abs_of_pos hε, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul], mul_pow]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) k) (pow_le_one₀ hε.le hε1)
  calc |t| ^ k * (ε⁻¹ ^ n * ‖iteratedDeriv n R (ε⁻¹ * t)‖)
      ≤ (|ε⁻¹ * t| ^ k * ‖iteratedDeriv n R (ε⁻¹ * t)‖) * ε⁻¹ ^ n :=
        (mul_le_mul_of_nonneg_right htk (by positivity)).trans_eq (by ring)
    _ ≤ SchwartzMap.seminorm ℂ k n R * ε⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (by simpa using R.le_seminorm' ℂ k n (ε⁻¹ * t)) (by positivity)

/-- Uniform-in-`φ` Schwartz seminorm bound for `dilateCLM ε⁻¹ _ (smulLeftCLM ℂ (remFun M a) φ)`
when `|a| ≤ 1` and `0 < ε ≤ 1`. -/
theorem seminorm_dilateCLM_inv_smul_remFun_le (M k n : ℕ) (hn : n ≤ M) :
    ∃ C ≥ 0, ∀ (φ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ {a : ℝ}, |a| ≤ 1 →
      SchwartzMap.seminorm ℂ k n
        (dilateCLM ε⁻¹ (inv_ne_zero hε.ne') (SchwartzMap.smulLeftCLM ℂ (remFun M a) φ)) ≤
        C * ((Finset.Iic (k + 2 * M, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) *
          |a| ^ (M - n) * ε⁻¹ ^ n := by
  obtain ⟨B, hB0, hB⟩ := norm_iteratedDeriv_remFun_le M
  let C₀ : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (2 ^ (k + 2 * M) : ℝ)
  refine ⟨C₀ * B, by positivity, fun φ {ε} hε hε1 {a} ha ↦ ?_⟩
  have hsmul := seminorm_smulLeftCLM_le_of_deriv_bound (hasTemperateGrowth_remFun M a)
    (d := 2 * M) (k := k) (n := n) (B := B * |a| ^ (M - n)) (by positivity) (fun j hj u ↦
      (hB j (hj.trans hn) a ha u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) ha (by omega)) hB0)
        (by positivity))) φ
  exact (seminorm_dilateCLM_inv_le k n hε hε1 _).trans
    ((mul_le_mul_of_nonneg_right hsmul (by positivity)).trans_eq (by ring))

/-- Linear-phase Taylor remainder `linRemFun M b t = expTrunc M (i b t)`. -/
def linRemFun (M : ℕ) (b t : ℝ) : ℂ := expTrunc M (Complex.I * (b : ℂ) * (t : ℂ))

theorem linRemFun_def (M : ℕ) (b t : ℝ) :
    linRemFun M b t = expTrunc M (Complex.I * (b : ℂ) * (t : ℂ)) := by rfl

/-- Expansion of `linRemFun M b t` as `modulateFun b (fun _ ↦ 1) t` minus its degree-`< M`
Taylor polynomial. -/
theorem linRemFun_eq_modulateFun_sub (M : ℕ) (b t : ℝ) :
    linRemFun M b t = modulateFun b (fun _ ↦ 1) t -
      ∑ l ∈ Finset.range M,
        ((Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ)) * (t : ℂ) ^ l := by
  simp only [linRemFun, expTrunc, modulateFun_apply, mul_one]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [mul_pow, div_mul_eq_mul_div]

/-- `linRemFun M b` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_linRemFun (M : ℕ) (b : ℝ) : (linRemFun M b).HasTemperateGrowth := by
  rw [show linRemFun M b = fun t : ℝ ↦ Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) -
      ∑ l ∈ Finset.range M,
        ((Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ)) * (t : ℂ) ^ l from
    funext fun t ↦ by simpa [modulateFun_apply] using linRemFun_eq_modulateFun_sub M b t]
  exact (hasTemperateGrowth_modulate b).sub (.sum fun l _ ↦
    (Function.HasTemperateGrowth.const _).mul ((Complex.ofRealCLM.hasTemperateGrowth).pow l))

/-- Derivative recurrence `deriv (linRemFun (M + 1) b) = fun s ↦ (i b) * linRemFun M b s`. -/
theorem deriv_linRemFun_succ (M : ℕ) (b : ℝ) :
    deriv (linRemFun (M + 1) b) = fun s : ℝ ↦ (Complex.I * (b : ℂ)) * linRemFun M b s := by
  ext s
  have hh : HasDerivAt (fun r : ℝ ↦ Complex.I * (b : ℂ) * (r : ℂ)) (Complex.I * (b : ℂ)) s := by
    simpa using ((hasDerivAt_id (s : ℂ)).comp_ofReal).const_mul (Complex.I * (b : ℂ))
  exact (hasDerivAt_expTrunc_comp M hh).deriv

/-- Exact `n`-th derivative formula for `linRemFun M b` when `n ≤ M`. -/
theorem iteratedDeriv_linRemFun :
    ∀ {n M : ℕ}, n ≤ M → ∀ (b t : ℝ),
      iteratedDeriv n (linRemFun M b) t = (Complex.I * (b : ℂ)) ^ n * linRemFun (M - n) b t := by
  intro n; induction n with
  | zero => intro M _ b t; simp
  | succ n ih =>
    intro M hn b t; obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [iteratedDeriv_succ', deriv_linRemFun_succ]
    change iteratedDeriv n ((Complex.I * (b : ℂ)) • linRemFun M' b) t = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul, ih (Nat.succ_le_succ_iff.mp hn) b t,
      Nat.succ_sub_succ, pow_succ']; ring

/-- Unconditional derivative bound for `linRemFun M b` (no `|b| ≤ 1` bound required). -/
theorem norm_iteratedDeriv_linRemFun_le (M : ℕ) (b : ℝ) {n : ℕ} (hn : n ≤ M) (t : ℝ) :
    ‖iteratedDeriv n (linRemFun M b) t‖ ≤ |b| ^ M * (1 + |t|) ^ M := by
  rw [iteratedDeriv_linRemFun hn b t, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hrem : ‖linRemFun (M - n) b t‖ ≤ |b * t| ^ (M - n) := by
    simpa [linRemFun, show Complex.I * (b : ℂ) * (t : ℂ) = Complex.I * ((b * t : ℝ) : ℂ) by
      push_cast; ring] using norm_expTrunc_I_mul_le (M - n) (b * t)
  have ht : |t| ^ (M - n) ≤ (1 + |t|) ^ M :=
    (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.sub_le M n))
  calc |b| ^ n * ‖linRemFun (M - n) b t‖ ≤ |b| ^ n * |b * t| ^ (M - n) := by gcongr
    _ = (|b| ^ n * |b| ^ (M - n)) * |t| ^ (M - n) := by rw [abs_mul, mul_pow]; ring
    _ = |b| ^ M * |t| ^ (M - n) := by rw [← pow_add, Nat.add_sub_of_le hn]
    _ ≤ |b| ^ M * (1 + |t|) ^ M := by gcongr

/-- Uniform-in-`φ` and unconditional-in-`b` Schwartz seminorm bound for
`dilateCLM ε⁻¹ _ (smulLeftCLM ℂ (linRemFun M b) φ)` when `0 < ε ≤ 1`. -/
theorem seminorm_dilateCLM_inv_smul_linRemFun_le (M k n : ℕ) (hn : n ≤ M) :
    ∃ C ≥ 0, ∀ (φ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ b : ℝ,
      SchwartzMap.seminorm ℂ k n
        (dilateCLM ε⁻¹ (inv_ne_zero hε.ne') (SchwartzMap.smulLeftCLM ℂ (linRemFun M b) φ)) ≤
        C * ((Finset.Iic (k + M, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) *
          |b| ^ M * ε⁻¹ ^ n := by
  let C : ℝ := ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (2 ^ (k + M) : ℝ)
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ by positivity, fun φ {ε} hε hε1 b ↦ ?_⟩
  have hsmul := seminorm_smulLeftCLM_le_of_deriv_bound (hasTemperateGrowth_linRemFun M b)
    (d := M) (k := k) (n := n) (B := |b| ^ M) (by positivity)
    (fun j hj u ↦ norm_iteratedDeriv_linRemFun_le M b (hj.trans hn) u) φ
  exact (seminorm_dilateCLM_inv_le k n hε hε1 _).trans
    ((mul_le_mul_of_nonneg_right hsmul (by positivity)).trans_eq (by ring))

/-- Polynomial moment multiplication `φ ↦ (t ↦ t^k * φ t)` on `𝓢(ℝ, ℂ)`. -/
def mulPowSchwartz (k : ℕ) (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ) ^ k) φ

theorem mulPowSchwartz_def (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    mulPowSchwartz k φ = SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ) ^ k) φ := by rfl

@[simp]
theorem mulPowSchwartz_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    mulPowSchwartz k φ x = (x : ℂ) ^ k * φ x := by
  have htg : Function.HasTemperateGrowth (fun t : ℝ ↦ (t : ℂ) ^ k) :=
    (Complex.ofRealCLM.hasTemperateGrowth).pow k
  rw [mulPowSchwartz_def, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

/-- Multiplication by `t^k` preserves `SchwartzMap.lizorkinSubmodule ℝ` for every `k : ℕ`. -/
theorem mulPowSchwartz_mem_lizorkinSubmodule (k : ℕ) {φ : 𝓢(ℝ, ℂ)}
    (hφ : φ ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    mulPowSchwartz k φ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [SchwartzMap.mem_lizorkinSubmodule_iff] at hφ ⊢; intro n v
  let w : Fin (n + k) → ℝ := Fin.append v (fun _ : Fin k ↦ (1 : ℝ))
  have hprod (x : ℝ) : (∏ i : Fin n, (⟪x, v i⟫ : ℂ)) * mulPowSchwartz k φ x =
      (∏ j : Fin (n + k), (⟪x, w j⟫ : ℂ)) * φ x := by
    rw [mulPowSchwartz_apply, Fin.prod_univ_add]
    have hones : (∏ _i : Fin k, (⟪x, (1 : ℝ)⟫ : ℂ)) = (x : ℂ) ^ k := by simp [RCLike.inner_apply]
    simp only [w, Fin.append_left, Fin.append_right, hones]; ring
  simp_rw [hprod]; exact hφ (n + k) w

/-- Even-power moment multiplication `φ ↦ (t ↦ t^{2k} * φ t)` on `𝓢(ℝ, ℂ)`. -/
def mulEvenPowSchwartz (k : ℕ) (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := mulPowSchwartz (2 * k) φ

theorem mulEvenPowSchwartz_def (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    mulEvenPowSchwartz k φ = mulPowSchwartz (2 * k) φ := by rfl

@[simp]
theorem mulEvenPowSchwartz_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    mulEvenPowSchwartz k φ x = (x : ℂ) ^ (2 * k) * φ x := by
  rw [mulEvenPowSchwartz_def, mulPowSchwartz_apply]

/-- Multiplication by `t^{2k}` preserves `SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem mulEvenPowSchwartz_mem_lizorkinSubmodule (k : ℕ) {φ : 𝓢(ℝ, ℂ)}
    (hφ : φ ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    mulEvenPowSchwartz k φ ∈ SchwartzMap.lizorkinSubmodule ℝ :=
  mulPowSchwartz_mem_lizorkinSubmodule (2 * k) hφ

/-- Finite Schwartz seminorm bound for `mulPowSchwartz k`. -/
theorem seminorm_mulPowSchwartz_le (k a b : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ φ : 𝓢(ℝ, ℂ),
      SchwartzMap.seminorm ℂ a b (mulPowSchwartz k φ) ≤
        C * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ) ^ k)
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := (schwartzSeminormFamily ℂ ℝ ℂ (a, b)).comp L.toLinearMap
  obtain ⟨I, C, _, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q
    (((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (a, b)).comp L.continuous)
  refine ⟨I, (C : ℝ), C.2, fun φ ↦ ?_⟩
  simpa only [q, L, mulPowSchwartz_def, Seminorm.comp_apply, ContinuousLinearMap.coe_coe,
    smul_apply, NNReal.smul_def, smul_eq_mul, SchwartzMap.schwartzSeminormFamily_apply] using
    Seminorm.le_def.mp hC φ

private lemma eval_sum_smul (s : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∑ k ∈ s, c k • f k) x = ∑ k ∈ s, c k * f k x := by
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert, smul_eq_mul]

/-- Taylor decomposition of `chirpCLM a φ` up to order `M` with quadratic remainder
`remFun M a`. -/
theorem chirpCLM_eq_sum_add_rem (M : ℕ) (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    chirpCLM a φ =
      (∑ k ∈ Finset.range M,
        ((Complex.I * (a : ℂ) / 2) ^ k / (Nat.factorial k : ℂ)) • mulEvenPowSchwartz k φ) +
      SchwartzMap.smulLeftCLM ℂ (remFun M a) φ := by
  ext t
  rw [chirpCLM_apply, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_remFun M a), smul_eq_mul,
    remFun_eq_chirpFun_sub M a t, eval_sum_smul]
  simp_rw [mulEvenPowSchwartz_apply, ← mul_assoc]; rw [← Finset.sum_mul]; ring

/-- Taylor decomposition of `modulateCLM b φ` up to order `M` with linear remainder
`linRemFun M b`. -/
theorem modulateCLM_eq_sum_add_rem (M : ℕ) (b : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    modulateCLM b φ =
      (∑ l ∈ Finset.range M,
        ((Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ)) • mulPowSchwartz l φ) +
      SchwartzMap.smulLeftCLM ℂ (linRemFun M b) φ := by
  ext t
  rw [modulateCLM_apply, modulateFun_apply, add_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_linRemFun M b), smul_eq_mul,
    linRemFun_eq_modulateFun_sub M b t, modulateFun_apply, mul_one, eval_sum_smul]
  simp_rw [mulPowSchwartz_apply, ← mul_assoc]; rw [← Finset.sum_mul]; ring

/-- Potter inverse bound near `0⁺` for a measurable slowly varying function at the origin. -/
theorem potter_inv_bound_atZero {L : ℝ → ℝ} (hL_sv : Asymptotics.IsSlowlyVaryingAtZero L)
    (hL_meas : Measurable L) :
    ∃ ε_L > 0, ∃ C_L ≥ 0, ∀ ε ∈ Ioo (0 : ℝ) ε_L, 0 < L ε ∧ (L ε)⁻¹ ≤ C_L * ε⁻¹ := by
  have hL_inv := Asymptotics.isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp hL_sv
  obtain ⟨T, hT_pos, hT_pos_fn, hT_potter⟩ :=
    hL_inv.exists_potter_bound (hL_meas.comp measurable_inv) one_lt_two zero_lt_one
  have hLT_pos : 0 < L T⁻¹ := hT_pos_fn T le_rfl
  refine ⟨T⁻¹, inv_pos.mpr hT_pos, 2 / (T * L T⁻¹), by positivity, fun ε hε ↦ ?_⟩
  have hx : T ≤ ε⁻¹ := (le_inv_comm₀ hT_pos hε.1).mpr hε.2.le
  refine ⟨by simpa [inv_inv] using hT_pos_fn ε⁻¹ hx, ?_⟩
  have hpot := hT_potter ε⁻¹ hx T le_rfl; rw [inv_inv] at hpot
  have hratio_le1 : T / ε⁻¹ ≤ 1 := by
    rw [div_inv_eq_mul]; exact (mul_le_mul_of_nonneg_left hε.2.le hT_pos.le).trans_eq
      (mul_inv_cancel₀ hT_pos.ne')
  rw [Asymptotics.max_rpow_eq_of_le_one (div_pos hT_pos (inv_pos.mpr hε.1)) hratio_le1
    zero_lt_one, Real.rpow_neg_one, inv_div] at hpot
  calc (L ε)⁻¹ = (L T⁻¹)⁻¹ * (L T⁻¹ / L ε) := by
        rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hLT_pos.ne', one_mul]
    _ ≤ (2 / (T * L T⁻¹)) * ε⁻¹ :=
        (mul_le_mul_of_nonneg_left hpot (inv_nonneg.mpr hLT_pos.le)).trans_eq (by ring)

/-- Intertwining of quadratic chirp multiplication with `dilateCLM ε⁻¹`. -/
theorem chirpCLM_dilateCLM_inv_sq (c : ℝ) {ε : ℝ} (hε : ε ≠ 0) (φ : 𝓢(ℝ, ℂ)) :
    chirpCLM c (dilateCLM ε⁻¹ (inv_ne_zero hε) φ) =
      dilateCLM ε⁻¹ (inv_ne_zero hε) (chirpCLM (c * ε ^ 2) φ) := by
  ext t
  simp only [chirpCLM_apply, dilateCLM_apply, dilateFun_apply, chirpFun_apply]
  congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hε]

/-- Continuous linear dilation restricted to `SchwartzMap.lizorkinSubmodule ℝ`. -/
def dilateLizorkinCLM (ε : ℝ) (hε : ε ≠ 0) :
    SchwartzMap.lizorkinSubmodule ℝ →L[ℂ] SchwartzMap.lizorkinSubmodule ℝ :=
  ((dilateCLM ε hε).comp (SchwartzMap.lizorkinSubmodule ℝ).subtypeL).codRestrict
    (SchwartzMap.lizorkinSubmodule ℝ) (fun φ ↦ dilateCLM_mem_lizorkinSubmodule hε φ.2)

theorem dilateLizorkinCLM_def (ε : ℝ) (hε : ε ≠ 0) :
    dilateLizorkinCLM ε hε =
      ((dilateCLM ε hε).comp (SchwartzMap.lizorkinSubmodule ℝ).subtypeL).codRestrict
        (SchwartzMap.lizorkinSubmodule ℝ) (fun φ ↦ dilateCLM_mem_lizorkinSubmodule hε φ.2) := by
  rfl

@[simp]
theorem dilateLizorkinCLM_apply_coe (ε : ℝ) (hε : ε ≠ 0)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    (dilateLizorkinCLM ε hε φ : 𝓢(ℝ, ℂ)) = dilateCLM ε hε (φ : 𝓢(ℝ, ℂ)) := by rfl

/-- **Homogeneity of Lizorkin quasiasymptotic limits**: if `f(ε ·) ~ ε^m L(ε) u` in `𝓢₀'(ℝ)` as
`ε → 0⁺`, then `u (φ(c ·)) = c^{-(m+1)} u φ` for every `c > 0` and `φ ∈ 𝓢₀(ℝ)` (no measurability
hypothesis on `L` is needed). -/
theorem apply_dilateCLM_of_hasLizorkinQuasiasymptoticAtZero
    {f u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero f u 0 m L) {c : ℝ} (hc : 0 < c)
    (φ : SchwartzMap.lizorkinSubmodule ℝ) :
    u (dilateLizorkinCLM c hc.ne' φ) = (((c ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) * u φ := by
  have hshift0 (ψ : 𝓢(ℝ, ℂ)) : SchwartzMap.compSubConstCLM ℂ (0 : ℝ) ψ = ψ := by ext t; simp
  obtain ⟨hL_sv, hlim⟩ := (hasLizorkinQuasiasymptoticAtZero_iff f u 0 m L).mp hf
  have hc_inv_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hmap : Tendsto (fun ε : ℝ ↦ c⁻¹ * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have hcont : Continuous fun ε : ℝ ↦ c⁻¹ * ε := continuous_const.mul continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos hc_inv_pos hε)
  have hfactor : Tendsto (fun ε : ℝ ↦
      (((c ^ (m + 1) : ℝ)⁻¹ * (L (c * (c⁻¹ * ε)) / L (c⁻¹ * ε))⁻¹ : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((c ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ)) := by
    have hr := (tendsto_const_nhds (x := (c ^ (m + 1) : ℝ)⁻¹)).mul
      (((hL_sv.tendsto_div hc).comp hmap).inv₀ one_ne_zero)
    rw [inv_one, mul_one] at hr; exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hdil (s : ℝ) (hs : s ≠ 0) (ψ : SchwartzMap.lizorkinSubmodule ℝ) :
      (⟨SchwartzMap.compSubConstCLM ℂ 0 (dilateCLM s hs (ψ : 𝓢(ℝ, ℂ))),
        compSubConstCLM_mem_lizorkinSubmodule 0 (dilateCLM_mem_lizorkinSubmodule hs ψ.2)⟩ :
          SchwartzMap.lizorkinSubmodule ℝ) = dilateLizorkinCLM s hs ψ := by
    apply Subtype.ext; exact hshift0 _
  have hcongr : Tendsto (fun ε : ℝ ↦
      if hε : ε = 0 then 0
      else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
        f (dilateLizorkinCLM ε⁻¹ (inv_ne_zero hε) (dilateLizorkinCLM c hc.ne' φ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((((c ^ (m + 1) : ℝ)⁻¹ : ℝ) : ℂ) * u φ)) := by
    refine (hfactor.mul ((hlim φ).comp hmap)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hL_sv.eventually_pos,
      hmap.eventually hL_sv.eventually_pos] with ε (hε : 0 < ε) hLε hLδ
    have hδ_pos : 0 < c⁻¹ * ε := mul_pos hc_inv_pos hε
    simp only [Function.comp_apply, hε.ne', hδ_pos.ne', ↓reduceDIte, hdil]
    have htest : dilateLizorkinCLM ε⁻¹ (inv_ne_zero hε.ne') (dilateLizorkinCLM c hc.ne' φ) =
        dilateLizorkinCLM (c⁻¹ * ε)⁻¹ (inv_ne_zero hδ_pos.ne') φ := by
      apply Subtype.ext; ext t
      simp only [dilateLizorkinCLM_apply_coe, dilateCLM_apply, dilateFun_apply]
      congr 1; field_simp [hc.ne', hε.ne']
    rw [htest, ← mul_assoc, ← Complex.ofReal_mul]; congr 2
    rw [show c * (c⁻¹ * ε) = ε by field_simp [hc.ne'], Real.rpow_add hc m 1, Real.rpow_one,
      Real.mul_rpow hc_inv_pos.le hε.le, Real.inv_rpow hc.le, abs_of_pos hδ_pos, abs_of_pos hε]
    rw [inv_mul_eq_div] at hLδ
    field_simp [hc.ne', hε.ne', hLε.ne', hLδ.ne', (Real.rpow_pos_of_pos hε m).ne',
      (Real.rpow_pos_of_pos hc m).ne']
  have hlim' := hlim (dilateLizorkinCLM c hc.ne' φ); simp only [hdil] at hlim'
  exact tendsto_nhds_unique hlim' hcongr

/-! ### 2. `stockwellTestLizorkin` and abstract Lizorkin Abelian kernel convergence -/

/-- Lizorkin Stockwell test function `(x, ξ) ↦ (|ξ| / √(2π)) conj(g(ξ(· - x)))` in
`SchwartzMap.lizorkinSubmodule ℝ` (defined to be `0` at `ξ = 0`). -/
def stockwellTestLizorkin (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ) :
    SchwartzMap.lizorkinSubmodule ℝ :=
  if hξ : ξ = 0 then 0
  else
    ⟨(((|ξ| / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
        SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz (g : 𝓢(ℝ, ℂ))))),
      (SchwartzMap.lizorkinSubmodule ℝ).smul_mem _
        (compSubConstCLM_mem_lizorkinSubmodule x
          (dilateCLM_mem_lizorkinSubmodule hξ (conjSchwartz_mem_lizorkinSubmodule g.2)))⟩

theorem stockwellTestLizorkin_def (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ) :
    stockwellTestLizorkin g x ξ =
      if hξ : ξ = 0 then 0
      else
        ⟨(((|ξ| / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
            SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz (g : 𝓢(ℝ, ℂ))))),
          (SchwartzMap.lizorkinSubmodule ℝ).smul_mem _
            (compSubConstCLM_mem_lizorkinSubmodule x (dilateCLM_mem_lizorkinSubmodule hξ
              (conjSchwartz_mem_lizorkinSubmodule g.2)))⟩ := by rfl

@[simp]
theorem stockwellTestLizorkin_zero_snd (g : SchwartzMap.lizorkinSubmodule ℝ) (x : ℝ) :
    stockwellTestLizorkin g x 0 = 0 := by simp [stockwellTestLizorkin]

/-- Underlying Schwartz equality: `(stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ))` equals the
demodulated Stockwell test function `modulateCLM ξ (stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) x ξ)`. -/
theorem stockwellTestLizorkin_coe_eq (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ) :
    (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)) =
      modulateCLM ξ (stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) x ξ) := by
  ext t; by_cases hξ : ξ = 0
  · subst hξ; simp [stockwellTestSchwartz_apply]
  · simp only [stockwellTestLizorkin, hξ, ↓reduceDIte, smul_apply, smul_eq_mul,
      SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply, conjSchwartz_apply,
      modulateCLM_apply, modulateFun_apply, stockwellTestSchwartz_apply]
    have hexp : Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (ξ : ℂ) * (t : ℂ) +
        -Complex.I * (ξ : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
    rw [show ξ * (t - x) = ξ * t - ξ * x by ring]
    (conv_lhs => rw [← mul_one (star _), ← hexp]); push_cast; ring

/-- Continuity of `(x, ξ) ↦ stockwellTestLizorkin g x ξ` from `ySpace` to
`SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem continuousOn_stockwellTestLizorkin (g : SchwartzMap.lizorkinSubmodule ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stockwellTestLizorkin g p.1 p.2) ySpace := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
  simp_rw [Function.comp_def, stockwellTestLizorkin_coe_eq]
  exact continuous_modulateCLM_prod.comp_continuousOn
    (continuous_snd.continuousOn.prodMk (continuousOn_stockwellTestSchwartz (g : 𝓢(ℝ, ℂ))))

/-- Polynomial `(1 + |x|)^a (1 + |ξ|)^b (1 + |ξ|⁻¹)^d` Schwartz seminorm bound for
`stockwellTestLizorkin g x ξ` on `ySpace`. -/
theorem stockwellTestLizorkin_seminorm_bound (g : SchwartzMap.lizorkinSubmodule ℝ) (k n : ℕ) :
    ∃ (a b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, ξ ≠ 0 →
      SchwartzMap.seminorm ℂ k n (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)) ≤
        C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d := by
  let IJ : Finset (ℕ × ℕ) := Finset.Iic (k, n)
  choose a_m b_m d_m C_m hC_m0 hC_m using fun m : ℕ × ℕ ↦
    stockwellTestSchwartz_seminorm_bound (g : 𝓢(ℝ, ℂ)) m.1 m.2
  let a := IJ.sup a_m; let b := IJ.sup b_m; let d := IJ.sup d_m
  let C_sum : ℝ := ∑ m ∈ IJ, C_m m
  have hC_sum0 : 0 ≤ C_sum := Finset.sum_nonneg fun m _ ↦ hC_m0 m
  refine ⟨a, n + b, d, (2 ^ n : ℝ) * C_sum, by positivity, fun x ξ hξ ↦ ?_⟩
  rw [stockwellTestLizorkin_coe_eq]
  have hsup : IJ.sup (schwartzSeminormFamily ℂ ℝ ℂ) (stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) x ξ) ≤
      C_sum * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    have hCm0 := hC_m0 m
    have hCm_le : C_m m ≤ C_sum := Finset.single_le_sum (fun q _ ↦ hC_m0 q) hm
    have hx_le := pow_le_pow_right₀ (a := 1 + |x|) (by linarith [abs_nonneg x])
      (Finset.le_sup (f := a_m) hm)
    have hb_le := pow_le_pow_right₀ (a := 1 + |ξ|) (by linarith [abs_nonneg ξ])
      (Finset.le_sup (f := b_m) hm)
    have hd_le := pow_le_pow_right₀ (a := 1 + |ξ|⁻¹) (by linarith [inv_nonneg.mpr (abs_nonneg ξ)])
      (Finset.le_sup (f := d_m) hm)
    exact (hC_m m x ξ hξ).trans (by gcongr)
  refine (seminorm_modulateCLM_le k n ξ _).trans
    ((mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq ?_)
  rw [pow_add]; ring

/-- Compatibility of `stockwellTestLizorkin` with any tempered representative `U` of `u`:
`u (stockwellTestLizorkin g x ξ) = stockwellDist (g : 𝓢(ℝ, ℂ)) (distModulate ξ U) x ξ`. -/
theorem stockwellTestLizorkin_tempered_eq {U : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ}
    (hU : TemperedDistribution.toLizorkin U = u)
    (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ) :
    u (stockwellTestLizorkin g x ξ) =
      stockwellDist (g : 𝓢(ℝ, ℂ)) (distModulate ξ U) x ξ := by
  rw [← hU, TemperedDistribution.toLizorkin_apply, stockwellTestLizorkin_coe_eq,
    stockwellDist_def, distModulate_apply]

/-- Dilation equivariance of `stockwellTestLizorkin` for positive `c > 0`:
`stockwellTestLizorkin g x ξ` equals `c • dilateLizorkinCLM c _ (stockwellTestLizorkin g (x*c)
(ξ/c))`. -/
theorem stockwellTestLizorkin_dilate_eq (g : SchwartzMap.lizorkinSubmodule ℝ) (x ξ : ℝ)
    {c : ℝ} (hc : 0 < c) :
    stockwellTestLizorkin g x ξ =
      ((c : ℝ) : ℂ) • dilateLizorkinCLM c hc.ne' (stockwellTestLizorkin g (x * c) (ξ / c)) := by
  apply Subtype.ext; ext t
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hξc : ξ / c ≠ 0 := div_ne_zero hξ hc.ne'
    simp only [stockwellTestLizorkin, hξ, hξc, ↓reduceDIte, SetLike.val_smul,
      dilateLizorkinCLM_apply_coe, smul_apply, smul_eq_mul, dilateCLM_apply, dilateFun_apply,
      SchwartzMap.compSubConstCLM_apply, conjSchwartz_apply]
    have habs : c * |ξ / c| = |ξ| := by rw [abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
    rw [show (ξ / c) * (c * t - x * c) = ξ * (t - x) by field_simp [hc.ne'], ← mul_assoc]
    congr 2; rw [← Complex.ofReal_mul]; congr 1; rw [← habs]; ring

private abbrev YPolyBound (D : Set (ℝ × ℝ))
    (φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ) : Prop :=
  ∀ k n : ℕ, ∃ (a b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, (x, ξ) ∈ D →
    SchwartzMap.seminorm ℂ k n (φ (x, ξ) : 𝓢(ℝ, ℂ)) ≤
      C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d

private lemma one_le_abs_add_abs_inv {ξ : ℝ} (hξ : ξ ≠ 0) : (1 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hmul : 2 * |ξ| ≤ |ξ| ^ 2 + 1 := by linarith [sq_nonneg (|ξ| - 1)]
  rw [← le_div_iff₀ hξ_pos] at hmul
  linarith [hmul.trans_eq (by field_simp [hξ_pos.ne'] : (|ξ| ^ 2 + 1) / |ξ| = |ξ| + |ξ|⁻¹)]

private lemma one_add_abs_le_two_mul_sum {ξ : ℝ} (hξ : ξ ≠ 0) :
    1 + |ξ| ≤ 2 * (|ξ| + |ξ|⁻¹) := by
  have := one_le_abs_add_abs_inv hξ; linarith [abs_nonneg ξ, inv_nonneg.mpr (abs_nonneg ξ)]

private lemma finset_sup_poly_bound_ySpace {D : Set (ℝ × ℝ)} (hD_sub : D ⊆ ySpace)
    {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ} (hφ_bd : YPolyBound D φ)
    (J : Finset (ℕ × ℕ)) :
    ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, (x, ξ) ∈ D →
      (J.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (φ (x, ξ) : 𝓢(ℝ, ℂ)) ≤
        C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
  choose a_m b_m d_m C_m hC_m0 hC_m using fun m : ℕ × ℕ ↦ hφ_bd m.1 m.2
  let r := J.sup a_m; let s := J.sup (fun m ↦ b_m m + d_m m)
  let C : ℝ := ∑ m ∈ J, C_m m * (2 ^ (b_m m + d_m m) : ℝ)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC_m0 m) (by positivity)
  refine ⟨r, s, C, hC0, fun x ξ hmem ↦ ?_⟩
  have hξ : ξ ≠ 0 := (mem_ySpace_iff (x, ξ)).mp (hD_sub hmem)
  have hsum_ge1 := one_le_abs_add_abs_inv hξ; have hxi1 := one_add_abs_le_two_mul_sum hξ
  have hxi2 : 1 + |ξ|⁻¹ ≤ 2 * (|ξ| + |ξ|⁻¹) := by
    linarith [abs_nonneg ξ, inv_nonneg.mpr (abs_nonneg ξ)]
  refine Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  have hCm0 := hC_m0 m
  have hCm_le : C_m m * (2 ^ (b_m m + d_m m) : ℝ) ≤ C :=
    Finset.single_le_sum (f := fun q ↦ C_m q * (2 ^ (b_m q + d_m q) : ℝ))
      (fun q _ ↦ mul_nonneg (hC_m0 q) (by positivity)) hm
  have hx_le := pow_le_pow_right₀ (a := 1 + |x|) (by linarith [abs_nonneg x])
    (Finset.le_sup (f := a_m) hm)
  have hs_pow := pow_le_pow_right₀ (a := |ξ| + |ξ|⁻¹) hsum_ge1
    (Finset.le_sup (f := fun q ↦ b_m q + d_m q) hm)
  refine (hC_m m x ξ hmem).trans ?_
  calc C_m m * (1 + |x|) ^ a_m m * (1 + |ξ|) ^ b_m m * (1 + |ξ|⁻¹) ^ d_m m
      ≤ C_m m * (1 + |x|) ^ r *
          (2 * (|ξ| + |ξ|⁻¹)) ^ b_m m * (2 * (|ξ| + |ξ|⁻¹)) ^ d_m m := by gcongr
    _ = (C_m m * (2 ^ (b_m m + d_m m) : ℝ)) * (1 + |x|) ^ r *
          (|ξ| + |ξ|⁻¹) ^ (b_m m + d_m m) := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    _ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by gcongr

private lemma mulPowSchwartz_poly_bound_ySpace {D : Set (ℝ × ℝ)} (hD_sub : D ⊆ ySpace)
    {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ} (hφ_bd : YPolyBound D φ)
    (q : ℕ) (J : Finset (ℕ × ℕ)) :
    ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, (x, ξ) ∈ D →
      (J.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (mulPowSchwartz q (φ (x, ξ) : 𝓢(ℝ, ℂ))) ≤
        C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
  choose I_m C_m hC_m0 hC_m using fun m : ℕ × ℕ ↦ seminorm_mulPowSchwartz_le q m.1 m.2
  choose r_m s_m D_m hD_m0 hD_m using fun m : ℕ × ℕ ↦
    finset_sup_poly_bound_ySpace hD_sub hφ_bd (I_m m)
  let r := J.sup r_m; let s := J.sup s_m; let C : ℝ := ∑ m ∈ J, C_m m * D_m m
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC_m0 m) (hD_m0 m)
  refine ⟨r, s, C, hC0, fun x ξ hmem ↦ ?_⟩
  have hsum_ge1 := one_le_abs_add_abs_inv ((mem_ySpace_iff (x, ξ)).mp (hD_sub hmem))
  refine Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  have hCm0 := hC_m0 m; have hDm0 := hD_m0 m
  have hCD : C_m m * D_m m ≤ C := Finset.single_le_sum (f := fun p ↦ C_m p * D_m p)
    (fun p _ ↦ mul_nonneg (hC_m0 p) (hD_m0 p)) hm
  have hx_le := pow_le_pow_right₀ (a := 1 + |x|) (by linarith [abs_nonneg x])
    (Finset.le_sup (f := r_m) hm)
  have hs_le := pow_le_pow_right₀ (a := |ξ| + |ξ|⁻¹) hsum_ge1 (Finset.le_sup (f := s_m) hm)
  refine ((hC_m m _).trans (mul_le_mul_of_nonneg_left (hD_m m x ξ hmem) hCm0)).trans ?_
  rw [show C_m m * (D_m m * (1 + |x|) ^ r_m m * (|ξ| + |ξ|⁻¹) ^ s_m m) =
    (C_m m * D_m m) * (1 + |x|) ^ r_m m * (|ξ| + |ξ|⁻¹) ^ s_m m by ring]; gcongr

private lemma chirpCLM_modulateCLM_sub_eq {M : ℕ} (hM : 0 < M) (a b : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    chirpCLM a (modulateCLM b ψ) - ψ =
      (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (if j = 0 ∧ l = 0 then (0 : 𝓢(ℝ, ℂ))
         else (((Complex.I * (a : ℂ) / 2) ^ j / (Nat.factorial j : ℂ)) *
           ((Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ))) •
           mulPowSchwartz (2 * j + l) ψ)) +
      (∑ j ∈ Finset.range M,
        ((Complex.I * (a : ℂ) / 2) ^ j / (Nat.factorial j : ℂ)) •
          SchwartzMap.smulLeftCLM ℂ (linRemFun M b) (mulPowSchwartz (2 * j) ψ)) +
      SchwartzMap.smulLeftCLM ℂ (remFun M a) (modulateCLM b ψ) := by
  let cc : ℕ → ℂ := fun j ↦ (Complex.I * (a : ℂ) / 2) ^ j / (Nat.factorial j : ℂ)
  let cb : ℕ → ℂ := fun l ↦ (Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ)
  have hsplit_j (j : ℕ) : cc j • mulEvenPowSchwartz j (modulateCLM b ψ) =
      (∑ l ∈ Finset.range M, (cc j * cb l) • mulPowSchwartz (2 * j + l) ψ) +
        cc j • SchwartzMap.smulLeftCLM ℂ (linRemFun M b) (mulPowSchwartz (2 * j) ψ) := by
    rw [modulateCLM_eq_sum_add_rem M b ψ, mulEvenPowSchwartz_def, mulPowSchwartz_def,
      map_add, map_sum, smul_add, Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ ?_) ?_
    · rw [map_smul, smul_smul, ← mulPowSchwartz_def]; congr 1
      ext t; simp [mulPowSchwartz_apply, pow_add]; ring
    · rw [← mulPowSchwartz_def]; congr 1; ext t
      simp [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_linRemFun M b),
        mulPowSchwartz_apply]; ring
  have hdouble : ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        (cc j * cb l) • mulPowSchwartz (2 * j + l) ψ =
      (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, if j = 0 ∧ l = 0 then (0 : 𝓢(ℝ, ℂ))
        else (cc j * cb l) • mulPowSchwartz (2 * j + l) ψ) + ψ := by
    let F : ℕ × ℕ → 𝓢(ℝ, ℂ) := fun p ↦ (cc p.1 * cb p.2) • mulPowSchwartz (2 * p.1 + p.2) ψ
    have h00 : (0, 0) ∈ Finset.range M ×ˢ Finset.range M :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hM, Finset.mem_range.mpr hM⟩
    have h00_val : F (0, 0) = ψ := by ext t; simp [F, cc, cb, mulPowSchwartz_apply]
    rw [← Finset.sum_product' _ _ (fun j l ↦ F (j, l)),
      ← Finset.sum_product' _ _ (fun j l ↦ if j = 0 ∧ l = 0 then 0 else F (j, l)),
      ← Finset.add_sum_erase _ _ h00, h00_val, add_comm]
    congr 1; rw [← Finset.add_sum_erase _ _ h00]; simp only [and_self, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun p hp ↦ by
      simp [show ¬ (p.1 = 0 ∧ p.2 = 0) from fun ⟨h1, h2⟩ ↦
        (Finset.mem_erase.mp hp).1 (Prod.ext h1 h2)]
  dsimp only [cc, cb] at hsplit_j hdouble
  rw [chirpCLM_eq_sum_add_rem M a (modulateCLM b ψ)]
  simp_rw [hsplit_j, Finset.sum_add_distrib]; rw [hdouble]; abel

private lemma pow_cancel_add {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {K k n : ℕ}
    (hk : K + 3 + k ≤ n) : ε ^ n * ε⁻¹ ^ k ≤ ε ^ (K + 3) := by
  have h1 : ε ^ n ≤ ε ^ (K + 3 + k) := pow_le_pow_of_le_one hε.le hε1 hk
  calc ε ^ n * ε⁻¹ ^ k
      ≤ ε ^ (K + 3 + k) * ε⁻¹ ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ε ^ (K + 3) * (ε * ε⁻¹) ^ k := by rw [pow_add, mul_pow]; ring
    _ = ε ^ (K + 3) := by rw [mul_inv_cancel₀ hε.ne', one_pow, mul_one]

private lemma poly_weight_mono {C x ξ : ℝ} (hC : 0 ≤ C) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) (hξ : ξ ≠ 0) :
    C * (1 + |x|) ^ r₁ * (|ξ| + |ξ|⁻¹) ^ s₁ ≤ C * (1 + |x|) ^ r₂ * (|ξ| + |ξ|⁻¹) ^ s₂ := by
  have h1 : (1 : ℝ) ≤ 1 + |x| := by linarith [abs_nonneg x]
  have h2 := one_le_abs_add_abs_inv hξ; gcongr

private lemma abelian_lizorkin_poly_bound {D : Set (ℝ × ℝ)} (hD_sub : D ⊆ ySpace)
    (c₁ b₀ : ℝ) (M : ℕ) {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ} (hφ_bd : YPolyBound D φ)
    (T_liz : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ) {ε_liz C_liz : ℝ}
    (hC_liz0 : 0 ≤ C_liz) (I_liz : Finset (ℕ × ℕ))
    (hIC_liz : ∀ ε ∈ Ioo (0 : ℝ) ε_liz, ∀ ψ : SchwartzMap.lizorkinSubmodule ℝ,
      ‖T_liz ε ψ‖ ≤ C_liz * (I_liz.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (ψ : 𝓢(ℝ, ℂ))) :
    ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) ε_liz → ε ≤ 1 →
      ∀ x ξ : ℝ, (x, ξ) ∈ D →
      ‖∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
        if j = 0 ∧ l = 0 then (0 : ℂ)
        else (((Complex.I * ((c₁ * ε ^ 2 : ℝ) : ℂ) / 2) ^ j / (Nat.factorial j : ℂ)) *
            ((Complex.I * ((b₀ * ξ * ε ^ 2 : ℝ) : ℂ)) ^ l / (Nat.factorial l : ℂ))) *
          T_liz ε ⟨mulPowSchwartz (2 * j + l) (φ (x, ξ) : 𝓢(ℝ, ℂ)),
            mulPowSchwartz_mem_lizorkinSubmodule _ (φ (x, ξ)).2⟩‖ ≤
        C * ε * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s := by
  choose r_jl s_jl C_jl hC_jl0 hC_jl using fun p : ℕ × ℕ ↦
    mulPowSchwartz_poly_bound_ySpace hD_sub hφ_bd (2 * p.1 + p.2) I_liz
  let S_jl := (Finset.range M) ×ˢ (Finset.range M)
  let r := S_jl.sup r_jl; let s := M + S_jl.sup s_jl
  let C : ℝ := ∑ p ∈ S_jl,
    (((|c₁| / 2) ^ p.1 / (Nat.factorial p.1 : ℝ)) * (|b₀| ^ p.2 / (Nat.factorial p.2 : ℝ))) *
      (C_liz * C_jl p)
  refine ⟨r, s, C, Finset.sum_nonneg fun p _ ↦ by have := hC_jl0 p; positivity,
    fun {ε} hε hε_le1 x ξ hmem ↦ ?_⟩
  have hε_pos := hε.1; have hξ : ξ ≠ 0 := (mem_ySpace_iff (x, ξ)).mp (hD_sub hmem)
  have hsum_ge1 := one_le_abs_add_abs_inv hξ
  have hxi_le_sum : |ξ| ≤ |ξ| + |ξ|⁻¹ := by linarith [inv_nonneg.mpr (abs_nonneg ξ)]
  rw [← Finset.sum_product' (Finset.range M) (Finset.range M)]; refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun p hp ↦ ?_
  by_cases hp0 : p.1 = 0 ∧ p.2 = 0
  · simp only [hp0, ↓reduceIte, norm_zero, and_self]; have := hC_jl0 p; positivity
  · simp only [hp0, ↓reduceIte]
    have hca : ‖Complex.I * ((c₁ * ε ^ 2 : ℝ) : ℂ) / 2‖ ^ p.1 =
        (|c₁| / 2) ^ p.1 * ε ^ (2 * p.1) := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, abs_mul, abs_pow, abs_of_pos hε_pos, mul_div_right_comm, mul_pow,
        ← pow_mul]
    have hcb : ‖Complex.I * ((b₀ * ξ * ε ^ 2 : ℝ) : ℂ)‖ ^ p.2 =
        |b₀| ^ p.2 * |ξ| ^ p.2 * ε ^ (2 * p.2) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_pow, abs_of_pos hε_pos, mul_pow, mul_pow, ← pow_mul]
    have hCjl0 := hC_jl0 p
    have hT_p := (hIC_liz ε hε ⟨mulPowSchwartz (2 * p.1 + p.2) (φ (x, ξ) : 𝓢(ℝ, ℂ)),
      mulPowSchwartz_mem_lizorkinSubmodule _ (φ (x, ξ)).2⟩).trans
      (mul_le_mul_of_nonneg_left (hC_jl p x ξ hmem) hC_liz0)
    have hε_pow : ε ^ (2 * p.1) * ε ^ (2 * p.2) ≤ ε := by
      have hp_pos : 1 ≤ p.1 + p.2 := by omega
      rw [← pow_add]
      exact (pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega)).trans_eq (pow_one ε)
    have hxi_p2 := pow_le_pow_left₀ (abs_nonneg ξ) hxi_le_sum p.2
    have hr_le := pow_le_pow_right₀ (by linarith [abs_nonneg x] : (1 : ℝ) ≤ 1 + |x|)
      (Finset.le_sup (f := r_jl) hp)
    have hs_le : (|ξ| + |ξ|⁻¹) ^ (p.2 + s_jl p) ≤ (|ξ| + |ξ|⁻¹) ^ s := pow_le_pow_right₀ hsum_ge1
      (by have := (Finset.mem_range.mp (Finset.mem_product.mp hp).2).le
          have := Finset.le_sup (f := s_jl) hp; dsimp [s, S_jl]; omega)
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, hca, hcb]
    calc (((|c₁| / 2) ^ p.1 * ε ^ (2 * p.1)) / (Nat.factorial p.1 : ℝ)) *
          ((|b₀| ^ p.2 * |ξ| ^ p.2 * ε ^ (2 * p.2)) / (Nat.factorial p.2 : ℝ)) * ‖T_liz ε _‖
        ≤ (((|c₁| / 2) ^ p.1 * ε ^ (2 * p.1)) / (Nat.factorial p.1 : ℝ)) *
            ((|b₀| ^ p.2 * (|ξ| + |ξ|⁻¹) ^ p.2 * ε ^ (2 * p.2)) / (Nat.factorial p.2 : ℝ)) *
            (C_liz * (C_jl p * (1 + |x|) ^ r_jl p * (|ξ| + |ξ|⁻¹) ^ s_jl p)) := by gcongr
      _ = (((|c₁| / 2) ^ p.1 / (Nat.factorial p.1 : ℝ)) *
            (|b₀| ^ p.2 / (Nat.factorial p.2 : ℝ))) * (C_liz * C_jl p) *
            (ε ^ (2 * p.1) * ε ^ (2 * p.2)) * (1 + |x|) ^ r_jl p *
            (|ξ| + |ξ|⁻¹) ^ (p.2 + s_jl p) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr

private lemma abelian_lizorkin_linRem_bound {D : Set (ℝ × ℝ)} (hD_sub : D ⊆ ySpace)
    (c₁ b₀ : ℝ) {I_f : Finset (ℕ × ℕ)} {N_max : ℕ}
    (hN_le : ∀ p ∈ I_f, p.1 ≤ N_max ∧ p.2 ≤ N_max) (K M : ℕ)
    (hM : K + 3 + 3 * N_max ≤ 2 * M) {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ}
    (hφ_bd : YPolyBound D φ) :
    ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ x ξ : ℝ, (x, ξ) ∈ D →
      ∑ j ∈ Finset.range M, ((|c₁| / 2) ^ j / (Nat.factorial j : ℝ)) *
          (I_f.sup (schwartzSeminormFamily ℂ ℝ ℂ))
            (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
              (SchwartzMap.smulLeftCLM ℂ (linRemFun M (b₀ * ξ * ε ^ 2))
                (mulPowSchwartz (2 * j) (φ (x, ξ) : 𝓢(ℝ, ℂ))))) ≤
        C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s * ε ^ (K + 3) := by
  have hM_ge : ∀ p ∈ I_f, p.2 ≤ M := fun p hp ↦ by have := (hN_le p hp).2; omega
  choose C_lin hC_lin0 hC_lin using fun p : {x // x ∈ I_f} ↦
    seminorm_dilateCLM_inv_smul_linRemFun_le M p.1.1 p.1.2 (hM_ge p.1 p.2)
  let C_lin_I : ℝ := ∑ p ∈ I_f.attach, C_lin p
  have hC_lin_I0 : 0 ≤ C_lin_I := Finset.sum_nonneg fun p _ ↦ hC_lin0 p
  choose r_lin s_lin D_lin hD_lin0 hD_lin using fun j : ℕ ↦
    mulPowSchwartz_poly_bound_ySpace hD_sub hφ_bd (2 * j) (Finset.Iic (N_max + M, N_max))
  let r := (Finset.range M).sup r_lin; let s := M + (Finset.range M).sup s_lin
  let C_sum : ℝ := ∑ j ∈ Finset.range M, ((|c₁| / 2) ^ j / (Nat.factorial j : ℝ)) * D_lin j
  refine ⟨r, s, C_lin_I * |b₀| ^ M * C_sum,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by have := hD_lin0 j; positivity),
    fun {ε} hε hε_le1 x ξ hmem ↦ ?_⟩
  have hξ : ξ ≠ 0 := (mem_ySpace_iff (x, ξ)).mp (hD_sub hmem)
  have hsum_ge1 := one_le_abs_add_abs_inv hξ
  have hxi_le_sum : |ξ| ≤ |ξ| + |ξ|⁻¹ := by linarith [inv_nonneg.mpr (abs_nonneg ξ)]
  dsimp only [C_sum]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hDj0 := hD_lin0 j
  have hsup_lin : (I_f.sup (schwartzSeminormFamily ℂ ℝ ℂ))
        (dilateCLM ε⁻¹ (inv_ne_zero hε.ne') (SchwartzMap.smulLeftCLM ℂ
          (linRemFun M (b₀ * ξ * ε ^ 2)) (mulPowSchwartz (2 * j) (φ (x, ξ) : 𝓢(ℝ, ℂ))))) ≤
      C_lin_I * |b₀| ^ M * D_lin j * (1 + |x|) ^ r_lin j *
        (|ξ| + |ξ|⁻¹) ^ (M + s_lin j) * ε ^ (K + 3) := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]; have hp_N := hN_le p hp
    have hIic_sub : Finset.Iic (p.1 + M, p.2) ⊆ Finset.Iic (N_max + M, N_max) := fun q hq ↦ by
      rw [Finset.mem_Iic, Prod.mk_le_mk] at hq ⊢; omega
    have hsup_mul := (Seminorm.le_def.mp (Finset.sup_mono hIic_sub)
      (mulPowSchwartz (2 * j) (φ (x, ξ) : 𝓢(ℝ, ℂ)))).trans (hD_lin j x ξ hmem)
    have hCp_le : C_lin ⟨p, hp⟩ ≤ C_lin_I :=
      Finset.single_le_sum (f := C_lin) (fun q _ ↦ hC_lin0 q) (Finset.mem_attach I_f ⟨p, hp⟩)
    have hε_p := pow_cancel_add hε hε_le1 (show K + 3 + p.2 ≤ 2 * M by omega)
    have hxiM := pow_le_pow_left₀ (abs_nonneg ξ) hxi_le_sum M
    have hb_pow : |b₀ * ξ * ε ^ 2| ^ M * ε⁻¹ ^ p.2 ≤
        |b₀| ^ M * (|ξ| + |ξ|⁻¹) ^ M * ε ^ (K + 3) := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos hε, mul_pow, mul_pow, ← pow_mul,
        mul_assoc (|b₀| ^ M * |ξ| ^ M)]; gcongr
    refine (hC_lin ⟨p, hp⟩ _ hε hε_le1 (b₀ * ξ * ε ^ 2)).trans ?_
    rw [mul_assoc (C_lin ⟨p, hp⟩ * _)]
    exact (mul_le_mul (mul_le_mul hCp_le hsup_mul (apply_nonneg _ _) hC_lin_I0) hb_pow
      (by positivity) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hr_le := pow_le_pow_right₀ (by linarith [abs_nonneg x] : (1 : ℝ) ≤ 1 + |x|)
    (Finset.le_sup (f := r_lin) hj)
  have hs_le : (|ξ| + |ξ|⁻¹) ^ (M + s_lin j) ≤ (|ξ| + |ξ|⁻¹) ^ s :=
    pow_le_pow_right₀ hsum_ge1 (by have := Finset.le_sup (f := s_lin) hj; dsimp [s]; omega)
  calc ((|c₁| / 2) ^ j / (Nat.factorial j : ℝ)) * (I_f.sup (schwartzSeminormFamily ℂ ℝ ℂ)) _
      ≤ C_lin_I * |b₀| ^ M * (((|c₁| / 2) ^ j / (Nat.factorial j : ℝ)) * D_lin j) *
          (1 + |x|) ^ r_lin j * (|ξ| + |ξ|⁻¹) ^ (M + s_lin j) * ε ^ (K + 3) :=
        (mul_le_mul_of_nonneg_left hsup_lin (by positivity)).trans_eq (by ring)
    _ ≤ _ := by gcongr

private lemma abelian_lizorkin_rem_bound {D : Set (ℝ × ℝ)} (hD_sub : D ⊆ ySpace)
    (c₁ b₀ : ℝ) {I_f : Finset (ℕ × ℕ)} {N_max : ℕ}
    (hN_le : ∀ p ∈ I_f, p.1 ≤ N_max ∧ p.2 ≤ N_max) (K M : ℕ)
    (hM : K + 3 + 3 * N_max ≤ 2 * M) {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ}
    (hφ_bd : YPolyBound D φ) :
    ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → |c₁ * ε ^ 2| ≤ 1 →
      ∀ x ξ : ℝ, (x, ξ) ∈ D →
      (I_f.sup (schwartzSeminormFamily ℂ ℝ ℂ))
        (dilateCLM ε⁻¹ (inv_ne_zero hε.ne')
          (SchwartzMap.smulLeftCLM ℂ (remFun M (c₁ * ε ^ 2))
            (modulateCLM (b₀ * ξ * ε ^ 2) (φ (x, ξ) : 𝓢(ℝ, ℂ))))) ≤
        C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s * ε ^ (K + 3) := by
  have hM_ge : ∀ p ∈ I_f, p.2 ≤ M := fun p hp ↦ by have := (hN_le p hp).2; omega
  choose C_rem hC_rem0 hC_rem using fun p : {x // x ∈ I_f} ↦
    seminorm_dilateCLM_inv_smul_remFun_le M p.1.1 p.1.2 (hM_ge p.1 p.2)
  let C_rem_I : ℝ := ∑ p ∈ I_f.attach, C_rem p
  have hC_rem_I0 : 0 ≤ C_rem_I := Finset.sum_nonneg fun p _ ↦ hC_rem0 p
  obtain ⟨r_R0, s_R0, C_R0, hC_R00, hC_R0_bd⟩ :=
    finset_sup_poly_bound_ySpace hD_sub hφ_bd (Finset.Iic (N_max + 2 * M, N_max))
  let C : ℝ := C_rem_I * (|c₁| + 1) ^ M * ((2 ^ N_max : ℝ) * (2 * (1 + |b₀|)) ^ N_max * C_R0)
  refine ⟨r_R0, N_max + s_R0, C, by positivity, fun {ε} hε hε_le1 ha_le1 x ξ hmem ↦ ?_⟩
  have hξ : ξ ≠ 0 := (mem_ySpace_iff (x, ξ)).mp (hD_sub hmem)
  have hsum_ge1 := one_le_abs_add_abs_inv hξ; have h1xi_le_sum := one_add_abs_le_two_mul_sum hξ
  let a := c₁ * ε ^ 2; let b := b₀ * ξ * ε ^ 2; let ψ := (φ (x, ξ) : 𝓢(ℝ, ℂ))
  refine Seminorm.finset_sup_apply_le (by positivity) fun p hp ↦ ?_
  rw [SchwartzMap.schwartzSeminormFamily_apply]; have hp_N := hN_le p hp
  have hCp_le : C_rem ⟨p, hp⟩ ≤ C_rem_I :=
    Finset.single_le_sum (f := C_rem) (fun q _ ↦ hC_rem0 q) (Finset.mem_attach I_f ⟨p, hp⟩)
  have hmod_sup : (Finset.Iic (p.1 + 2 * M, p.2)).sup (schwartzSeminormFamily ℂ ℝ ℂ)
        (modulateCLM b ψ) ≤ (2 ^ N_max : ℝ) * (2 * (1 + |b₀|)) ^ N_max * C_R0 *
        (1 + |x|) ^ r_R0 * (|ξ| + |ξ|⁻¹) ^ (N_max + s_R0) := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun m' hm' ↦ ?_
    rw [Finset.mem_Iic, Prod.mk_le_mk] at hm'; rw [SchwartzMap.schwartzSeminormFamily_apply]
    have hm'_Iic : Finset.Iic m' ⊆ Finset.Iic (N_max + 2 * M, N_max) := fun q hq ↦ by
      rw [Finset.mem_Iic, Prod.mk_le_mk] at hq ⊢; omega
    have hsub_R0 := (Seminorm.le_def.mp (Finset.sup_mono hm'_Iic) ψ).trans (hC_R0_bd x ξ hmem)
    have h2n : (2 ^ m'.2 : ℝ) ≤ 2 ^ N_max := pow_le_pow_right₀ (by norm_num) (hm'.2.trans hp_N.2)
    have hb_pow : (1 + |b|) ^ m'.2 ≤ (2 * (1 + |b₀|)) ^ N_max * (|ξ| + |ξ|⁻¹) ^ N_max := by
      have hb_le : |b| ≤ |b₀| * |ξ| := by
        rw [show b = b₀ * ξ * ε ^ 2 from rfl, abs_mul, abs_mul, abs_pow, abs_of_pos hε]
        exact mul_le_of_le_one_right (by positivity) (by nlinarith)
      have hb1 : 1 + |b| ≤ 2 * (1 + |b₀|) * (|ξ| + |ξ|⁻¹) := by
        nlinarith [abs_nonneg b₀, abs_nonneg ξ]
      have hbase : 1 ≤ 2 * (1 + |b₀|) * (|ξ| + |ξ|⁻¹) := by nlinarith [abs_nonneg b₀]
      exact ((pow_le_pow_left₀ (by positivity) hb1 _).trans
        (pow_le_pow_right₀ hbase (hm'.2.trans hp_N.2))).trans_eq (mul_pow _ _ _)
    refine (seminorm_modulateCLM_le m'.1 m'.2 b ψ).trans ?_
    exact (mul_le_mul (mul_le_mul h2n hb_pow (by positivity) (by positivity)) hsub_R0
      (apply_nonneg _ _) (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hε_p := pow_cancel_add hε hε_le1 (show K + 3 + p.2 ≤ 2 * (M - p.2) by omega)
  have hc_pow := (pow_le_pow_left₀ (abs_nonneg c₁) (by linarith : |c₁| ≤ |c₁| + 1) _).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg c₁]) (Nat.sub_le M p.2))
  have ha_pow : |a| ^ (M - p.2) * ε⁻¹ ^ p.2 ≤ (|c₁| + 1) ^ M * ε ^ (K + 3) := by
    rw [show a = c₁ * ε ^ 2 from rfl, abs_mul, abs_pow, abs_of_pos hε, mul_pow, ← pow_mul,
      mul_assoc (|c₁| ^ (M - p.2))]; gcongr
  refine (hC_rem ⟨p, hp⟩ (modulateCLM b ψ) hε hε_le1 ha_le1).trans ?_
  rw [mul_assoc (C_rem ⟨p, hp⟩ * _)]
  exact (mul_le_mul (mul_le_mul hCp_le hmod_sup (apply_nonneg _ _) hC_rem_I0) ha_pow
    (by positivity) (by positivity)).trans_eq (by dsimp [C]; ring)

private lemma abelian_lizorkin_tail_bound {D : Set (ℝ × ℝ)} (hD_sub : D ⊆ ySpace)
    (c₁ b₀ : ℝ) (f : 𝓢'(ℝ, ℂ)) {m : ℝ} {L : ℝ → ℝ}
    (hL_sv : Asymptotics.IsSlowlyVaryingAtZero L) (hL_meas : Measurable L)
    {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ} (hφ_bd : YPolyBound D φ)
    (T_liz : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ) {ε_liz C_liz : ℝ}
    (hε_liz_pos : 0 < ε_liz) (hC_liz0 : 0 ≤ C_liz) (I_liz : Finset (ℕ × ℕ))
    (hIC_liz : ∀ ε ∈ Ioo (0 : ℝ) ε_liz, ∀ ψ : SchwartzMap.lizorkinSubmodule ℝ,
      ‖T_liz ε ψ‖ ≤ C_liz * (I_liz.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (ψ : 𝓢(ℝ, ℂ)))
    (hT_eq : ∀ {ε : ℝ} (hε : ε ≠ 0) (ψ : SchwartzMap.lizorkinSubmodule ℝ),
      T_liz ε ψ = (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
        f (dilateCLM ε⁻¹ (inv_ne_zero hε) (ψ : 𝓢(ℝ, ℂ)))) :
    ∃ ε₁ > 0, ε₁ ≤ ε_liz ∧ ε₁ ≤ 1 ∧ ∃ (r_R s_R : ℕ) (C_R : ℝ), 0 ≤ C_R ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ x ξ : ℝ, (x, ξ) ∈ D →
      ‖(if hε : ε = 0 then 0 else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
          f (dilateCLM ε⁻¹ (inv_ne_zero hε)
            (chirpCLM (c₁ * ε ^ 2) (modulateCLM (b₀ * ξ * ε ^ 2) (φ (x, ξ) : 𝓢(ℝ, ℂ)))))) -
        T_liz ε (φ (x, ξ))‖ ≤ C_R * ε * (1 + |x|) ^ r_R * (|ξ| + |ξ|⁻¹) ^ s_R := by
  obtain ⟨I_f, C_f, hIC_f⟩ := exists_finset_seminorm_bound f
  let N_max := I_f.sup (fun p ↦ max p.1 p.2)
  let K := Nat.ceil |m|; let M := 2 * N_max + K + 4
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hN_le : ∀ p ∈ I_f, p.1 ≤ N_max ∧ p.2 ≤ N_max := fun p hp ↦ by
    have hle : max p.1 p.2 ≤ N_max := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
    exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
  obtain ⟨ε_L, hε_L_pos, C_L, hC_L0, hL_bd⟩ := potter_inv_bound_atZero hL_sv hL_meas
  obtain ⟨r_p, s_p, C_p, hC_p0, hp_bd⟩ :=
    abelian_lizorkin_poly_bound hD_sub c₁ b₀ M hφ_bd T_liz hC_liz0 I_liz hIC_liz
  obtain ⟨r_l, s_l, C_l, hC_l0, hl_bd⟩ :=
    abelian_lizorkin_linRem_bound hD_sub c₁ b₀ hN_le K M (by dsimp [M]; omega) hφ_bd
  obtain ⟨r_r, s_r, C_r, hC_r0, hr_bd⟩ :=
    abelian_lizorkin_rem_bound hD_sub c₁ b₀ hN_le K M (by dsimp [M]; omega) hφ_bd
  let ε₁ : ℝ := min (min ε_liz ε_L) (min 1 ((|c₁| + 1)⁻¹))
  let r_R := max r_p (max r_l r_r); let s_R := max s_p (max s_l s_r)
  refine ⟨ε₁, by positivity, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _), r_R, s_R,
    C_p + C_L * (C_f : ℝ) * C_l + C_L * (C_f : ℝ) * C_r, by positivity, fun ε hε x ξ hmem ↦ ?_⟩
  have hε_pos := hε.1; have hε_ne := hε_pos.ne'
  have hε_liz : ε ∈ Ioo (0 : ℝ) ε_liz :=
    ⟨hε_pos, lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_le1 : ε ≤ 1 := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha_le1 : |c₁ * ε ^ 2| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_of_pos hε_pos]; have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hεc := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc |c₁| * ε ^ 2 ≤ (|c₁| + 1) * ε := by nlinarith [abs_nonneg c₁]
      _ ≤ (|c₁| + 1) * (|c₁| + 1)⁻¹ := mul_le_mul_of_nonneg_left hεc (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨hL_pos, hL_inv⟩ :=
    hL_bd ε ⟨hε_pos, lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hξ : ξ ≠ 0 := (mem_ySpace_iff (x, ξ)).mp (hD_sub hmem)
  have hm_inv : (ε ^ m)⁻¹ ≤ ε⁻¹ ^ K := by
    rw [← Real.inv_rpow hε_pos.le]
    exact (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε_pos).mpr hε_le1)
      ((le_abs_self m).trans (Nat.le_ceil |m|))).trans_eq (Real.rpow_natCast _ _)
  have hscale_bd : ‖(((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ)‖ ≤ C_L * ε⁻¹ ^ (K + 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (mul_pos (mul_pos
        (Real.rpow_pos_of_pos hε_pos m) hL_pos) (abs_pos.mpr hε_ne)),
      abs_of_pos hε_pos, mul_inv_rev, mul_inv_rev]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hL_inv hm_inv (by positivity) (by positivity))
      (by positivity)).trans_eq (by rw [pow_add, pow_two]; ring)
  have hε_cancel : ε⁻¹ ^ (K + 2) * ε ^ (K + 3) = ε := by
    rw [pow_succ ε (K + 2), ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε_ne, one_pow, one_mul]
  let a := c₁ * ε ^ 2; let b := b₀ * ξ * ε ^ 2; let ψ := (φ (x, ξ) : 𝓢(ℝ, ℂ))
  let c_scale : ℂ := (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ)
  let dil := dilateCLM ε⁻¹ (inv_ne_zero hε_ne)
  let cc : ℕ → ℂ := fun j ↦ (Complex.I * (a : ℂ) / 2) ^ j / (Nat.factorial j : ℂ)
  let linj : ℕ → 𝓢(ℝ, ℂ) := fun j ↦
    SchwartzMap.smulLeftCLM ℂ (linRemFun M b) (mulPowSchwartz (2 * j) ψ)
  have hsub : (if hε : ε = 0 then 0 else c_scale * f (dil (chirpCLM a (modulateCLM b ψ)))) -
      T_liz ε (φ (x, ξ)) = c_scale * f (dil (chirpCLM a (modulateCLM b ψ) - ψ)) := by
    simp only [hε_ne, ↓reduceDIte, hT_eq hε_ne, map_sub, mul_sub]; rfl
  rw [hsub, chirpCLM_modulateCLM_sub_eq hM_pos a b ψ, map_add, map_add, map_add, map_add,
    mul_add, mul_add]
  have hpoly_eq : c_scale * f (dil (∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M,
      if j = 0 ∧ l = 0 then (0 : 𝓢(ℝ, ℂ))
      else (cc j * ((Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ))) •
        mulPowSchwartz (2 * j + l) ψ)) =
    ∑ j ∈ Finset.range M, ∑ l ∈ Finset.range M, if j = 0 ∧ l = 0 then (0 : ℂ)
      else (cc j * ((Complex.I * (b : ℂ)) ^ l / (Nat.factorial l : ℂ))) *
        T_liz ε ⟨mulPowSchwartz (2 * j + l) ψ,
          mulPowSchwartz_mem_lizorkinSubmodule _ (φ (x, ξ)).2⟩ := by
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hjl : j = 0 ∧ l = 0
    · simp [hjl]
    · simp only [hjl, ↓reduceIte, map_smul, smul_eq_mul, hT_eq hε_ne]; ring
  have hlin_eq : c_scale * f (dil (∑ j ∈ Finset.range M, cc j • linj j)) =
      ∑ j ∈ Finset.range M, cc j * (c_scale * f (dil (linj j))) := by
    simp only [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, smul_eq_mul]; ring
  have hp := (hp_bd hε_liz hε_le1 x ξ hmem).trans (poly_weight_mono (by positivity)
    (le_max_left r_p (max r_l r_r)) (le_max_left s_p (max s_l s_r)) hξ)
  have hl : ‖∑ j ∈ Finset.range M, cc j * (c_scale * f (dil (linj j)))‖ ≤
      C_L * (C_f : ℝ) * C_l * ε * (1 + |x|) ^ r_R * (|ξ| + |ξ|⁻¹) ^ s_R := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range M, ‖cc j * (c_scale * f (dil (linj j)))‖ ≤
        (C_L * (C_f : ℝ) * ε⁻¹ ^ (K + 2)) * (((|c₁| / 2) ^ j / (Nat.factorial j : ℝ)) *
          (I_f.sup (schwartzSeminormFamily ℂ ℝ ℂ)) (dil (linj j))) := fun j _ ↦ by
      have hca : ‖Complex.I * (a : ℂ) / 2‖ ^ j ≤ (|c₁| / 2) ^ j := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat, show a = c₁ * ε ^ 2 from rfl, abs_mul, abs_pow, abs_of_pos hε_pos]
        gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul]
      refine (mul_le_mul (div_le_div_of_nonneg_right hca (by positivity))
        (mul_le_mul hscale_bd (hIC_f _) (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
    have hcl := mul_le_mul_of_nonneg_left (hl_bd hε_pos hε_le1 x ξ hmem)
      (show 0 ≤ C_L * (C_f : ℝ) * ε⁻¹ ^ (K + 2) by positivity)
    rw [show (C_L * (C_f : ℝ) * ε⁻¹ ^ (K + 2)) *
          (C_l * (1 + |x|) ^ r_l * (|ξ| + |ξ|⁻¹) ^ s_l * ε ^ (K + 3)) =
        (C_L * (C_f : ℝ) * C_l) * (ε⁻¹ ^ (K + 2) * ε ^ (K + 3)) *
          (1 + |x|) ^ r_l * (|ξ| + |ξ|⁻¹) ^ s_l by ring, hε_cancel] at hcl
    exact hcl.trans (poly_weight_mono (by positivity)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) hξ)
  have hr : ‖c_scale * f (dil (SchwartzMap.smulLeftCLM ℂ (remFun M a) (modulateCLM b ψ)))‖ ≤
      C_L * (C_f : ℝ) * C_r * ε * (1 + |x|) ^ r_R * (|ξ| + |ξ|⁻¹) ^ s_R := by
    rw [norm_mul]
    have hcr := mul_le_mul hscale_bd ((hIC_f _).trans (mul_le_mul_of_nonneg_left
      (hr_bd hε_pos hε_le1 ha_le1 x ξ hmem) C_f.coe_nonneg)) (norm_nonneg _) (by positivity)
    rw [show (C_L * ε⁻¹ ^ (K + 2)) * ((C_f : ℝ) *
          (C_r * (1 + |x|) ^ r_r * (|ξ| + |ξ|⁻¹) ^ s_r * ε ^ (K + 3))) =
        (C_L * (C_f : ℝ) * C_r) * (ε⁻¹ ^ (K + 2) * ε ^ (K + 3)) *
          (1 + |x|) ^ r_r * (|ξ| + |ξ|⁻¹) ^ s_r by ring, hε_cancel] at hcr
    exact hcr.trans (poly_weight_mono (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hξ)
  dsimp +zetaDelta only [cc, linj] at hpoly_eq hlin_eq hl
  rw [hpoly_eq, hlin_eq]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))

/-- **Abstract Lizorkin Abelian kernel convergence**: for any open domain `D ⊆ ySpace`, constants
`c₁ b₀ : ℝ`, `f : 𝓢'(ℝ, ℂ)` with `HasLizorkinQuasiasymptoticAtZero (toLizorkin f) u 0 m L`
(`hL_meas : Measurable L`), and continuous `φ : ℝ × ℝ → 𝓢₀(ℝ)` with polynomial seminorm bounds on
`D`, the scaled chirp-and-modulation kernel `G ε (x, ξ)` converges pointwise on `D`, uniformly on
compact subsets of `D`, and admits a uniform polynomial `(1 + |x|)^r (|ξ| + |ξ|⁻¹)^s` bound on
`D` for small `ε > 0`. -/
theorem abelian_lizorkin_kernel_family
    {D : Set (ℝ × ℝ)} (hD_open : IsOpen D) (hD_sub : D ⊆ ySpace)
    (c₁ b₀ : ℝ) {f : 𝓢'(ℝ, ℂ)} {u : TemperedDistribution.LizorkinDistribution ℝ ℂ}
    {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L)
    {φ : ℝ × ℝ → SchwartzMap.lizorkinSubmodule ℝ}
    (hφ_cont : ContinuousOn φ D)
    (hφ_bd : ∀ k n : ℕ, ∃ (a b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, (x, ξ) ∈ D →
      SchwartzMap.seminorm ℂ k n (φ (x, ξ) : 𝓢(ℝ, ℂ)) ≤
        C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d) :
    let G : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
      if hε : ε = 0 then 0
      else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
        f (dilateCLM ε⁻¹ (inv_ne_zero hε)
          (chirpCLM (c₁ * ε ^ 2) (modulateCLM (b₀ * p.2 * ε ^ 2) (φ p : 𝓢(ℝ, ℂ)))))
    (∀ x ξ : ℝ, (x, ξ) ∈ D →
      Tendsto (fun ε ↦ G ε (x, ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (u (φ (x, ξ))))) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ D →
      TendstoUniformlyOn G (fun p ↦ u (φ p)) (𝓝[>] (0 : ℝ)) K) ∧
    (∃ ε₀ > 0, ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x ξ : ℝ, (x, ξ) ∈ D →
        ‖G ε (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s) := by
  intro G
  obtain ⟨hL_sv, hf_lim⟩ := (hasLizorkinQuasiasymptoticAtZero_iff _ _ 0 m L).mp hf
  let T_liz : ℝ → TemperedDistribution.LizorkinDistribution ℝ ℂ := fun ε ↦
    if hε : ε = 0 then 0
    else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) •
      ((TemperedDistribution.toLizorkin f).comp (dilateLizorkinCLM ε⁻¹ (inv_ne_zero hε)))
  have hT_lim : ∀ ψ : SchwartzMap.lizorkinSubmodule ℝ,
      Tendsto (fun ε ↦ T_liz ε ψ) (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := fun ψ ↦
    (hf_lim ψ).congr fun ε ↦ by by_cases hε : ε = 0 <;> simp [T_liz, hε]
  obtain ⟨ε_liz, hε_liz_pos, _, I_liz, C_liz, hIC_liz⟩ :=
    exists_pos_finset_seminorm_bound_of_lizorkin_tendsto_zero fun ψ ↦ ⟨u ψ, hT_lim ψ⟩
  obtain ⟨U, hU⟩ := exists_tempered_extension_of_lizorkin u
  obtain ⟨I_u, C_u, hIC_u⟩ := exists_finset_seminorm_bound U
  let J := I_liz ∪ I_u
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := J.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  have hq_cont : Continuous ⇑q := (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm J
  let B : ℝ := (C_liz : ℝ) + (C_u : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hT_q : ∀ ε ∈ Ioo (0 : ℝ) ε_liz, ∀ ψ : SchwartzMap.lizorkinSubmodule ℝ,
      ‖T_liz ε ψ‖ ≤ B * q (ψ : 𝓢(ℝ, ℂ)) := fun ε hε ψ ↦ (hIC_liz ε hε ψ).trans <|
    mul_le_mul (by dsimp [B]; linarith [C_u.coe_nonneg])
      (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) _)
      (apply_nonneg _ _) (by positivity)
  have hu_q : ∀ ψ : SchwartzMap.lizorkinSubmodule ℝ, ‖u ψ‖ ≤ B * q (ψ : 𝓢(ℝ, ℂ)) := fun ψ ↦ by
    rw [← hU, TemperedDistribution.toLizorkin_apply]
    exact (hIC_u _).trans <| mul_le_mul (by dsimp [B]; linarith [C_liz.coe_nonneg])
      (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) _)
      (apply_nonneg _ _) (by positivity)
  let G₀ : ℝ → ℝ × ℝ → ℂ := fun ε p ↦ T_liz ε (φ p)
  have hG₀_unif : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ D →
      TendstoUniformlyOn G₀ (fun p ↦ u (φ p)) (𝓝[>] (0 : ℝ)) K := fun K hK_cpt hK_sub ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro r hr_pos
    let δ : ℝ := r / (3 * B); have hδ_pos : 0 < δ := by positivity
    have hcov_ex : ∀ p ∈ K, ∃ U_p ∈ 𝓝 p, ∀ y ∈ U_p,
        q ((φ y : 𝓢(ℝ, ℂ)) - (φ p : 𝓢(ℝ, ℂ))) < δ := fun p hp ↦ by
      have hsub : Tendsto (fun y ↦ (φ y : 𝓢(ℝ, ℂ)) - (φ p : 𝓢(ℝ, ℂ))) (𝓝 p) (𝓝 0) := by
        simpa using ((((continuous_subtype_val.comp_continuousOn hφ_cont) p
          (hK_sub hp)).continuousAt (hD_open.mem_nhds (hK_sub hp))).tendsto).sub_const
          (φ p : 𝓢(ℝ, ℂ))
      exact ⟨_, (tendsto_order.mp ((by simpa using hq_cont.tendsto 0 :
        Tendsto ⇑q (𝓝 0) (𝓝 0)).comp hsub)).2 δ hδ_pos, fun _ hy ↦ hy⟩
    choose U_p hU_nhds hU_bd using fun p : K ↦ hcov_ex p.1 p.2
    obtain ⟨t_fin, ht_fin⟩ := hK_cpt.elim_finite_subcover
      (fun p : K ↦ interior (U_p p)) (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hU_nhds ⟨x, hx⟩)⟩
    have hcenters : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ t_fin, ‖T_liz ε (φ p.1) - u (φ p.1)‖ < r / 3 :=
      t_fin.eventually_all.mpr fun p _ ↦ by
        simpa [dist_eq_norm] using Metric.tendsto_nhds.mp (hT_lim (φ p.1)) (r / 3) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hε_liz_pos, hcenters] with ε hε hct y hy
    obtain ⟨p, hp_fin, hp_int⟩ := by simpa only [mem_iUnion, exists_prop] using ht_fin hy
    have hq_cov := hU_bd p y (interior_subset hp_int)
    have hB_eq : B * δ = r / 3 := by dsimp [δ]; field_simp [hB_pos.ne']
    rw [dist_eq_norm, show u (φ y) - G₀ ε y =
        (u (φ y - φ p.1) + (u (φ p.1) - T_liz ε (φ p.1))) + T_liz ε (φ p.1 - φ y) by
      dsimp [G₀]; rw [map_sub, map_sub]; abel]
    have h1 := (hu_q (φ y - φ p.1)).trans_lt
      ((mul_lt_mul_of_pos_left hq_cov hB_pos).trans_eq hB_eq)
    have h2 := (norm_sub_rev (u (φ p.1)) (T_liz ε (φ p.1))).trans_lt (hct p hp_fin)
    have h3 : ‖T_liz ε (φ p.1 - φ y)‖ < r / 3 := (hT_q ε hε _).trans_lt <| by
      rw [Submodule.coe_sub, ← neg_sub (φ y : 𝓢(ℝ, ℂ)), map_neg_eq_map]
      exact (mul_lt_mul_of_pos_left hq_cov hB_pos).trans_eq hB_eq
    exact (norm_add_le _ _).trans_lt
      ((add_le_add (norm_add_le _ _) le_rfl).trans_lt (by linarith))
  obtain ⟨r₀, s₀, C_G₀, hC_G₀0, hG₀_poly⟩ := finset_sup_poly_bound_ySpace hD_sub hφ_bd I_liz
  have hG₀_bd : ∀ ε ∈ Ioo (0 : ℝ) ε_liz, ∀ x ξ : ℝ, (x, ξ) ∈ D →
      ‖G₀ ε (x, ξ)‖ ≤ ((C_liz : ℝ) * C_G₀) * (1 + |x|) ^ r₀ * (|ξ| + |ξ|⁻¹) ^ s₀ :=
    fun ε hε x ξ hmem ↦ (hIC_liz ε hε (φ (x, ξ))).trans
      ((mul_le_mul_of_nonneg_left (hG₀_poly x ξ hmem) C_liz.coe_nonneg).trans_eq (by ring))
  obtain ⟨ε₁, hε₁_pos, hε₁_liz, hε₁_1, r_R, s_R, C_R, hC_R_nonneg, hR_bd⟩ :=
    abelian_lizorkin_tail_bound hD_sub c₁ b₀ f (m := m) hL_sv hL_meas hφ_bd T_liz hε_liz_pos
      C_liz.coe_nonneg I_liz hIC_liz fun {ε} hε ψ ↦ by simp [T_liz, hε]
  refine ⟨?_, ?_, ?_⟩
  · intro x ξ hmem
    have hrem : Tendsto (fun ε ↦ G ε (x, ξ) - G₀ ε (x, ξ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
        simpa using (tendsto_const_nhds (x := C_R * (1 + |x|) ^ r_R * (|ξ| + |ξ|⁻¹) ^ s_R)).mul
          ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds))
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε hε
      exact (hR_bd ε hε x ξ hmem).trans_eq (by ring)
    simpa [G₀] using (hT_lim (φ (x, ξ))).add hrem
  · intro K hK_cpt hK_sub; rw [Metric.tendstoUniformlyOn_iff]; intro r hr_pos
    have hw_y : ContinuousOn (fun p : ℝ × ℝ ↦ (1 + |p.1|) ^ r_R * (|p.2| + |p.2|⁻¹) ^ s_R)
        ySpace :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 + |p.1|) ^ r_R).continuousOn.mul
        ((continuous_snd.abs.continuousOn.add
          (continuousOn_inv₀.comp continuous_snd.abs.continuousOn fun p hp ↦
            abs_ne_zero.mpr ((mem_ySpace_iff p).mp hp))).pow s_R)
    obtain ⟨M_K, hM_K⟩ :=
      (hK_cpt.image_of_continuousOn (hw_y.mono (hK_sub.trans hD_sub))).bddAbove
    let M_K' : ℝ := max M_K 1; have hpos : 0 < C_R * M_K' + 1 := by positivity
    have hε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < r / (2 * (C_R * M_K' + 1)) :=
      (tendsto_order.mp (continuous_id.continuousWithinAt :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).2 _ (div_pos hr_pos (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε₁_pos, Metric.tendstoUniformlyOn_iff.mp
      (hG₀_unif K hK_cpt hK_sub) (r / 2) (half_pos hr_pos), hε_ev] with ε hε hu0 hε_lt p hp
    have hrem_p : ‖G ε p - G₀ ε p‖ < r / 2 := by
      have hp_w := (hM_K (mem_image_of_mem _ hp)).trans (le_max_left M_K 1)
      have h1 := ((hR_bd ε hε p.1 p.2 (hK_sub hp)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hp_w (mul_nonneg hC_R_nonneg hε.1.le))
      exact (h1.trans (by nlinarith [hε.1])).trans_lt
        ((mul_lt_mul_of_pos_left hε_lt hpos).trans_eq (by field_simp [hpos.ne']))
    have h0_p : ‖u (φ p) - G₀ ε p‖ < r / 2 := by simpa [dist_eq_norm] using hu0 p hp
    rw [dist_eq_norm, show u (φ p) - G ε p = (u (φ p) - G₀ ε p) - (G ε p - G₀ ε p) by abel]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add h0_p hrem_p).trans_eq (add_halves r))
  · refine ⟨ε₁, hε₁_pos, max r₀ r_R, max s₀ s_R, (C_liz : ℝ) * C_G₀ + C_R, by positivity,
      fun ε hε x ξ hmem ↦ ?_⟩
    have hξ : ξ ≠ 0 := (mem_ySpace_iff (x, ξ)).mp (hD_sub hmem)
    have h0_le := (hG₀_bd ε ⟨hε.1, lt_of_lt_of_le hε.2 hε₁_liz⟩ x ξ hmem).trans
      (poly_weight_mono (by positivity) (le_max_left r₀ r_R) (le_max_left s₀ s_R) hξ)
    have hR_le := (hR_bd ε hε x ξ hmem).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC_R_nonneg
        (hε.2.le.trans hε₁_1)) (by positivity)) (by positivity)).trans
      (poly_weight_mono hC_R_nonneg (le_max_right r₀ r_R) (le_max_right s₀ s_R) hξ))
    rw [show G ε (x, ξ) = G₀ ε (x, ξ) + (G ε (x, ξ) - G₀ ε (x, ξ)) by ring]
    exact (norm_add_le _ _).trans (by linarith)

/-! ### 3. Lizorkin Theorem 3.1 on `HasYKernelConvergence` -/

private lemma isOpen_ySpace : IsOpen ySpace := by
  rw [show ySpace = {q : ℝ × ℝ | q.2 ≠ 0} from Set.ext mem_ySpace_iff]
  exact isClosed_singleton.isOpen_compl.preimage continuous_snd

private lemma hF_meas_dilateSq_lizorkin {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    (f : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if hε : ε = 0 then (0 : ℂ)
      else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
        frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) g) f
          (ε * p.1) (ε * p.2)) volume := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (aestronglyMeasurable_frstDist_scaled hsin (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ)
    (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε.ne')) g) f ε hε.ne').congr
    (.of_forall fun p ↦ by simp [hε.ne'])

/-- **Lizorkin Theorem 3.1 (`\label{teab1}`, full-range `sin α ≠ 0`)**: for `f : 𝓢'(ℝ, ℂ)` with
`HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L` (`hL_meas :
Measurable L`), `Real.sin α ≠ 0`, and `g : SchwartzMap.lizorkinSubmodule ℝ`, the normalized
dilated-window FRST `(ε^(m+2) L(ε))⁻¹ exp(-i c₁ (ε ξ)² / 2) S_{g_{1/ε²}}^α f(ε x, ε ξ)`
converges to `(1 - i c₁)^{1/2} * u (stockwellTestLizorkin g x ξ)` as `ε → 0⁺` in the four-part
`HasYKernelConvergence` sense (pointwise, compact-uniform, uniform polynomial bound on `ySpace`,
and weakly in `𝓢'(𝕐)`). -/
theorem frst_dilateSq_lizorkin_abelian_atZero_of_sin_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g : SchwartzMap.lizorkinSubmodule ℝ) {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) (g : 𝓢(ℝ, ℂ))) f
            (ε * p.1) (ε * p.2))
      (fun p ↦
        (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) * u (stockwellTestLizorkin g p.1 p.2))
      (𝓝[>] (0 : ℝ)) := by
  let c₀ : ℂ := (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ)
  let F : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if hε : ε = 0 then 0
    else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
      frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) (g : 𝓢(ℝ, ℂ))) f
        (ε * p.1) (ε * p.2)
  let G : ℝ → ℝ × ℝ → ℂ := fun ε p ↦
    if hε : ε = 0 then 0
    else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
      f (dilateCLM ε⁻¹ (inv_ne_zero hε)
        (chirpCLM (frftCot α * ε ^ 2)
          (modulateCLM (-frftCsc α * p.2 * ε ^ 2) (stockwellTestLizorkin g p.1 p.2 : 𝓢(ℝ, ℂ)))))
  obtain ⟨hG_pt, hG_unif, hG_bd⟩ := abelian_lizorkin_kernel_family isOpen_ySpace Subset.rfl
    (frftCot α) (-frftCsc α) hf hL_meas (continuousOn_stockwellTestLizorkin g)
    (fun k n ↦ let ⟨a, b, d, C, hC, hbd⟩ := stockwellTestLizorkin_seminorm_bound g k n
      ⟨a, b, d, C, hC, fun x ξ hmem ↦ hbd x ξ ((mem_ySpace_iff (x, ξ)).mp hmem)⟩)
  have hFG : ∀ ε : ℝ, 0 < ε → ∀ p : ℝ × ℝ, F ε p = c₀ * G ε p := fun ε hε ⟨x, ξ⟩ ↦ by
    have hε_ne := hε.ne'
    have hmod_eq : modulateCLM (ξ * (1 - frftCsc α * ε ^ 2))
          (stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) x ξ) =
        modulateCLM (-frftCsc α * ξ * ε ^ 2) (stockwellTestLizorkin g x ξ : 𝓢(ℝ, ℂ)) := by
      rw [stockwellTestLizorkin_coe_eq]; ext t
      simp only [modulateCLM_apply, modulateFun_apply, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hscale_eq : (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) * ((ε ^ 2 : ℝ) : ℂ) *
          (((|ε| : ℝ)⁻¹ : ℝ) : ℂ) = (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [Real.rpow_add hε m 2, Real.rpow_two]
      by_cases hL : L ε = 0 <;> simp [hL]
      field_simp [pow_ne_zero 2 hε_ne, hL, abs_ne_zero.mpr hε_ne]
    simp only [F, G, hε_ne, ↓reduceDIte]
    rw [mul_assoc, frstDist_dilateSq_eq_stockwellDist_of_sin_ne_zero hsin (g : 𝓢(ℝ, ℂ)) f x ξ hε,
      stockwellDist_def, distModulate_apply, distDilate_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, ← chirpCLM_def,
      chirpCLM_dilateCLM_inv_sq (frftCot α) hε_ne, hmod_eq, ← hscale_eq]; ring
  have h1 : ∀ x ξ : ℝ, ξ ≠ 0 → Tendsto (fun ε ↦ F ε (x, ξ)) (𝓝[>] (0 : ℝ))
      (𝓝 (c₀ * u (stockwellTestLizorkin g x ξ))) := fun x ξ hξ ↦
    (tendsto_const_nhds.mul (hG_pt x ξ ((mem_ySpace_iff (x, ξ)).mpr hξ))).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hFG ε hε (x, ξ)).symm)
  have h2 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ ySpace →
      TendstoUniformlyOn F (fun p ↦ c₀ * u (stockwellTestLizorkin g p.1 p.2))
        (𝓝[>] (0 : ℝ)) K := fun K hK_cpt hK_sub ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro r hr_pos
    have hpos : 0 < ‖c₀‖ + 1 := by positivity
    filter_upwards [self_mem_nhdsWithin, Metric.tendstoUniformlyOn_iff.mp
      (hG_unif K hK_cpt hK_sub) (r / (‖c₀‖ + 1)) (div_pos hr_pos hpos)] with ε hε hu p hp
    have hbd := hu p hp; rw [dist_eq_norm] at hbd ⊢; rw [hFG ε hε p, ← mul_sub, norm_mul]
    exact ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hbd hpos)).trans_eq (by field_simp [hpos.ne'])
  obtain ⟨ε₀, hε₀, r, s, C, hC0, hbd⟩ := hG_bd
  have h3 : ∃ S ∈ 𝓝[>] (0 : ℝ), ∃ (r s : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ ε ∈ S, ∀ x ξ : ℝ, ξ ≠ 0 → ‖F ε (x, ξ)‖ ≤ C * (1 + |x|) ^ r * (|ξ| + |ξ|⁻¹) ^ s :=
    ⟨Ioo 0 ε₀, Ioo_mem_nhdsGT hε₀, r, s, ‖c₀‖ * C, by positivity, fun ε hε x ξ hξ ↦ by
      rw [hFG ε hε.1 (x, ξ), norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbd ε hε x ξ ((mem_ySpace_iff (x, ξ)).mpr hξ))
        (norm_nonneg _)).trans_eq (by ring)⟩
  exact (hasYKernelConvergence_iff _ _ _).mpr ⟨h1, h2, h3, fun Φ ↦
    tendsto_schwartzY_integral_of_abelian
      (hF_meas_dilateSq_lizorkin hsin (g : 𝓢(ℝ, ℂ)) f m L) h1 h3 Φ⟩

/-- **Lizorkin Theorem 3.1 (`\label{teab1}`, `0 < sin α`)**: for `f : 𝓢'(ℝ, ℂ)` with
`HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L` (`hL_meas :
Measurable L`), `0 < Real.sin α`, and `g : SchwartzMap.lizorkinSubmodule ℝ`, the normalized
dilated-window FRST `(ε^(m+2) L(ε))⁻¹ exp(-i c₁ (ε ξ)² / 2) S_{g_{1/ε²}}^α f(ε x, ε ξ)`
converges to `(1 - i c₁)^{1/2} / c₂^m * u (stockwellTestLizorkin g (x c₂) (ξ / c₂))` as
`ε → 0⁺` in `HasYKernelConvergence`. -/
theorem frst_dilateSq_lizorkin_abelian_atZero {α : ℝ} (hsin : 0 < Real.sin α)
    (g : SchwartzMap.lizorkinSubmodule ℝ) {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) (g : 𝓢(ℝ, ℂ))) f
            (ε * p.1) (ε * p.2))
      (fun p ↦
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ)) *
          u (stockwellTestLizorkin g (p.1 * frftCsc α) (p.2 / frftCsc α)))
      (𝓝[>] (0 : ℝ)) := by
  have hc_pos : 0 < frftCsc α := by rw [frftCsc_def]; exact inv_pos.mpr hsin
  have hlim_eq :
      (fun p : ℝ × ℝ ↦
        (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) * u (stockwellTestLizorkin g p.1 p.2)) =
      fun p : ℝ × ℝ ↦
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ)) *
          u (stockwellTestLizorkin g (p.1 * frftCsc α) (p.2 / frftCsc α)) := by
    ext p
    rw [stockwellTestLizorkin_dilate_eq g p.1 p.2 hc_pos, map_smul, smul_eq_mul,
      apply_dilateCLM_of_hasLizorkinQuasiasymptoticAtZero hf hc_pos,
      ← mul_assoc (frftCsc α : ℂ), ← Complex.ofReal_mul, Real.rpow_add hc_pos m 1, Real.rpow_one,
      show (frftCsc α : ℝ) * ((frftCsc α) ^ m * frftCsc α)⁻¹ = ((frftCsc α) ^ m)⁻¹ by
        field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hc_pos m).ne'],
      Complex.ofReal_inv, ← mul_assoc, ← div_eq_mul_inv]
  rw [← hlim_eq]
  exact frst_dilateSq_lizorkin_abelian_atZero_of_sin_ne_zero hsin.ne' g hf hL_meas

/-- Classical Stockwell special case (`α = π / 2`) of Lizorkin Theorem 3.1. -/
theorem frst_dilateSq_lizorkin_abelian_atZero_pi_div_two
    (g : SchwartzMap.lizorkinSubmodule ℝ) {f : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ} {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          stockwellDist (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) (g : 𝓢(ℝ, ℂ))) f
            (ε * p.1) (ε * p.2))
      (fun p ↦ u (stockwellTestLizorkin g p.1 p.2))
      (𝓝[>] (0 : ℝ)) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by
    simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simpa [hcot, frstDist_pi_div_two] using
    frst_dilateSq_lizorkin_abelian_atZero_of_sin_ne_zero
      (by simp : Real.sin (Real.pi / 2) ≠ 0) g hf hL_meas

/-- Tempered-representative equivalence corollary of Lizorkin Theorem 3.1:
for any tempered lift `U : 𝓢'(ℝ, ℂ)` with `TemperedDistribution.toLizorkin U = u` (guaranteed to
exist by `exists_tempered_extension_of_lizorkin`), the `𝓢₀'(ℝ)` limit coincides with
`stockwellDist (g : 𝓢(ℝ, ℂ)) (distModulate (ξ / c₂) U) (x c₂) (ξ / c₂)`. -/
theorem frst_dilateSq_lizorkin_abelian_atZero_eq_stockwellDist {α : ℝ} (hsin : 0 < Real.sin α)
    (g : SchwartzMap.lizorkinSubmodule ℝ) {f U : 𝓢'(ℝ, ℂ)}
    {u : TemperedDistribution.LizorkinDistribution ℝ ℂ}
    (hU : TemperedDistribution.toLizorkin U = u) {m : ℝ} {L : ℝ → ℝ}
    (hf : HasLizorkinQuasiasymptoticAtZero (TemperedDistribution.toLizorkin f) u 0 m L)
    (hL_meas : Measurable L) :
    HasYKernelConvergence
      (fun ε p ↦
        if hε : ε = 0 then 0
        else (((ε ^ (m + 2) * L ε)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((frftCot α * (ε * p.2) ^ 2 / 2 : ℝ) : ℂ)) *
          frstDist α (dilateCLM (ε ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 hε)) (g : 𝓢(ℝ, ℂ))) f
            (ε * p.1) (ε * p.2))
      (fun p ↦
        ((1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) / (((frftCsc α) ^ m : ℝ) : ℂ)) *
          stockwellDist (g : 𝓢(ℝ, ℂ)) (distModulate (p.2 / frftCsc α) U)
            (p.1 * frftCsc α) (p.2 / frftCsc α))
      (𝓝[>] (0 : ℝ)) := by
  simpa [stockwellTestLizorkin_tempered_eq hU] using
    frst_dilateSq_lizorkin_abelian_atZero hsin g hf hL_meas

end Papers.arxiv_2509_17909
