module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.AdaptiveLyapunov

/-!
# Adaptive Global Convergence of NAG-Free

Formalization of the `m_t < m` accelerated regime (`\label{gc:case_2}` in
`appendices/app_global_convergence.tex`), transition bridge, and proof of the main global
convergence theorem in `arXiv:2506.13033v3`, together with iterate norm decay
bounds (`nagFreeAdaptiveX`, `nagFreeAdaptiveY`).

## Main declarations

- `hatDeltaNAGt`, `lyapVNAGt`: time-varying accelerated rate increment
  `\hat{\delta}^{\mathrm{ACC}}_t` and `m_t < m`-regime Lyapunov function `V^{\mathrm{ACC}}_t`.
- `lyapVNAGt_descent`, `lyapVNAGt_ascent`: Lemmas `\label{lem:sm-gc-Lyapacc-descent}` and
  `\label{lem:sm-gc-Lyapacc-ascent}`.
- `lyapVNAGt_sub_minimizer_le_accRate`, `lyapVNAGt_sub_minimizer_le`: repaired Theorem
  `\label{thm:sm-gc-Lyapacc-main}` with the sharp product over `Finset.Icc (T + 1) (t + 1)` and
  denominator `(LSeq (T - 1) / mEst (T - 1)) ^ 2`.
- `lyapVNAGt_le_mul_lyapVGDt`: Lemma `\label{lem:sm-gc-Lyapgd-2-Lyapacc-ascent}`.
- `adaptive_global_convergence`, `nagFreeAdaptive_global_convergence`,
  `nagFreeAdaptive_global_convergence_all`: the main global convergence theorem.
- `norm_nagFreeAdaptiveY_sub_minimizer_sq_le`, `norm_nagFreeAdaptiveX_sub_minimizer_le`,
  `norm_nagFreeAdaptiveX_sub_minimizer_le_all`: iterate-to-minimizer distance decay bounds.

## Formalization notes

- In `appendices/app_global_convergence.tex:2008` (Theorem `\label{thm:sm-gc-Lyapacc-main}`), the
  product is written from `i = N` to `t + 1` with denominator `q_N^2`, whereas the inductive
  transition from `V^{\mathrm{ACC}}_N(s_N)` (which depends on `q_{N-1}`) yields the sharp product
  over `Finset.Icc (N + 1) (t + 1)` and denominator `q_{N-1}^2`; Theorem `\label{thm:gc}`
  (`nagFreeAdaptive_global_convergence`) holds unconditionally as stated.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace BigOperators

/-! ### Time-Varying Accelerated-Regime (`m_t < m`) Lyapunov Definitions -/

section Definitions

/-- Time-indexed accelerated rate increment
`\hat{\delta}^{\mathrm{ACC}}_t = \delta(\sqrt{L_{t-1} / m_{t-1}})` for `t ≥ 1`
(and `\delta(\sqrt{L_0 / m_0})` at `t = 0`), matching `\eqref{def:sm-gc-Lyapacc-deltahat}`. -/
def hatDeltaNAGt (LSeq mEst : ℕ → ℝ) (t : ℕ) : ℝ :=
  rateIncr (Real.sqrt ((if t = 0 then LSeq 0 else LSeq (t - 1)) /
    (if t = 0 then mEst 0 else mEst (t - 1))))

theorem hatDeltaNAGt_def (LSeq mEst : ℕ → ℝ) (t : ℕ) :
    hatDeltaNAGt LSeq mEst t =
      rateIncr (Real.sqrt ((if t = 0 then LSeq 0 else LSeq (t - 1)) /
        (if t = 0 then mEst 0 else mEst (t - 1)))) := by rfl

@[simp]
theorem hatDeltaNAGt_zero (LSeq mEst : ℕ → ℝ) :
    hatDeltaNAGt LSeq mEst 0 = rateIncr (Real.sqrt (LSeq 0 / mEst 0)) := by
  rw [hatDeltaNAGt_def]; simp only [↓reduceIte]

@[simp]
theorem hatDeltaNAGt_succ (LSeq mEst : ℕ → ℝ) (t : ℕ) :
    hatDeltaNAGt LSeq mEst (t + 1) = rateIncr (Real.sqrt (LSeq t / mEst t)) := by
  rw [hatDeltaNAGt_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Time-varying accelerated-regime (`m_t < m`) Lyapunov function `V^{\mathrm{ACC}}_t`
(`\eqref{def:sm-gc-Lyapacc}`): uses `(m_{t-1}, L_{t-1} / m_{t-1})` for `t ≥ 1` and
`(m_0, L_0 / m_0)` at `t = 0`. -/
def lyapVNAGt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LSeq mEst : ℕ → ℝ) (t : ℕ) (s : E × E) : ℝ :=
  let mPrev := if t = 0 then mEst 0 else mEst (t - 1)
  let LPrev := if t = 0 then LSeq 0 else LSeq (t - 1)
  lyapW f mPrev (LPrev / mPrev) s

theorem lyapVNAGt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LSeq mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVNAGt f LSeq mEst t s =
      let mPrev := if t = 0 then mEst 0 else mEst (t - 1)
      let LPrev := if t = 0 then LSeq 0 else LSeq (t - 1)
      lyapW f mPrev (LPrev / mPrev) s := by rfl

@[simp]
theorem lyapVNAGt_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LSeq mEst : ℕ → ℝ) (s : E × E) :
    lyapVNAGt f LSeq mEst 0 s = lyapW f (mEst 0) (LSeq 0 / mEst 0) s := by
  rw [lyapVNAGt_def]; simp only [↓reduceIte]

@[simp]
theorem lyapVNAGt_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LSeq mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVNAGt f LSeq mEst (t + 1) s = lyapW f (mEst t) (LSeq t / mEst t) s := by
  rw [lyapVNAGt_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

end Definitions

/-! ### Accelerated-Regime (`m_t < m`) Lyapunov Descent, Ascent, and Telescoping -/

section Case2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem accRate_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ accRate z := by
  rw [accRate_apply]
  have hsq : 1 ≤ Real.sqrt z := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz
  exact div_nonneg (sub_nonneg.mpr hsq) (zero_lt_one.trans_le hsq).le

private theorem accRate_le_of_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    accRate a ≤ accRate b := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hsq_a : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsq_b : 0 < Real.sqrt b := Real.sqrt_pos.mpr (ha0.trans_le hab)
  rw [accRate_apply, accRate_apply, div_le_div_iff₀ hsq_a hsq_b]
  nlinarith only [Real.sqrt_le_sqrt hab]

private theorem accRate_mul_le_gdRate {γ κ : ℝ} (hγ : 0 < γ) (hκ : 1 ≤ κ) (hγκ : γ ≤ κ) :
    accRate (γ * κ) ≤ 1 - 1 / κ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hsq_pos : 0 < Real.sqrt (γ * κ) := Real.sqrt_pos.mpr (mul_pos hγ hκ_pos)
  have hsq_le : Real.sqrt (γ * κ) ≤ κ := by
    rw [Real.sqrt_le_left hκ_pos.le]
    nlinarith only [hγκ, hκ_pos]
  rw [accRate_apply]
  have h1 : (Real.sqrt (γ * κ) - 1) / Real.sqrt (γ * κ) = 1 - 1 / Real.sqrt (γ * κ) := by
    field_simp [hsq_pos.ne']
  rw [h1]
  have hinv : 1 / κ ≤ 1 / Real.sqrt (γ * κ) := one_div_le_one_div_of_le hsq_pos hsq_le
  linarith only [hinv]

/-- Lemma `\label{lem:sm-gc-Lyapacc-descent}`: one-step accelerated decrease of `lyapVNAGt` under
`satisfiesBacktrackDecrease f (x t) (LSeq t)` when `mEst t ≤ m` and `mEst t < LSeq t`. -/
theorem lyapVNAGt_descent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {t : ℕ}
    (hmt_le : mEst t ≤ m) (hmt_lt : mEst t < LSeq t) :
    (1 + hatDeltaNAGt LSeq mEst (t + 1)) *
        lyapVNAGt f LSeq mEst (t + 1) (x (t + 1), y (t + 1)) -
        lyapVNAGt f LSeq mEst (t + 1) (x t, y t) ≤ 0 := by
  obtain ⟨_, _, _, hdec, hy_step, hx_step, _, hm_pos, _⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  have hW := lyapWt_descent_nag (hf.mono_strong (hm_pos t) hmt_le) LSeq t hmt_lt (x t) (y t)
    (hdec t)
  rw [← hy_step t, ← hx_step t, deltaACCt_succ, lyapWt_succ, lyapWt_succ] at hW
  simpa only [hatDeltaNAGt_succ, lyapVNAGt_succ] using hW

/-- Lemma `\label{lem:sm-gc-Lyapacc-ascent}`: parameter-change ascent bound for `lyapVNAGt` when
both `L_{t-1} ≤ L_t` and `m_t ≤ m_{t-1}` (with `m_t ≤ m`). -/
theorem lyapVNAGt_ascent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq mEst : ℕ → ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hL_prev_pos : 0 < LSeq (t - 1)) (hL_mono : LSeq (t - 1) ≤ LSeq t)
    (hmt_pos : 0 < mEst t) (hm_anti : mEst t ≤ mEst (t - 1)) (hm_le : mEst t ≤ m) (s : E × E) :
    lyapVNAGt f LSeq mEst (t + 1) s ≤
      (LSeq t / mEst t) ^ 2 / (LSeq (t - 1) / mEst (t - 1)) ^ 2 * lyapVNAGt f LSeq mEst t s := by
  have ht_ne : t ≠ 0 := by omega
  have hm_prev_pos : 0 < mEst (t - 1) := hmt_pos.trans_le hm_anti
  have hq_prev_pos : 0 < LSeq (t - 1) / mEst (t - 1) := div_pos hL_prev_pos hm_prev_pos
  have hq_le : LSeq (t - 1) / mEst (t - 1) ≤ LSeq t / mEst t :=
    div_le_div₀ (hL_prev_pos.le.trans hL_mono) hL_mono hmt_pos hm_anti
  rw [lyapVNAGt_succ, lyapVNAGt_def]
  simp only [ht_ne, ↓reduceIte]
  simpa only [div_pow] using lyapW_ascent_of_le hf hmt_pos hm_anti hm_le hq_prev_pos hq_le s

private theorem lyapVNAGt_step_accRate [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {k : ℕ} (hmk_le : mEst k ≤ m) :
    lyapVNAGt f LSeq mEst (k + 1) (x (k + 1), y (k + 1)) ≤
      accRate (LSeq k / mEst k) * lyapVNAGt f LSeq mEst (k + 1) (x k, y k) := by
  obtain ⟨_, _, _, hdec, hy_step, hx_step, _, hm_pos, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  rcases eq_or_lt_of_le (hm_le_L k) with hEq | hlt
  · have hy_min : y (k + 1) = minimizer f := by
      rw [hy_step k, ← hEq]
      exact descent_step_eq_minimizer_of_backtrack (hf.mono_strong (hm_pos k) hmk_le)
        (hEq ▸ hdec k)
    have hx_min : x (k + 1) = minimizer f := by
      rw [hx_step k, ← hEq, nagFreeExtrapStep_apply, nagFreeMomentum_self, zero_smul, add_zero,
        hy_min]
    have hLHS0 : lyapVNAGt f LSeq mEst (k + 1) (x (k + 1), y (k + 1)) = 0 := by
      rw [lyapVNAGt_succ, lyapW_apply, hx_min, hy_min]
      simp only [sub_self, smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
    have hrate0 : accRate (LSeq k / mEst k) = 0 := by
      rw [← hEq, div_self (hm_pos k).ne', accRate_apply, Real.sqrt_one, sub_self, zero_div]
    rw [hLHS0, hrate0, zero_mul]
  · have hdesc := lyapVNAGt_descent hf htraj hmk_le hlt
    have hq_gt : 1 < LSeq k / mEst k := (one_lt_div (hm_pos k)).mpr hlt
    have hsq_gt : 1 < Real.sqrt (LSeq k / mEst k) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hq_gt
    have h1δ_pos : 0 < 1 + hatDeltaNAGt LSeq mEst (k + 1) := by
      rw [hatDeltaNAGt_succ, rateIncr_apply]; linarith only [one_div_pos.mpr (sub_pos.mpr hsq_gt)]
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hdesc] :
        (1 + hatDeltaNAGt LSeq mEst (k + 1)) *
            lyapVNAGt f LSeq mEst (k + 1) (x (k + 1), y (k + 1)) ≤
          lyapVNAGt f LSeq mEst (k + 1) (x k, y k)) (inv_nonneg.mpr h1δ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ h1δ_pos.ne', one_mul, hatDeltaNAGt_succ,
      one_add_rateIncr_sqrt_inv hq_gt] at hmul
    exact hmul

/-- Sharp `accRate` form of Theorem `\label{thm:sm-gc-Lyapacc-main}` for `t ≥ T ≥ 1` with
`mEst T ≤ m`, avoiding totalized `1 / 0` when `mEst k = LSeq k`. -/
theorem lyapVNAGt_sub_minimizer_le_accRate [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {T t : ℕ}
    (hT : 1 ≤ T) (hTm : mEst T ≤ m) (hTt : T ≤ t) :
    f (y (t + 1)) - f (minimizer f) ≤
      (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
        (∏ i ∈ Finset.Icc (T + 1) (t + 1), accRate (LSeq (i - 1) / mEst (i - 1))) *
        lyapVNAGt f LSeq mEst T (x T, y T) := by
  obtain ⟨_, hL_mono, hL_pos, _, _, _, hm_anti, hm_pos, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  have hV_bound : ∀ k : ℕ, T ≤ k →
      lyapVNAGt f LSeq mEst (k + 1) (x (k + 1), y (k + 1)) ≤
        (LSeq k / mEst k) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
          (∏ i ∈ Finset.Icc (T + 1) (k + 1), accRate (LSeq (i - 1) / mEst (i - 1))) *
          lyapVNAGt f LSeq mEst T (x T, y T) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hstep := lyapVNAGt_step_accRate hf htraj hTm
      have hasc := lyapVNAGt_ascent hf hT (hL_pos (T - 1)) (hL_mono (Nat.sub_le T 1))
        (hm_pos T) (hm_anti (Nat.sub_le T 1)) hTm (x T, y T)
      have hr_nn : 0 ≤ accRate (LSeq T / mEst T) :=
        accRate_nonneg ((one_le_div (hm_pos T)).mpr (hm_le_L T))
      rw [Finset.Icc_self (T + 1), Finset.prod_singleton, Nat.add_sub_cancel]
      exact (hstep.trans (mul_le_mul_of_nonneg_left hasc hr_nn)).trans_eq (by ring)
    | succ k hk ih =>
      have hmk1_le : mEst (k + 1) ≤ m := (hm_anti (Nat.le_succ k)).trans ((hm_anti hk).trans hTm)
      have hstep := lyapVNAGt_step_accRate hf htraj hmk1_le
      have hasc := lyapVNAGt_ascent hf (by omega : 1 ≤ k + 1) (hL_pos k)
        (hL_mono (Nat.le_succ k)) (hm_pos (k + 1)) (hm_anti (Nat.le_succ k)) hmk1_le
        (x (k + 1), y (k + 1))
      simp only [Nat.add_sub_cancel] at hasc
      have hr_nn : 0 ≤ accRate (LSeq (k + 1) / mEst (k + 1)) :=
        accRate_nonneg ((one_le_div (hm_pos (k + 1))).mpr (hm_le_L (k + 1)))
      have hIcc : Finset.Icc (T + 1) (k + 2) = insert (k + 2) (Finset.Icc (T + 1) (k + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        show k + 2 - 1 = k + 1 by omega]
      have hcomb : lyapVNAGt f LSeq mEst (k + 2) (x (k + 2), y (k + 2)) ≤
          accRate (LSeq (k + 1) / mEst (k + 1)) *
            ((LSeq (k + 1) / mEst (k + 1)) ^ 2 / (LSeq k / mEst k) ^ 2) *
            lyapVNAGt f LSeq mEst (k + 1) (x (k + 1), y (k + 1)) :=
        (hstep.trans (mul_le_mul_of_nonneg_left hasc hr_nn)).trans_eq (by ring)
      have hcoeff_nn : 0 ≤ accRate (LSeq (k + 1) / mEst (k + 1)) *
          ((LSeq (k + 1) / mEst (k + 1)) ^ 2 / (LSeq k / mEst k) ^ 2) :=
        mul_nonneg hr_nn (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hchain := hcomb.trans (mul_le_mul_of_nonneg_left ih hcoeff_nn)
      have hrat_eq : (LSeq (k + 1) / mEst (k + 1)) ^ 2 / (LSeq k / mEst k) ^ 2 *
          ((LSeq k / mEst k) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2) =
          (LSeq (k + 1) / mEst (k + 1)) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 := by
        field_simp [(hL_pos k).ne', (hL_pos (k + 1)).ne', (hL_pos (T - 1)).ne',
          (hm_pos k).ne', (hm_pos (k + 1)).ne', (hm_pos (T - 1)).ne']
      refine hchain.trans_eq ?_
      linear_combination (accRate (LSeq (k + 1) / mEst (k + 1)) *
        (∏ i ∈ Finset.Icc (T + 1) (k + 1), accRate (LSeq (i - 1) / mEst (i - 1))) *
        lyapVNAGt f LSeq mEst T (x T, y T)) * hrat_eq
  have hf_le : f (y (t + 1)) - f (minimizer f) ≤
      lyapVNAGt f LSeq mEst (t + 1) (x (t + 1), y (t + 1)) := by
    rw [lyapVNAGt_succ, lyapW_apply]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (hm_pos t).le zero_le_two) (sq_nonneg _))
  exact hf_le.trans (hV_bound t hTt)

/-- Repaired Theorem `\label{thm:sm-gc-Lyapacc-main}`: accelerated Lyapunov decay for `t ≥ T ≥ 1`
with `mEst T ≤ m`, using the sharp product over `Finset.Icc (T + 1) (t + 1)` and denominator
`(LSeq (T - 1) / mEst (T - 1)) ^ 2`. -/
theorem lyapVNAGt_sub_minimizer_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {T t : ℕ}
    (hT : 1 ≤ T) (hTm : mEst T ≤ m) (hTt : T ≤ t) :
    f (y (t + 1)) - f (minimizer f) ≤
      (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
        (∏ i ∈ Finset.Icc (T + 1) (t + 1), (1 + hatDeltaNAGt LSeq mEst i)⁻¹) *
        lyapVNAGt f LSeq mEst T (x T, y T) := by
  obtain ⟨_, _, _, _, _, _, _, hm_pos, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  have hbase := lyapVNAGt_sub_minimizer_le_accRate hf htraj hT hTm hTt
  have hprod_le : ∏ i ∈ Finset.Icc (T + 1) (t + 1), accRate (LSeq (i - 1) / mEst (i - 1)) ≤
      ∏ i ∈ Finset.Icc (T + 1) (t + 1), (1 + hatDeltaNAGt LSeq mEst i)⁻¹ := by
    refine Finset.prod_le_prod₀
      (fun i _ ↦ accRate_nonneg ((one_le_div (hm_pos (i - 1))).mpr (hm_le_L (i - 1))))
      (fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    have hi_ne : i ≠ 0 := by omega
    rw [hatDeltaNAGt_def]; simp only [hi_ne, ↓reduceIte]
    rcases eq_or_lt_of_le (hm_le_L (i - 1)) with hEq | hlt
    · rw [← hEq, div_self (hm_pos (i - 1)).ne', accRate_apply, rateIncr_apply, Real.sqrt_one]
      norm_num
    · rw [one_add_rateIncr_sqrt_inv ((one_lt_div (hm_pos (i - 1))).mpr hlt)]
  have hVT_nn : 0 ≤ lyapVNAGt f LSeq mEst T (x T, y T) := by
    have hT_ne : T ≠ 0 := by omega
    rw [lyapVNAGt_def]; simp only [hT_ne, ↓reduceIte, lyapW_def]
    exact add_nonneg (hf.sub_minimizer_nonneg (y T))
      (mul_nonneg (div_nonneg (hm_pos (T - 1)).le zero_le_two) (sq_nonneg _))
  exact hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hprod_le (div_nonneg (sq_nonneg _) (sq_nonneg _))) hVT_nn)

/-! ### Transition Bridge (`lem:sm-gc-Lyapgd-2-Lyapacc-ascent`) -/

private theorem lyapW_le_mul_lyapW_of_ge [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LPrev mPrev : ℝ}
    (hLPrev : 0 < LPrev) (hmt : m ≤ mPrev) (s : E × E) :
    lyapW f mPrev (LPrev / mPrev) s ≤ (mPrev / m) * lyapW f m (LPrev / m) s := by
  have hm_pos : 0 < m := hf.strong_pos
  have hmPrev_pos : 0 < mPrev := hm_pos.trans_le hmt
  set p := LPrev / m
  set q := LPrev / mPrev
  have hp_pos : 0 < p := div_pos hLPrev hm_pos
  have hq_pos : 0 < q := div_pos hLPrev hmPrev_pos
  set u := s.1 - minimizer f
  set d := s.1 - s.2
  set F := f s.2 - f (minimizer f)
  set w := u + Real.sqrt q • d
  set z := u + Real.sqrt p • d
  have hF_nn : 0 ≤ F := hf.sub_minimizer_nonneg s.2
  have hVA_eq : lyapW f mPrev q s = F + mPrev / 2 * ‖w‖ ^ 2 := by
    rw [lyapW_def]; dsimp [F, w, u, d]
    rw [show s.1 + Real.sqrt q • (s.1 - s.2) - minimizer f =
      s.1 - minimizer f + Real.sqrt q • (s.1 - s.2) by abel]
  have hW_eq : lyapW f m p s = F + m / 2 * ‖z‖ ^ 2 := by
    rw [lyapW_def]; dsimp [F, z, u, d]
    rw [show s.1 + Real.sqrt p • (s.1 - s.2) - minimizer f =
      s.1 - minimizer f + Real.sqrt p • (s.1 - s.2) by abel]
  have hw_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 2 * Real.sqrt q * ⟪u, d⟫_ℝ + q * ‖d‖ ^ 2 := by
    dsimp [w]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hq_pos.le, inner_smul_right]; ring
  have hz_sq : ‖z‖ ^ 2 = ‖u‖ ^ 2 + 2 * Real.sqrt p * ⟪u, d⟫_ℝ + p * ‖d‖ ^ 2 := by
    dsimp [z]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hp_pos.le, inner_smul_right]; ring
  have hmPrev_q : mPrev / 2 * q = LPrev / 2 := by dsimp [q]; field_simp [hmPrev_pos.ne']
  have hm_p : m / 2 * p = LPrev / 2 := by dsimp [p]; field_simp [hm_pos.ne']
  have hmPrev_sq : mPrev * Real.sqrt q = Real.sqrt LPrev * Real.sqrt mPrev := by
    dsimp [q]; rw [Real.sqrt_div hLPrev.le]
    field_simp [(Real.sqrt_pos.mpr hmPrev_pos).ne']; rw [Real.sq_sqrt hmPrev_pos.le]
  have hm_sq : m * Real.sqrt p = Real.sqrt LPrev * Real.sqrt m := by
    dsimp [p]; rw [Real.sqrt_div hLPrev.le]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; rw [Real.sq_sqrt hm_pos.le]
  have hgap : lyapW f mPrev q s - lyapW f m p s =
      (mPrev - m) / 2 * ‖u‖ ^ 2 +
        Real.sqrt LPrev * (Real.sqrt mPrev - Real.sqrt m) * ⟪u, d⟫_ℝ := by
    rw [hVA_eq, hW_eq, hw_sq, hz_sq]
    linear_combination ‖d‖ ^ 2 * (hmPrev_q - hm_p) + ⟪u, d⟫_ℝ * (hmPrev_sq - hm_sq)
  by_cases hin : 0 ≤ ⟪u, d⟫_ℝ
  · have hcoef : Real.sqrt LPrev * (Real.sqrt mPrev - Real.sqrt m) ≤
        Real.sqrt q * (mPrev - m) := by
      have hsq_mP : Real.sqrt mPrev ^ 2 = mPrev := Real.sq_sqrt hmPrev_pos.le
      have hsq_m : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
      have hdiff : mPrev - m =
        (Real.sqrt mPrev - Real.sqrt m) * (Real.sqrt mPrev + Real.sqrt m) := by
        nlinarith only [hsq_mP, hsq_m]
      dsimp [q]; rw [Real.sqrt_div hLPrev.le, hdiff]
      have hge1 : 1 ≤ (Real.sqrt mPrev + Real.sqrt m) / Real.sqrt mPrev := by
        rw [one_le_div (Real.sqrt_pos.mpr hmPrev_pos)]
        linarith only [Real.sqrt_nonneg m]
      have hfac := mul_le_mul_of_nonneg_left hge1
        (mul_nonneg (Real.sqrt_nonneg LPrev) (sub_nonneg.mpr (Real.sqrt_le_sqrt hmt)))
      linarith only [hfac, show Real.sqrt LPrev * (Real.sqrt mPrev - Real.sqrt m) *
          ((Real.sqrt mPrev + Real.sqrt m) / Real.sqrt mPrev) =
          Real.sqrt LPrev / Real.sqrt mPrev *
            ((Real.sqrt mPrev - Real.sqrt m) * (Real.sqrt mPrev + Real.sqrt m)) by ring]
    have hstep : lyapW f mPrev q s - lyapW f m p s ≤
        (mPrev - m) / mPrev * lyapW f mPrev q s := by
      have h1 : Real.sqrt LPrev * (Real.sqrt mPrev - Real.sqrt m) * ⟪u, d⟫_ℝ ≤
          Real.sqrt q * (mPrev - m) * ⟪u, d⟫_ℝ := mul_le_mul_of_nonneg_right hcoef hin
      have h2 : 0 ≤ (mPrev - m) / 2 * (q * ‖d‖ ^ 2) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hmt) zero_le_two)
          (mul_nonneg hq_pos.le (sq_nonneg _))
      have h3 : (mPrev - m) / 2 * ‖u‖ ^ 2 + Real.sqrt q * (mPrev - m) * ⟪u, d⟫_ℝ +
          (mPrev - m) / 2 * (q * ‖d‖ ^ 2) = (mPrev - m) / mPrev * (mPrev / 2 * ‖w‖ ^ 2) := by
        rw [hw_sq]; field_simp [hmPrev_pos.ne']
      have h4 : mPrev / 2 * ‖w‖ ^ 2 ≤ lyapW f mPrev q s := by linarith only [hVA_eq, hF_nn]
      have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg (sub_nonneg.mpr hmt) hmPrev_pos.le)
      linarith only [hgap, h1, h2, h3, h5]
    have hrat : (m / mPrev) * lyapW f mPrev q s ≤ lyapW f m p s := by
      have hrew : (m / mPrev) * lyapW f mPrev q s =
          lyapW f mPrev q s - (mPrev - m) / mPrev * lyapW f mPrev q s := by
        field_simp [hmPrev_pos.ne']; ring
      linarith only [hstep, hrew]
    have hmul := mul_le_mul_of_nonneg_left hrat (div_nonneg hmPrev_pos.le hm_pos.le)
    have hcancel : mPrev / m * (m / mPrev * lyapW f mPrev q s) = lyapW f mPrev q s := by
      field_simp [hm_pos.ne', hmPrev_pos.ne']
    linarith only [hmul, hcancel]
  · push Not at hin
    set sP := Real.sqrt mPrev
    set sm := Real.sqrt m
    have hsP_pos : 0 < sP := Real.sqrt_pos.mpr hmPrev_pos
    have hsm_pos : 0 < sm := Real.sqrt_pos.mpr hm_pos
    have hsm_le : sm ≤ sP := Real.sqrt_le_sqrt hmt
    have hsP_sq : sP ^ 2 = mPrev := Real.sq_sqrt hmPrev_pos.le
    have hsm_sq : sm ^ 2 = m := Real.sq_sqrt hm_pos.le
    have hu_le_y : ‖u‖ ^ 2 ≤ ‖s.2 - minimizer f‖ ^ 2 := by
      have hrew : s.2 - minimizer f = u - d := by dsimp [u, d]; abel
      have hsub := norm_sub_sq_real u d
      rw [hrew]; linarith only [hsub, hin, sq_nonneg ‖d‖]
    have hm_u_le : m / 2 * ‖u‖ ^ 2 ≤ lyapW f m p s := by
      have h1 : m / 2 * ‖u‖ ^ 2 ≤ m / 2 * ‖s.2 - minimizer f‖ ^ 2 := by gcongr
      have h2 := hf.half_mul_norm_sub_minimizer_sq_le s.2
      have hnn : 0 ≤ m / 2 * ‖z‖ ^ 2 := mul_nonneg (div_nonneg hm_pos.le zero_le_two) (sq_nonneg _)
      linarith only [h1, h2, hW_eq, hnn]
    have hm_z_le : m / 2 * ‖z‖ ^ 2 ≤ lyapW f m p s := by linarith only [hW_eq, hF_nn]
    have hsplit : (mPrev - m) / 2 =
        (sP - sm) / sm * (m / 2) + (sP - sm) / sm * (sP / sm) * (m / 2) := by
      rw [← hsP_sq, ← hsm_sq]; field_simp [hsm_pos.ne']; ring
    have hcross : Real.sqrt LPrev * (sP - sm) = (sP - sm) / sm * (m / 2) * (2 * Real.sqrt p) := by
      have h1 : (sP - sm) / sm * (m / 2) * (2 * Real.sqrt p) = (sP - sm) / sm * (m * Real.sqrt p) :=
        by ring
      rw [h1, hm_sq]
      field_simp [hsm_pos.ne']
    have hdrop : 0 ≤ (sP - sm) / sm * (m / 2) * (p * ‖d‖ ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hsm_le) hsm_pos.le)
        (div_nonneg hm_pos.le zero_le_two)) (mul_nonneg hp_pos.le (sq_nonneg _))
    have hgap_le : lyapW f mPrev q s - lyapW f m p s ≤
        (sP - sm) / sm * (m / 2 * ‖z‖ ^ 2) +
          (sP - sm) / sm * (sP / sm) * (m / 2 * ‖u‖ ^ 2) := by
      have hrew : (sP - sm) / sm * (m / 2 * ‖z‖ ^ 2) +
          (sP - sm) / sm * (sP / sm) * (m / 2 * ‖u‖ ^ 2) =
          (mPrev - m) / 2 * ‖u‖ ^ 2 + Real.sqrt LPrev * (sP - sm) * ⟪u, d⟫_ℝ +
            (sP - sm) / sm * (m / 2) * (p * ‖d‖ ^ 2) := by
        rw [hz_sq, hsplit, hcross]; ring
      linarith only [hgap, hrew, hdrop]
    have hsum_coef : (sP - sm) / sm + (sP - sm) / sm * (sP / sm) = (mPrev - m) / m := by
      rw [← hsP_sq, ← hsm_sq]; field_simp [hsm_pos.ne']; ring
    have hW_bound : lyapW f mPrev q s - lyapW f m p s ≤ (mPrev - m) / m * lyapW f m p s := by
      have ha := mul_le_mul_of_nonneg_left hm_z_le (div_nonneg (sub_nonneg.mpr hsm_le) hsm_pos.le)
      have hb := mul_le_mul_of_nonneg_left hm_u_le
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hsm_le) hsm_pos.le)
          (div_nonneg hsP_pos.le hsm_pos.le))
      have hrew : (mPrev - m) / m * lyapW f m p s =
          (sP - sm) / sm * lyapW f m p s + (sP - sm) / sm * (sP / sm) * lyapW f m p s := by
        linear_combination -lyapW f m p s * hsum_coef
      linarith only [hgap_le, ha, hb, hrew]
    have hfinal : lyapW f m p s + (mPrev - m) / m * lyapW f m p s = mPrev / m * lyapW f m p s := by
      field_simp [hm_pos.ne']; ring
    linarith only [hW_bound, hfinal]

/-- Lemma `\label{lem:sm-gc-Lyapgd-2-Lyapacc-ascent}`: transition bridge bounding `lyapVNAGt` by
`(m_{t-1} / m) * lyapVGDt` when `t ≥ 1` and `m ≤ m_{t-1} ≤ L_{t-1}`. -/
theorem lyapVNAGt_le_mul_lyapVGDt [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq mEst : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hmt_ge : m ≤ mEst (t - 1)) (hmt_le : mEst (t - 1) ≤ LSeq (t - 1)) (s : E × E) :
    lyapVNAGt f LSeq mEst t s ≤ (mEst (t - 1) / m) * lyapVGDt f m LSeq mEst t s := by
  have ht_ne : t ≠ 0 := by omega
  have hm_pos : 0 < m := hf.strong_pos
  have hLPrev_pos : 0 < LSeq (t - 1) := hm_pos.trans_le (hmt_ge.trans hmt_le)
  have hW_le_VGD : lyapWt f m LSeq t s ≤ lyapVGDt f m LSeq mEst t s := by
    rw [lyapVGDt_def]
    have hα_nn : 0 ≤ nagAlphaBarT LSeq m mEst t := by
      rw [nagAlphaBarT_def]; simp only [ht_ne, ↓reduceIte]
      rcases eq_or_lt_of_le (hmt_ge.trans hmt_le) with hEq | hgt
      · rw [← hEq, nagAlpha_self]; norm_num
      · rw [nagAlpha_of_ne (ne_of_gt hgt)]
        have hθ_pos : 0 < nagFreeMomentum (LSeq (t - 1)) m := by
          rw [nagFreeMomentum_def]
          exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm_pos.le hgt))
            (add_pos (Real.sqrt_pos.mpr hLPrev_pos) (Real.sqrt_pos.mpr hm_pos))
        have hβ_le : nagFreeMomentum (LSeq (t - 1)) (mEst (t - 1)) ≤
            nagFreeMomentum (LSeq (t - 1)) m := by
          rw [nagFreeMomentum_def, nagFreeMomentum_def]
          have hd1 : 0 < Real.sqrt (LSeq (t - 1)) + Real.sqrt (mEst (t - 1)) :=
            add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
              (Real.sqrt_pos.mpr (hm_pos.trans_le hmt_ge))
          have hd2 : 0 < Real.sqrt (LSeq (t - 1)) + Real.sqrt m :=
            add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hm_pos)
          rw [div_le_div_iff₀ hd1 hd2]
          nlinarith only [Real.sqrt_nonneg (LSeq (t - 1)), Real.sqrt_le_sqrt hmt_ge]
        linarith only [(div_le_one hθ_pos).mpr hβ_le]
    have hU_nn : 0 ≤ lyapUt f LSeq t s := by
      rw [lyapUt_def]; simp only [ht_ne, ↓reduceIte, lyapU_def]
      exact add_nonneg (hf.sub_minimizer_nonneg s.2)
        (mul_nonneg (div_nonneg hLPrev_pos.le zero_le_two) (sq_nonneg _))
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hα_nn (Real.sqrt_nonneg _)) hU_nn)
  have hbridge : lyapVNAGt f LSeq mEst t s ≤ (mEst (t - 1) / m) * lyapWt f m LSeq t s := by
    rw [lyapVNAGt_def, lyapWt_def]; simp only [ht_ne, ↓reduceIte]
    exact lyapW_le_mul_lyapW_of_ge hf hLPrev_pos hmt_ge s
  exact hbridge.trans (mul_le_mul_of_nonneg_left hW_le_VGD
    (div_nonneg (hm_pos.trans_le hmt_ge).le hm_pos.le))

end Case2

/-! ### Main Global Convergence Theorem and Iterate Norm Decay Bounds -/

section GlobalConvergenceMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sharp initial `V^{\mathrm{GD}}_0` bound using `1 / \sqrt{L_0^{\mathrm{cur}} / m}` when
`L / m ≥ 2` and `L_0 ≤ LSeq 0 ≤ max L_0 (2 L)`:
`V^{\mathrm{GD}}_0(x₀, x₀) ≤ 2 * max L₀ L * ‖x₀ - x^\star‖ ^ 2`. -/
private theorem lyapVGDt_zero_le_max_of_kappa_ge_two [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ : ℝ} (hmL₀ : m ≤ L₀)
    {LSeq mEst : ℕ → ℝ} (hL0_lb : L₀ ≤ LSeq 0) (hL0_ub : LSeq 0 ≤ max L₀ (2 * L))
    (hm0_le : mEst 0 ≤ LSeq 0) (x₀ : E) :
    lyapVGDt f m LSeq mEst 0 (x₀, x₀) ≤ 2 * max L₀ L * ‖x₀ - minimizer f‖ ^ 2 := by
  have hm_pos : 0 < m := hf.strong_pos
  have hL0_ge : m ≤ LSeq 0 := hmL₀.trans hL0_lb
  have hL0_pos : 0 < LSeq 0 := hm_pos.trans_le hL0_ge
  have h2m_le_L : 2 * m ≤ L := by rwa [le_div_iff₀ hm_pos] at hκ
  have hf0 := hf.sub_minimizer_le_half_mul_norm_sub_sq x₀
  have hW0 : lyapW f m (LSeq 0 / m) (x₀, x₀) ≤ max L₀ L * ‖x₀ - minimizer f‖ ^ 2 := by
    rw [lyapW_apply]; simp only [sub_self, smul_zero, add_zero]
    have hL_le : L ≤ max L₀ L := le_max_right _ _
    nlinarith only [hf0, h2m_le_L, hm_pos, hL_le, sq_nonneg ‖x₀ - minimizer f‖]
  have hsq_ge1 : 1 ≤ Real.sqrt (LSeq 0 / m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hm_pos).mpr hL0_ge)
  have hsq_pos : 0 < Real.sqrt (LSeq 0 / m) := zero_lt_one.trans_le hsq_ge1
  have hα_le1 : 1 - nagAlpha (LSeq 0) m (mEst 0) ≤ 1 := by
    rcases eq_or_lt_of_le hL0_ge with hEq | hgt
    · rw [← hEq, nagAlpha_self]; norm_num
    · rw [nagAlpha_of_ne (ne_of_gt hgt)]
      have hθ_pos : 0 < nagFreeMomentum (LSeq 0) m := by
        rw [nagFreeMomentum_def]
        exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm_pos.le hgt))
          (add_pos (Real.sqrt_pos.mpr hL0_pos) (Real.sqrt_pos.mpr hm_pos))
      linarith only [div_nonneg (nagFreeMomentum_nonneg hm0_le) hθ_pos.le]
  have hsqrt_prod_le : Real.sqrt (LSeq 0 * m) ≤ max L₀ L := by
    rw [Real.sqrt_le_left (le_trans (hm_pos.trans_le hmL₀).le (le_max_left L₀ L))]
    rcases le_total L₀ (2 * L) with hle | hge
    · rw [max_eq_right hle] at hL0_ub
      have h1 : LSeq 0 * m ≤ (2 * L) * m := mul_le_mul_of_nonneg_right hL0_ub hm_pos.le
      have h2 : (2 * L) * m ≤ L ^ 2 := by nlinarith only [h2m_le_L, hf.smooth_pos]
      have h3 : L ^ 2 ≤ max L₀ L ^ 2 := by
        exact pow_le_pow_left₀ hf.smooth_pos.le (le_max_right L₀ L) 2
      linarith only [h1, h2, h3]
    · rw [max_eq_left hge] at hL0_ub
      have h1 : LSeq 0 * m ≤ L₀ * L₀ :=
        mul_le_mul hL0_ub hmL₀ hm_pos.le (hm_pos.trans_le hmL₀).le
      have h2 : L₀ ^ 2 ≤ max L₀ L ^ 2 :=
        pow_le_pow_left₀ (hm_pos.trans_le hmL₀).le (le_max_left L₀ L) 2
      linarith only [h1, h2]
  have hU_div : lyapU f (LSeq 0) (x₀, x₀) / Real.sqrt (LSeq 0 / m) ≤
      max L₀ L * ‖x₀ - minimizer f‖ ^ 2 := by
    have hU0 : lyapU f (LSeq 0) (x₀, x₀) ≤ (L + LSeq 0) / 2 * ‖x₀ - minimizer f‖ ^ 2 := by
      rw [lyapU_apply]; linarith only [hf0]
    have h1 := div_le_div_of_nonneg_right hU0 hsq_pos.le
    have hL_div : L / Real.sqrt (LSeq 0 / m) ≤ max L₀ L :=
      (div_le_self hf.smooth_pos.le hsq_ge1).trans (le_max_right L₀ L)
    have hL0_div : LSeq 0 / Real.sqrt (LSeq 0 / m) = Real.sqrt (LSeq 0 * m) := by
      rw [Real.sqrt_div hL0_pos.le, Real.sqrt_mul hL0_pos.le]
      field_simp [(Real.sqrt_pos.mpr hL0_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
      rw [Real.sq_sqrt hL0_pos.le]
    have hcoef : (L + LSeq 0) / 2 / Real.sqrt (LSeq 0 / m) ≤ max L₀ L := by
      have hrew : (L + LSeq 0) / 2 / Real.sqrt (LSeq 0 / m) =
          (L / Real.sqrt (LSeq 0 / m) + LSeq 0 / Real.sqrt (LSeq 0 / m)) / 2 := by ring
      rw [hrew, hL0_div]; linarith only [hL_div, hsqrt_prod_le]
    calc lyapU f (LSeq 0) (x₀, x₀) / Real.sqrt (LSeq 0 / m)
      _ ≤ ((L + LSeq 0) / 2 * ‖x₀ - minimizer f‖ ^ 2) / Real.sqrt (LSeq 0 / m) := h1
      _ = (L + LSeq 0) / 2 / Real.sqrt (LSeq 0 / m) * ‖x₀ - minimizer f‖ ^ 2 := by ring
      _ ≤ max L₀ L * ‖x₀ - minimizer f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hU_nn : 0 ≤ lyapU f (LSeq 0) (x₀, x₀) := by
    rw [lyapU_apply]
    exact add_nonneg (hf.sub_minimizer_nonneg x₀)
      (mul_nonneg (div_nonneg hL0_pos.le zero_le_two) (sq_nonneg _))
  have hU_term : (1 - nagAlpha (LSeq 0) m (mEst 0)) / Real.sqrt (LSeq 0 / m) *
      lyapU f (LSeq 0) (x₀, x₀) ≤ lyapU f (LSeq 0) (x₀, x₀) / Real.sqrt (LSeq 0 / m) := by
    rw [show (1 - nagAlpha (LSeq 0) m (mEst 0)) / Real.sqrt (LSeq 0 / m) *
        lyapU f (LSeq 0) (x₀, x₀) =
        (1 - nagAlpha (LSeq 0) m (mEst 0)) * (lyapU f (LSeq 0) (x₀, x₀) / Real.sqrt (LSeq 0 / m))
      by ring]
    exact mul_le_of_le_one_left (div_nonneg hU_nn hsq_pos.le) hα_le1
  rw [lyapVGDt_zero]
  linarith only [hW0, hU_term, hU_div]

/-- General form of the main global convergence theorem: global convergence for
any time-varying `IsNagFreeAdaptiveTrajectory` with weak geometric update `γ ∈ (1, 2]`,
`L / m ≥ 2`, `m ≤ L₀`, `mEst 0 ∈ [m, L₀]`, and `LSeq k ∈ [L₀, max L₀ (2 L)]`. Yields the sharper
`(1 - 1 / κBar) ^ (t + 1)` rate at `y (t + 1)`. -/
theorem adaptive_global_convergence [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ γ : ℝ}
    (hmL₀ : m ≤ L₀) (hγ2 : γ ≤ 2) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst)
    (hm0_ge : m ≤ mEst 0) (hm0_le : mEst 0 ≤ L₀)
    (hL_lb : ∀ k, L₀ ≤ LSeq k) (hL_ub : ∀ k, LSeq k ≤ max L₀ (2 * L)) (t : ℕ) :
    let κBar := max L₀ (2 * L) / m
    f (y (t + 1)) - f (minimizer f) ≤
      (1 - 1 / κBar) ^ (t + 1) * (8 * max L₀ L * κBar ^ 3 * ‖x 0 - minimizer f‖ ^ 2) := by
  intro κBar
  obtain ⟨hy0, hL_mono, hL_pos, _, _, _, hm_anti, hm_pos, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  obtain ⟨hγ1, hm_lb, _⟩ := satisfiesGeometricUpdateWeak_iff.mp hgeom
  have hm_pos_val : 0 < m := hf.strong_pos
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ1
  have hLMax_pos : 0 < max L₀ (2 * L) := lt_of_lt_of_le (by linarith only [hf.smooth_pos])
    (le_max_right L₀ (2 * L))
  have hκBar_ge4 : 4 ≤ κBar := by
    dsimp [κBar]; rw [le_div_iff₀ hm_pos_val]
    have h2m_le_L : 2 * m ≤ L := by rwa [le_div_iff₀ hm_pos_val] at hκ
    exact (by linarith only [h2m_le_L] : 4 * m ≤ 2 * L).trans (le_max_right L₀ (2 * L))
  have hκBar_pos : 0 < κBar := by linarith only [hκBar_ge4]
  have hκBar_ge1 : 1 ≤ κBar := by linarith only [hκBar_ge4]
  have hrate_eq : gdRate κBar = 1 - 1 / κBar := by
    rw [gdRate_apply]; field_simp [hκBar_pos.ne']
  have hrate_nn : 0 ≤ 1 - 1 / κBar := by
    rw [← hrate_eq, gdRate_apply]; exact div_nonneg (by linarith only [hκBar_ge1]) hκBar_pos.le
  have hV0_le : lyapVGDt f m LSeq mEst 0 (x 0, y 0) ≤
      2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2 := by
    rw [hy0]
    exact lyapVGDt_zero_le_max_of_kappa_ge_two hf hκ hmL₀ (hL_lb 0) (hL_ub 0) (hm_le_L 0) (x 0)
  have hmax_pos : 0 < max L₀ L := lt_of_lt_of_le hf.smooth_pos (le_max_right L₀ L)
  have hgd_prod_le : ∀ n : ℕ,
      ∏ i ∈ Finset.Icc 1 (n + 1), gdRate (LSeq (i - 1) / m) ≤ (1 - 1 / κBar) ^ (n + 1) := by
    intro n
    have h1 : ∏ i ∈ Finset.Icc 1 (n + 1), gdRate (LSeq (i - 1) / m) ≤
        ∏ _i ∈ Finset.Icc 1 (n + 1), gdRate κBar :=
      Finset.prod_le_prod₀
        (fun i _ ↦ by
          have hLi : 1 ≤ LSeq (i - 1) / m :=
            (one_le_div hm_pos_val).mpr (hmL₀.trans (hL_lb (i - 1)))
          rw [gdRate_apply]; exact div_nonneg (sub_nonneg.mpr hLi) (zero_lt_one.trans_le hLi).le)
        (fun i _ ↦ by
          have hLi : 1 ≤ LSeq (i - 1) / m :=
            (one_le_div hm_pos_val).mpr (hmL₀.trans (hL_lb (i - 1)))
          have hle : LSeq (i - 1) / m ≤ κBar :=
            div_le_div_of_nonneg_right (hL_ub (i - 1)) hm_pos_val.le
          rw [gdRate_apply, gdRate_apply,
            div_le_div_iff₀ (zero_lt_one.trans_le hLi) hκBar_pos]
          nlinarith only [hLi, hle])
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, hrate_eq] at h1
    exact h1
  have hVGD_bound : ∀ n : ℕ, m ≤ mEst n →
      lyapVGDt f m LSeq mEst (n + 1) (x (n + 1), y (n + 1)) ≤
        ((LSeq n / m) ^ 2 / (LSeq 0 / m) ^ 2) * (1 - 1 / κBar) ^ (n + 1) *
          (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2) := by
    intro n hmn
    have hmain := lyapVGDt_le_initial_mul hf htraj hmn
    have hV0_nn : 0 ≤ lyapVGDt f m LSeq mEst 0 (x 0, y 0) :=
      (lyapVGDt_nonneg_and_antitone hf hL_mono hm_anti hm_le_L hmn).1 0 (Nat.zero_le _) _
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 (n + 1), gdRate (LSeq (i - 1) / m) :=
      Finset.prod_nonneg fun i _ ↦ by
        have hLi : 1 ≤ LSeq (i - 1) / m :=
          (one_le_div hm_pos_val).mpr (hmL₀.trans (hL_lb (i - 1)))
        rw [gdRate_apply]; exact div_nonneg (sub_nonneg.mpr hLi) (zero_lt_one.trans_le hLi).le
    have ha := mul_le_mul_of_nonneg_left (hgd_prod_le n)
      (div_nonneg (sq_nonneg (LSeq n / m)) (sq_nonneg (LSeq 0 / m)))
    have hcoeff_nn : 0 ≤ (LSeq n / m) ^ 2 / (LSeq 0 / m) ^ 2 * (1 - 1 / κBar) ^ (n + 1) :=
      (mul_nonneg (div_nonneg (sq_nonneg (LSeq n / m)) (sq_nonneg (LSeq 0 / m))) hprod_nn).trans ha
    exact (hmain.trans (mul_le_mul_of_nonneg_right ha hV0_nn)).trans
      (mul_le_mul_of_nonneg_left hV0_le hcoeff_nn)
  by_cases hmt : m ≤ mEst t
  · have hV := hVGD_bound t hmt
    have hf_le : f (y (t + 1)) - f (minimizer f) ≤
        lyapVGDt f m LSeq mEst (t + 1) (x (t + 1), y (t + 1)) := by
      have hW_nn : f (y (t + 1)) - f (minimizer f) ≤
          lyapWt f m LSeq (t + 1) (x (t + 1), y (t + 1)) := by
        rw [lyapWt_succ, lyapW_apply]
        exact le_add_of_nonneg_right
          (mul_nonneg (div_nonneg hm_pos_val.le zero_le_two) (sq_nonneg _))
      have hU_nn : 0 ≤ lyapUt f LSeq (t + 1) (x (t + 1), y (t + 1)) := by
        rw [lyapUt_succ, lyapU_apply]
        exact add_nonneg (hf.sub_minimizer_nonneg _)
          (mul_nonneg (div_nonneg (hL_pos t).le zero_le_two) (sq_nonneg _))
      have hα_nn : 0 ≤ nagAlphaBarT LSeq m mEst (t + 1) := by
        rw [nagAlphaBarT_succ]
        rcases eq_or_lt_of_le (hmt.trans (hm_le_L t)) with hEq | hgt
        · rw [← hEq, nagAlpha_self]; norm_num
        · rw [nagAlpha_of_ne (ne_of_gt hgt)]
          have hθ_pos : 0 < nagFreeMomentum (LSeq t) m := by
            rw [nagFreeMomentum_def]
            exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm_pos_val.le hgt))
              (add_pos (Real.sqrt_pos.mpr (hL_pos t)) (Real.sqrt_pos.mpr hm_pos_val))
          have hβ_le : nagFreeMomentum (LSeq t) (mEst t) ≤ nagFreeMomentum (LSeq t) m := by
            rw [nagFreeMomentum_def, nagFreeMomentum_def]
            have hd1 : 0 < Real.sqrt (LSeq t) + Real.sqrt (mEst t) :=
              add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (hm_pos t))
            have hd2 : 0 < Real.sqrt (LSeq t) + Real.sqrt m :=
              add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hm_pos_val)
            rw [div_le_div_iff₀ hd1 hd2]
            nlinarith only [Real.sqrt_nonneg (LSeq t), Real.sqrt_le_sqrt hmt]
          linarith only [(div_le_one hθ_pos).mpr hβ_le]
      rw [lyapVGDt_def]
      have hterm_nn : 0 ≤ nagAlphaBarT LSeq m mEst (t + 1) /
          Real.sqrt ((if t + 1 = 0 then LSeq 0 else LSeq (t + 1 - 1)) / m) *
            lyapUt f LSeq (t + 1) (x (t + 1), y (t + 1)) :=
        mul_nonneg (div_nonneg hα_nn (Real.sqrt_nonneg _)) hU_nn
      linarith only [hW_nn, hterm_nn]
    have hrat_le : (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2 ≤ κBar ^ 2 := by
      have h1 : LSeq t / m ≤ κBar := div_le_div_of_nonneg_right (hL_ub t) hm_pos_val.le
      have h2 : 1 ≤ (LSeq 0 / m) ^ 2 :=
        one_le_pow₀ ((one_le_div hm_pos_val).mpr (hmL₀.trans (hL_lb 0)))
      exact (div_le_self (sq_nonneg _) h2).trans
        (pow_le_pow_left₀ (div_nonneg (hL_pos t).le hm_pos_val.le) h1 2)
    have hpref_le : (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2 * 2 ≤ 8 * κBar ^ 3 := by
      have hκ2_le : κBar ^ 2 ≤ κBar ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hκBar_ge1
      linarith only [hrat_le, hκ2_le, sq_nonneg κBar]
    have hscale : (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2 * (1 - 1 / κBar) ^ (t + 1) *
        (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2) ≤
        (1 - 1 / κBar) ^ (t + 1) * (8 * max L₀ L * κBar ^ 3 * ‖x 0 - minimizer f‖ ^ 2) := by
      have hnn : 0 ≤ (1 - 1 / κBar) ^ (t + 1) * max L₀ L * ‖x 0 - minimizer f‖ ^ 2 :=
        mul_nonneg (mul_nonneg (pow_nonneg hrate_nn _) hmax_pos.le) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hpref_le hnn
      linarith only [hmul]
    exact (hf_le.trans hV).trans hscale
  · push Not at hmt
    have h_exists : ∃ k : ℕ, mEst k < m := ⟨t, hmt⟩
    classical
    let T := Nat.find h_exists
    have hT_spec : mEst T < m := Nat.find_spec h_exists
    have hT_le_t : T ≤ t := Nat.find_le hmt
    have hT_ge1 : 1 ≤ T := by
      by_contra h0
      have hT0 : T = 0 := by omega
      rw [hT0] at hT_spec
      linarith only [hm0_ge, hT_spec]
    have hTprev_ge : m ≤ mEst (T - 1) := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min h_exists (by omega : T - 1 < T) hlt
    have hT_eq : T - 1 + 1 = T := by omega
    have hVGD_T : lyapVGDt f m LSeq mEst T (x T, y T) ≤
        ((LSeq (T - 1) / m) ^ 2 / (LSeq 0 / m) ^ 2) * (1 - 1 / κBar) ^ T *
          (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2) := by
      have h := hVGD_bound (T - 1) hTprev_ge
      rwa [hT_eq] at h
    have hbridge := lyapVNAGt_le_mul_lyapVGDt hf hT_ge1 hTprev_ge (hm_le_L (T - 1)) (x T, y T)
    have hacc := lyapVNAGt_sub_minimizer_le_accRate hf htraj hT_ge1 hT_spec.le hT_le_t
    have hacc_prod_le :
        ∏ i ∈ Finset.Icc (T + 1) (t + 1), accRate (LSeq (i - 1) / mEst (i - 1)) ≤
          (1 - 1 / κBar) ^ (t + 1 - T) := by
      have h1 : ∏ i ∈ Finset.Icc (T + 1) (t + 1), accRate (LSeq (i - 1) / mEst (i - 1)) ≤
          ∏ _i ∈ Finset.Icc (T + 1) (t + 1), (1 - 1 / κBar) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ accRate_nonneg ((one_le_div (hm_pos (i - 1))).mpr (hm_le_L (i - 1))))
          (fun i _ ↦ by
            have hq_ge1 : 1 ≤ LSeq (i - 1) / mEst (i - 1) :=
              (one_le_div (hm_pos (i - 1))).mpr (hm_le_L (i - 1))
            have hq_ub : LSeq (i - 1) / mEst (i - 1) ≤ γ * κBar := by
              have hrew : γ * κBar = max L₀ (2 * L) / (m / γ) := by
                dsimp [κBar]; field_simp [hm_pos_val.ne', hγ_pos.ne']
              rw [hrew]
              exact div_le_div₀ hLMax_pos.le (hL_ub (i - 1))
                (div_pos hm_pos_val hγ_pos) (hm_lb (i - 1))
            exact (accRate_le_of_le hq_ge1 hq_ub).trans
              (accRate_mul_le_gdRate hγ_pos hκBar_ge1 (by linarith only [hγ2, hκBar_ge4])))
      rw [Finset.prod_const, Nat.card_Icc, show t + 1 + 1 - (T + 1) = t + 1 - T by omega] at h1
      exact h1
    have hVT_nn : 0 ≤ lyapVNAGt f LSeq mEst T (x T, y T) := by
      have hT_ne : T ≠ 0 := by omega
      rw [lyapVNAGt_def]; simp only [hT_ne, ↓reduceIte, lyapW_def]
      exact add_nonneg (hf.sub_minimizer_nonneg (y T))
        (mul_nonneg (div_nonneg (hm_pos (T - 1)).le zero_le_two) (sq_nonneg _))
    have hstep1 : f (y (t + 1)) - f (minimizer f) ≤
        (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
          (1 - 1 / κBar) ^ (t + 1 - T) * lyapVNAGt f LSeq mEst T (x T, y T) :=
      hacc.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hacc_prod_le (div_nonneg (sq_nonneg _) (sq_nonneg _))) hVT_nn)
    have hcoeff_nn : 0 ≤ (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
        (1 - 1 / κBar) ^ (t + 1 - T) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hrate_nn _)
    have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left
      (hbridge.trans (mul_le_mul_of_nonneg_left hVGD_T
        (div_nonneg (hm_pos (T - 1)).le hm_pos_val.le))) hcoeff_nn)
    have hpow_sum : (1 - 1 / κBar) ^ (t + 1 - T) * (1 - 1 / κBar) ^ T =
        (1 - 1 / κBar) ^ (t + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : T ≤ t + 1)]
    have hpref_eq : (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
        (mEst (T - 1) / m) * ((LSeq (T - 1) / m) ^ 2 / (LSeq 0 / m) ^ 2) =
        (LSeq t / mEst t) ^ 2 * (mEst (T - 1) / LSeq 0) ^ 2 * (mEst (T - 1) / m) := by
      field_simp [(hL_pos (T - 1)).ne', (hL_pos 0).ne', (hm_pos (T - 1)).ne', hm_pos_val.ne']
    have hqt_le : LSeq t / mEst t ≤ 2 * κBar := by
      have h1 : LSeq t / mEst t ≤ γ * κBar := by
        have hrew : γ * κBar = max L₀ (2 * L) / (m / γ) := by
          dsimp [κBar]; field_simp [hm_pos_val.ne', hγ_pos.ne']
        rw [hrew]
        exact div_le_div₀ hLMax_pos.le (hL_ub t) (div_pos hm_pos_val hγ_pos) (hm_lb t)
      exact h1.trans (mul_le_mul_of_nonneg_right hγ2 hκBar_pos.le)
    have hqt2_le : (LSeq t / mEst t) ^ 2 ≤ 4 * κBar ^ 2 := by
      have h := pow_le_pow_left₀ (div_nonneg (hL_pos t).le (hm_pos t).le) hqt_le 2
      linarith only [h]
    have hmL0_le : mEst (T - 1) / LSeq 0 ≤ 1 := by
      rw [div_le_one (hL_pos 0)]
      exact ((hm_anti (Nat.zero_le _)).trans hm0_le).trans (hL_lb 0)
    have hmL0_sq : (mEst (T - 1) / LSeq 0) ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ (div_nonneg (hm_pos (T - 1)).le (hL_pos 0).le) hmL0_le 2
      simpa only [one_pow] using h
    have hmPrev_div : mEst (T - 1) / m ≤ κBar := by
      dsimp [κBar]
      exact div_le_div_of_nonneg_right
        (((hm_anti (Nat.zero_le _)).trans hm0_le).trans (le_max_left L₀ (2 * L))) hm_pos_val.le
    have hpref_le : (LSeq t / mEst t) ^ 2 * (mEst (T - 1) / LSeq 0) ^ 2 * (mEst (T - 1) / m) ≤
        4 * κBar ^ 3 := by
      have h1 : (LSeq t / mEst t) ^ 2 * (mEst (T - 1) / LSeq 0) ^ 2 ≤ 4 * κBar ^ 2 :=
        (mul_le_of_le_one_right (sq_nonneg _) hmL0_sq).trans hqt2_le
      have h2 := mul_le_mul h1 hmPrev_div (div_nonneg (hm_pos (T - 1)).le hm_pos_val.le)
        (by positivity : 0 ≤ 4 * κBar ^ 2)
      linarith only [h2]
    have hrhs_eq : (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
        (1 - 1 / κBar) ^ (t + 1 - T) *
        (mEst (T - 1) / m * (((LSeq (T - 1) / m) ^ 2 / (LSeq 0 / m) ^ 2) *
          (1 - 1 / κBar) ^ T * (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2))) =
        ((LSeq t / mEst t) ^ 2 * (mEst (T - 1) / LSeq 0) ^ 2 * (mEst (T - 1) / m)) *
          ((1 - 1 / κBar) ^ (t + 1) * (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2)) := by
      calc (LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
            (1 - 1 / κBar) ^ (t + 1 - T) *
            (mEst (T - 1) / m * (((LSeq (T - 1) / m) ^ 2 / (LSeq 0 / m) ^ 2) *
              (1 - 1 / κBar) ^ T * (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2)))
        _ = ((LSeq t / mEst t) ^ 2 / (LSeq (T - 1) / mEst (T - 1)) ^ 2 *
              (mEst (T - 1) / m) * ((LSeq (T - 1) / m) ^ 2 / (LSeq 0 / m) ^ 2)) *
              (((1 - 1 / κBar) ^ (t + 1 - T) * (1 - 1 / κBar) ^ T) *
                (2 * max L₀ L * ‖x 0 - minimizer f‖ ^ 2)) := by ring
        _ = _ := by rw [hpref_eq, hpow_sum]
    rw [hrhs_eq] at hstep2
    have hmul := mul_le_mul_of_nonneg_right hpref_le
      (mul_nonneg (pow_nonneg hrate_nn (t + 1))
        (mul_nonneg (mul_nonneg zero_le_two hmax_pos.le) (sq_nonneg ‖x 0 - minimizer f‖)))
    linarith only [hstep2, hmul]

/-- All-iterate form of the main global convergence theorem for NAG-free
(`\label{alg:nag-free}`, `nagFreeAdaptiveY`), valid for every `t : ℕ` including `t = 0`. -/
theorem nagFreeAdaptive_global_convergence_all [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ γ γL : ℝ}
    (hmL₀ : m ≤ L₀) (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hγL1 : 1 < γL) (hγL2 : γL ≤ 2)
    (x₀ : E) (t : ℕ) :
    let κBar := max L₀ (2 * L) / m
    f (nagFreeAdaptiveY f γ γL x₀ L₀ t) - f (minimizer f) ≤
      (1 - 1 / κBar) ^ t * (8 * max L₀ L * κBar ^ 3 * ‖x₀ - minimizer f‖ ^ 2) := by
  intro κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hL₀_pos : 0 < L₀ := hm_pos.trans_le hmL₀
  have hκBar_ge1 : 1 ≤ κBar := by
    dsimp [κBar]; rw [one_le_div hm_pos]
    exact hmL₀.trans (le_max_left L₀ (2 * L))
  cases t with
  | zero =>
    rw [nagFreeAdaptiveY_zero, pow_zero, one_mul]
    have hf0 := hf.sub_minimizer_le_half_mul_norm_sub_sq x₀
    have hκ3_ge1 : 1 ≤ κBar ^ 3 := one_le_pow₀ hκBar_ge1
    have hL_le : L ≤ max L₀ L := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hκ3_ge1
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (hf.smooth_pos.trans_le hL_le).le)
        (sq_nonneg ‖x₀ - minimizer f‖))
    nlinarith only [hf0, hL_le, hmul, hf.smooth_pos, sq_nonneg ‖x₀ - minimizer f‖]
  | succ k =>
    obtain ⟨htraj, hL_bounds, _, hgeom_fn⟩ := hf.nagFreeAdaptive_properties hγ1 hγL1 x₀ hL₀_pos
    have hL_ub : ∀ j, nagFreeAdaptiveLCur f γ γL x₀ L₀ j ≤ max L₀ (2 * L) := fun j ↦
      (hL_bounds j).2.trans (max_le_max_left L₀
        (mul_le_mul_of_nonneg_right hγL2 hf.smooth_pos.le))
    simpa only [nagFreeAdaptiveX_zero] using
      adaptive_global_convergence hf hκ hmL₀ hγ2 htraj (hgeom_fn hmL₀)
        (by rw [nagFreeAdaptiveM_zero]; exact hmL₀)
        (by rw [nagFreeAdaptiveM_zero]) (fun j ↦ (hL_bounds j).1) hL_ub k

/-- Main global convergence theorem (`\label{thm:gc}`, `sec_convergence_guarantees.tex:11-22`):
global convergence of NAG-free (`\label{alg:nag-free}`, `nagFreeAdaptiveY`) with arbitrary
backtracking factor `\gamma_L \in (1, 2]` and geometric decay factor `\gamma \in (1, 2]`. -/
theorem nagFreeAdaptive_global_convergence [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ γ γL : ℝ}
    (hmL₀ : m ≤ L₀) (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hγL1 : 1 < γL) (hγL2 : γL ≤ 2)
    (x₀ : E) (t : ℕ) :
    let κBar := max L₀ (2 * L) / m
    f (nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1)) - f (minimizer f) ≤
      (1 - 1 / κBar) ^ t * (8 * max L₀ L * κBar ^ 3 * ‖x₀ - minimizer f‖ ^ 2) := by
  intro κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hκBar_ge1 : 1 ≤ κBar := by
    dsimp [κBar]; rw [one_le_div hm_pos]; exact hmL₀.trans (le_max_left L₀ (2 * L))
  have hκBar_pos : 0 < κBar := zero_lt_one.trans_le hκBar_ge1
  have hrate_nn : 0 ≤ 1 - 1 / κBar := sub_nonneg.mpr ((div_le_one hκBar_pos).mpr hκBar_ge1)
  have hrate_le1 : 1 - 1 / κBar ≤ 1 := by linarith only [one_div_pos.mpr hκBar_pos]
  have hpow : (1 - 1 / κBar) ^ (t + 1) ≤ (1 - 1 / κBar) ^ t := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hrate_nn t) hrate_le1
  have hbase := nagFreeAdaptive_global_convergence_all hf hκ hmL₀ hγ1 hγ2 hγL1 hγL2 x₀ (t + 1)
  have hmax_nn : 0 ≤ max L₀ L := (hf.smooth_pos.trans_le (le_max_right L₀ L)).le
  exact hbase.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

/-! ### Iterate-to-Minimizer Distance Decay Bounds -/

/-- Squared iterate-to-minimizer distance decay for `nagFreeAdaptiveY` for all `t : ℕ`. -/
theorem norm_nagFreeAdaptiveY_sub_minimizer_sq_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ γ γL : ℝ}
    (hmL₀ : m ≤ L₀) (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hγL1 : 1 < γL) (hγL2 : γL ≤ 2)
    (x₀ : E) (t : ℕ) :
    let κBar := max L₀ (2 * L) / m
    ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ ^ 2 ≤
      16 * κBar ^ 4 * (1 - 1 / κBar) ^ t * ‖x₀ - minimizer f‖ ^ 2 := by
  intro κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hκBar_ge1 : 1 ≤ κBar := by
    dsimp [κBar]; rw [one_le_div hm_pos]; exact hmL₀.trans (le_max_left L₀ (2 * L))
  have hrate_nn : 0 ≤ 1 - 1 / κBar := by
    have h1 : 1 / κBar ≤ 1 := (div_le_one (zero_lt_one.trans_le hκBar_ge1)).mpr hκBar_ge1
    linarith only [h1]
  have hgc := nagFreeAdaptive_global_convergence_all hf hκ hmL₀ hγ1 hγ2 hγL1 hγL2 x₀ t
  have hsc := hf.half_mul_norm_sub_minimizer_sq_le (nagFreeAdaptiveY f γ γL x₀ L₀ t)
  have hnorm_le : ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ ^ 2 ≤
      (2 / m) * (f (nagFreeAdaptiveY f γ γL x₀ L₀ t) - f (minimizer f)) := by
    calc ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ ^ 2
      _ = (2 / m) * (m / 2 * ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ ^ 2) := by
          field_simp [hm_pos.ne']
      _ ≤ (2 / m) * (f (nagFreeAdaptiveY f γ γL x₀ L₀ t) - f (minimizer f)) :=
          mul_le_mul_of_nonneg_left hsc (div_nonneg zero_le_two hm_pos.le)
  have hmax_le : max L₀ L / m ≤ κBar := by
    dsimp [κBar]
    exact div_le_div_of_nonneg_right
      (max_le (le_max_left L₀ (2 * L)) ((by linarith only [hf.smooth_pos] : L ≤ 2 * L).trans
        (le_max_right L₀ (2 * L)))) hm_pos.le
  have hstep := hnorm_le.trans (mul_le_mul_of_nonneg_left hgc (div_nonneg zero_le_two hm_pos.le))
  have hrew : 2 / m * ((1 - 1 / κBar) ^ t * (8 * max L₀ L * κBar ^ 3 * ‖x₀ - minimizer f‖ ^ 2)) =
      16 * (max L₀ L / m) * κBar ^ 3 * (1 - 1 / κBar) ^ t * ‖x₀ - minimizer f‖ ^ 2 := by ring
  rw [hrew] at hstep
  have hmul := mul_le_mul_of_nonneg_right hmax_le
    (show 0 ≤ 16 * κBar ^ 3 * (1 - 1 / κBar) ^ t * ‖x₀ - minimizer f‖ ^ 2 by positivity)
  linarith only [hstep, hmul]

/-- Iterate-to-minimizer norm decay for `nagFreeAdaptiveX` at step `t + 1` (`\label{thm:gc}`
consequence used to confine iterates inside the local Hölder-Hessian neighborhood). -/
theorem norm_nagFreeAdaptiveX_sub_minimizer_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ γ γL : ℝ}
    (hmL₀ : m ≤ L₀) (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hγL1 : 1 < γL) (hγL2 : γL ≤ 2)
    (x₀ : E) (t : ℕ) :
    let κBar := max L₀ (2 * L) / m
    ‖nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
      12 * κBar ^ 2 * (Real.sqrt (1 - 1 / κBar)) ^ t * ‖x₀ - minimizer f‖ := by
  intro κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hL₀_pos : 0 < L₀ := hm_pos.trans_le hmL₀
  obtain ⟨htraj, _, _, _⟩ := hf.nagFreeAdaptive_properties hγ1 hγL1 x₀ hL₀_pos
  obtain ⟨_, _, _, _, _, _, _, hm_pos_t, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def _ _ _ _ _).mp htraj
  have hκBar_ge1 : 1 ≤ κBar := by
    dsimp [κBar]; rw [one_le_div hm_pos]; exact hmL₀.trans (le_max_left L₀ (2 * L))
  have hκBar_pos : 0 < κBar := zero_lt_one.trans_le hκBar_ge1
  set r := 1 - 1 / κBar
  have hr_nn : 0 ≤ r := by
    have h1 : 1 / κBar ≤ 1 := (div_le_one hκBar_pos).mpr hκBar_ge1
    linarith only [h1]
  have hr_le1 : r ≤ 1 := by linarith only [one_div_pos.mpr hκBar_pos]
  set β := nagFreeMomentum (nagFreeAdaptiveLCur f γ γL x₀ L₀ t)
    (nagFreeAdaptiveM f γ γL x₀ L₀ t)
  have hβ_nn : 0 ≤ β := nagFreeMomentum_nonneg (hm_le_L t)
  have hβ_lt : β < 1 := nagFreeMomentum_lt_one _ (hm_pos_t t)
  have htri : ‖nagFreeAdaptiveX f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
      2 * ‖nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f‖ +
        ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ := by
    rw [nagFreeAdaptiveX_succ,
      show nagFreeExtrapStep (nagFreeAdaptiveLCur f γ γL x₀ L₀ t)
          (nagFreeAdaptiveM f γ γL x₀ L₀ t) (nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1))
          (nagFreeAdaptiveY f γ γL x₀ L₀ t) - minimizer f =
        (1 + β) • (nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f) -
          β • (nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f) by
        rw [nagFreeExtrapStep_apply]; module]
    have h1 := norm_sub_le ((1 + β) • (nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f))
      (β • (nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hβ_nn]),
      Real.norm_of_nonneg hβ_nn] at h1
    have h2 : (1 + β) * ‖nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤
        2 * ‖nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hβ_lt]) (norm_nonneg _)
    have h3 : β * ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ ≤
        ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hβ_lt.le
    linarith only [h1, h2, h3]
  set B := 4 * κBar ^ 2 * (Real.sqrt r) ^ t * ‖x₀ - minimizer f‖
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = 16 * κBar ^ 4 * r ^ t * ‖x₀ - minimizer f‖ ^ 2 := by
    dsimp [B]
    rw [mul_pow, mul_pow, mul_pow, pow_right_comm (Real.sqrt r) t 2, Real.sq_sqrt hr_nn]; ring
  have hy_cur := norm_nagFreeAdaptiveY_sub_minimizer_sq_le hf hκ hmL₀ hγ1 hγ2 hγL1 hγL2 x₀ t
  have hy_next := norm_nagFreeAdaptiveY_sub_minimizer_sq_le hf hκ hmL₀ hγ1 hγ2 hγL1 hγL2 x₀ (t + 1)
  have hpow_le : r ^ (t + 1) ≤ r ^ t := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_nn t) hr_le1
  have hy_next_B : ‖nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f‖ ^ 2 ≤ B ^ 2 := by
    rw [hB_sq]
    exact hy_next.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (sq_nonneg _))
  have h1 : ‖nagFreeAdaptiveY f γ γL x₀ L₀ (t + 1) - minimizer f‖ ≤ B := by
    simpa only [abs_of_nonneg (norm_nonneg _)] using (abs_le_of_sq_le_sq' hy_next_B hB_nn).2
  have h2 : ‖nagFreeAdaptiveY f γ γL x₀ L₀ t - minimizer f‖ ≤ B := by
    simpa only [abs_of_nonneg (norm_nonneg _)] using (abs_le_of_sq_le_sq' (hB_sq ▸ hy_cur) hB_nn).2
  dsimp [B] at h1 h2
  linarith only [htri, h1, h2]

/-- All-iterate norm decay bound for `nagFreeAdaptiveX` for every `t : ℕ` including `t = 0`. -/
theorem norm_nagFreeAdaptiveX_sub_minimizer_le_all [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hκ : 2 ≤ L / m) {L₀ γ γL : ℝ}
    (hmL₀ : m ≤ L₀) (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) (hγL1 : 1 < γL) (hγL2 : γL ≤ 2)
    (x₀ : E) (t : ℕ) :
    let κBar := max L₀ (2 * L) / m
    ‖nagFreeAdaptiveX f γ γL x₀ L₀ t - minimizer f‖ ≤
      24 * κBar ^ 2 * (Real.sqrt (1 - 1 / κBar)) ^ t * ‖x₀ - minimizer f‖ := by
  intro κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hκBar_ge4 : 4 ≤ κBar := by
    dsimp [κBar]; rw [le_div_iff₀ hm_pos]
    have h2m_le_L : 2 * m ≤ L := by rwa [le_div_iff₀ hm_pos] at hκ
    exact (by linarith only [h2m_le_L] : 4 * m ≤ 2 * L).trans (le_max_right L₀ (2 * L))
  have hκBar_ge1 : 1 ≤ κBar := by linarith only [hκBar_ge4]
  cases t with
  | zero =>
    rw [nagFreeAdaptiveX_zero, pow_zero, mul_one]
    have h1 : 1 ≤ 24 * κBar ^ 2 := by nlinarith only [hκBar_ge1]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  | succ k =>
    have hbase := norm_nagFreeAdaptiveX_sub_minimizer_le hf hκ hmL₀ hγ1 hγ2 hγL1 hγL2 x₀ k
    dsimp only at hbase
    have hr_ge : (1 / 4 : ℝ) ≤ 1 - 1 / κBar := by
      have h1 : 1 / κBar ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hκBar_ge4
      linarith only [h1]
    have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / κBar) := by
      have h := Real.sqrt_le_sqrt hr_ge
      rwa [show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    have hpow : (Real.sqrt (1 - 1 / κBar)) ^ k ≤ 2 * (Real.sqrt (1 - 1 / κBar)) ^ (k + 1) := by
      rw [pow_succ]
      have h1 := mul_le_mul_of_nonneg_left hsq_ge
        (pow_nonneg (Real.sqrt_nonneg (1 - 1 / κBar)) k)
      linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 12 * κBar ^ 2 by positivity))
      (norm_nonneg (x₀ - minimizer f))
    dsimp only [κBar] at hmul ⊢
    linarith only [hbase, hmul]

end GlobalConvergenceMain

end

end Papers.arxiv_2506_13033
