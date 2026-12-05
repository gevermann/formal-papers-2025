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

public import Papers.arxiv_2506_13033.AdaptiveDefs
public import Papers.arxiv_2506_13033.GlobalConvergence

/-!
# Time-Varying Lyapunov Analysis (`m_t ≥ m`) and NAG Overestimate Convergence

Formalization of the `m_t ≥ m` regime (`\label{app:nag-free:gc:case1}` in
`appendices/app_global_convergence.tex`) and the fixed-step NAG corollary (`\label{cor:nag}` in
`sections/sec_convergence_guarantees.tex`) for `arXiv:2506.13033v3` time-varying smoothness
estimates `L_t = LSeq t` satisfying the backtracking decrease test `\eqref{ineq:sm-gc-NEST-dl}`.

## Main declarations

- `deltaGDt`, `deltaACCt`, `lyapWt`, `lyapUt`, `nagAlphaBarT`, `lyapVGDt`: time-varying rate
  increments, Lyapunov components `W_t`, `U_t`, complementary weight `\bar{\alpha}_{t-1}`, and
  combined `m_t ≥ m`-regime Lyapunov function `V^{\mathrm{GD}}_t`.
- `lyapW_ascent_of_le`, `descent_step_eq_minimizer_of_backtrack`: reusable Lyapunov ascent and
  degenerate-step helper lemmas shared with the `m_t < m` regime.
- `lyapWt_descent_gd`, `lyapWt_descent_nag_strong`, `lyapWt_descent_nag`, `lyapWt_ascent`:
  Lemmas `\label{lem:sm-gc-Lyap1-descent-GD}`, and
  `\label{lem:sm-gc-Lyap1-ascent}`.
- `lyapUt_descent`, `lyapUt_ascent`: Lemmas `\label{lem:sm-gc-Lyap2-descent}` and
  `\label{lem:sm-gc-Lyap2-ascent}`.
- `nagAlphaBarT_antitone`, `lyapVGDt_nonneg_and_antitone`, `lyapVGDt_descent`, `lyapVGDt_ascent`:
  Lemmas `\label{lem:sm-gc-bar-alpha}`, and
  `\label{lem:sm-gc-Lyapgd-main-ascent}`.
- `lyapVGDt_le_initial_mul`, `lyapVGDt_zero_le`, `lyapVGDt_main`, `lyapVGDt_main_of_le`:
  Theorem `\label{thm:sm-gc-Lyapgd-main}` and its uniform-upper-bound form.
- `nag_global_convergence`, `nag_global_convergence_all`: fixed-step NAG corollary.
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace BigOperators

/-! ### Time-Varying GD-Regime (`m_t ≥ m`) Lyapunov Definitions -/

section Definitions

/-- Time-indexed GD rate increment `\delta^{\mathrm{GD}}_t = \delta(L_{t-1} / m)` for `t ≥ 1`
(and `\delta(L_0 / m)` at `t = 0`), matching `\eqref{def:sm-gc-deltas-k}`. -/
def deltaGDt (LSeq : ℕ → ℝ) (m : ℝ) (t : ℕ) : ℝ :=
  rateIncr ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m)

theorem deltaGDt_def (LSeq : ℕ → ℝ) (m : ℝ) (t : ℕ) :
    deltaGDt LSeq m t = rateIncr ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m) := by rfl

@[simp]
theorem deltaGDt_zero (LSeq : ℕ → ℝ) (m : ℝ) :
    deltaGDt LSeq m 0 = rateIncr (LSeq 0 / m) := by rw [deltaGDt_def]; simp only [↓reduceIte]

@[simp]
theorem deltaGDt_succ (LSeq : ℕ → ℝ) (m : ℝ) (t : ℕ) :
    deltaGDt LSeq m (t + 1) = rateIncr (LSeq t / m) := by
  rw [deltaGDt_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Time-indexed accelerated rate increment `\delta^{\mathrm{ACC}}_t = \delta(\sqrt{L_{t-1} / m})`
for `t ≥ 1` (and `\delta(\sqrt{L_0 / m})` at `t = 0`), matching `\eqref{def:sm-gc-deltas-k}`. -/
def deltaACCt (LSeq : ℕ → ℝ) (m : ℝ) (t : ℕ) : ℝ :=
  rateIncr (Real.sqrt ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m))

theorem deltaACCt_def (LSeq : ℕ → ℝ) (m : ℝ) (t : ℕ) :
    deltaACCt LSeq m t = rateIncr (Real.sqrt ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m)) := by
  rfl

@[simp]
theorem deltaACCt_zero (LSeq : ℕ → ℝ) (m : ℝ) :
    deltaACCt LSeq m 0 = rateIncr (Real.sqrt (LSeq 0 / m)) := by
  rw [deltaACCt_def]; simp only [↓reduceIte]

@[simp]
theorem deltaACCt_succ (LSeq : ℕ → ℝ) (m : ℝ) (t : ℕ) :
    deltaACCt LSeq m (t + 1) = rateIncr (Real.sqrt (LSeq t / m)) := by
  rw [deltaACCt_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Time-varying common GD/NAG Lyapunov function `W_t` (`\eqref{def:sm-gc-Lyap1}`):
uses `p_{t-1} = L_{t-1} / m` for `t ≥ 1` and `p_0 = L_0 / m` for `t = 0`. -/
def lyapWt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq : ℕ → ℝ) (t : ℕ) (s : E × E) : ℝ :=
  lyapW f m ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m) s

theorem lyapWt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapWt f m LSeq t s = lyapW f m ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m) s := by rfl

@[simp]
theorem lyapWt_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq : ℕ → ℝ) (s : E × E) :
    lyapWt f m LSeq 0 s = lyapW f m (LSeq 0 / m) s := by rw [lyapWt_def]; simp only [↓reduceIte]

@[simp]
theorem lyapWt_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapWt f m LSeq (t + 1) s = lyapW f m (LSeq t / m) s := by
  rw [lyapWt_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Time-varying auxiliary Lyapunov term `U_t` (`\eqref{def:sm-gc-Lyap2}`):
uses `L_{t-1}` for `t ≥ 1` and `L_0` for `t = 0`. -/
def lyapUt {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LSeq : ℕ → ℝ) (t : ℕ) (s : E × E) : ℝ :=
  lyapU f (if t = 0 then LSeq 0 else LSeq (t - 1)) s

theorem lyapUt_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LSeq : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapUt f LSeq t s = lyapU f (if t = 0 then LSeq 0 else LSeq (t - 1)) s := by rfl

@[simp]
theorem lyapUt_zero {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LSeq : ℕ → ℝ) (s : E × E) :
    lyapUt f LSeq 0 s = lyapU f (LSeq 0) s := by rw [lyapUt_def]; simp only [↓reduceIte]

@[simp]
theorem lyapUt_succ {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LSeq : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapUt f LSeq (t + 1) s = lyapU f (LSeq t) s := by
  rw [lyapUt_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Time-varying complementary convex-combination weight `\bar{\alpha}_{t-1}`
(`\eqref{def:sm-gc-Lyapgd}`): equal to `1 - \alpha(L_0, m, m_0)` at `t = 0` and
`1 - \alpha(L_{t-1}, m, m_{t-1})` for `t ≥ 1`. -/
def nagAlphaBarT (LSeq : ℕ → ℝ) (m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - nagAlpha (if t = 0 then LSeq 0 else LSeq (t - 1)) m (if t = 0 then mEst 0 else mEst (t - 1))

theorem nagAlphaBarT_def (LSeq : ℕ → ℝ) (m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) :
    nagAlphaBarT LSeq m mEst t =
      1 - nagAlpha (if t = 0 then LSeq 0 else LSeq (t - 1)) m
        (if t = 0 then mEst 0 else mEst (t - 1)) := by
  rfl

@[simp]
theorem nagAlphaBarT_zero (LSeq : ℕ → ℝ) (m : ℝ) (mEst : ℕ → ℝ) :
    nagAlphaBarT LSeq m mEst 0 = 1 - nagAlpha (LSeq 0) m (mEst 0) := by
  rw [nagAlphaBarT_def]; simp only [↓reduceIte]

@[simp]
theorem nagAlphaBarT_succ (LSeq : ℕ → ℝ) (m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) :
    nagAlphaBarT LSeq m mEst (t + 1) = 1 - nagAlpha (LSeq t) m (mEst t) := by
  rw [nagAlphaBarT_def]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

/-- Time-varying GD-regime (`m_t ≥ m`) Lyapunov function `V^{\mathrm{GD}}_t`
(`\eqref{def:sm-gc-Lyapgd}`): `W_t(s) + (\bar{\alpha}_{t-1} / \sqrt{p_{t-1}}) U_t(s)`. -/
def lyapVGDt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq mEst : ℕ → ℝ) (t : ℕ) (s : E × E) : ℝ :=
  lyapWt f m LSeq t s +
    nagAlphaBarT LSeq m mEst t / Real.sqrt ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m) *
      lyapUt f LSeq t s

theorem lyapVGDt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVGDt f m LSeq mEst t s =
      lyapWt f m LSeq t s +
        nagAlphaBarT LSeq m mEst t / Real.sqrt ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m) *
          lyapUt f LSeq t s := by
  rfl

@[simp]
theorem lyapVGDt_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq mEst : ℕ → ℝ) (s : E × E) :
    lyapVGDt f m LSeq mEst 0 s =
      lyapW f m (LSeq 0 / m) s +
        (1 - nagAlpha (LSeq 0) m (mEst 0)) / Real.sqrt (LSeq 0 / m) * lyapU f (LSeq 0) s := by
  rw [lyapVGDt_def]; simp only [lyapWt_zero, nagAlphaBarT_zero, ↓reduceIte, lyapUt_zero]

@[simp]
theorem lyapVGDt_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m : ℝ) (LSeq mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVGDt f m LSeq mEst (t + 1) s =
      lyapW f m (LSeq t / m) s +
        (1 - nagAlpha (LSeq t) m (mEst t)) / Real.sqrt (LSeq t / m) * lyapU f (LSeq t) s := by
  rw [lyapVGDt_def]
  simp only [lyapWt_succ, nagAlphaBarT_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    lyapUt_succ]

end Definitions

/-! ### Shared Algebraic and Backtracking Helpers -/

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lyapW_nonneg_aux [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {m' : ℝ} (hm' : 0 ≤ m') (κ : ℝ) (s : E × E) :
    0 ≤ lyapW f m' κ s := by
  rw [lyapW_def]
  exact add_nonneg (hf.sub_minimizer_nonneg s.2)
    (mul_nonneg (div_nonneg hm' zero_le_two) (sq_nonneg _))

private theorem lyapU_nonneg_aux [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {L' : ℝ} (hL' : 0 ≤ L') (s : E × E) :
    0 ≤ lyapU f L' s := by
  rw [lyapU_def]
  exact add_nonneg (hf.sub_minimizer_nonneg s.2)
    (mul_nonneg (div_nonneg hL' zero_le_two) (sq_nonneg _))

private theorem nagFreeMomentum_pos_aux {L' m : ℝ} (hm : 0 < m) (hgt : m < L') :
    0 < nagFreeMomentum L' m := by
  rw [nagFreeMomentum_def]
  exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hgt))
    (add_pos (Real.sqrt_pos.mpr (hm.trans hgt)) (Real.sqrt_pos.mpr hm))

private theorem nagAlpha_mem_Icc_aux {L' m mt : ℝ} (hm : 0 < m) (hgt : m < L')
    (hm_le : m ≤ mt) (hmt_le : mt ≤ L') : nagAlpha L' m mt ∈ Icc (0 : ℝ) 1 := by
  rw [nagAlpha_of_ne (ne_of_gt hgt)]
  have hθ_pos := nagFreeMomentum_pos_aux hm hgt
  refine ⟨div_nonneg (nagFreeMomentum_nonneg hmt_le) hθ_pos.le, ?_⟩
  rw [div_le_one hθ_pos, nagFreeMomentum_def, nagFreeMomentum_def]
  have hd1 : 0 < Real.sqrt L' + Real.sqrt mt :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (hm.trans_le hm_le))
  have hd2 : 0 < Real.sqrt L' + Real.sqrt m :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hm)
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith only [Real.sqrt_nonneg L', Real.sqrt_le_sqrt hm_le]

private theorem rateIncr_pos_aux {z : ℝ} (hz : 1 < z) : 0 < rateIncr z := by
  rw [rateIncr_apply]; exact one_div_pos.mpr (sub_pos.mpr hz)

private theorem gdRate_nonneg_aux {z : ℝ} (hz : 1 ≤ z) : 0 ≤ gdRate z := by
  rw [gdRate_apply]; exact div_nonneg (sub_nonneg.mpr hz) (zero_lt_one.trans_le hz).le

private theorem gdRate_le_of_le_aux {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    gdRate a ≤ gdRate b := by
  rw [gdRate_apply, gdRate_apply,
    div_le_div_iff₀ (zero_lt_one.trans_le ha) (zero_lt_one.trans_le (ha.trans hab))]
  nlinarith only [ha, hab]

/-- If a backtracking descent step at smoothness estimate `m` satisfies sufficient decrease for an
`m`-strongly convex function `f`, then the descent step lands directly at `minimizer f`. -/
theorem descent_step_eq_minimizer_of_backtrack [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x : E} (hdec : satisfiesBacktrackDecrease f x m) :
    nagFreeDescentStep f m x = minimizer f := by
  set yNext := nagFreeDescentStep f m x
  set xStar := minimizer f
  have hm_pos : 0 < m := hf.strong_pos
  rw [satisfiesBacktrackDecrease_def] at hdec
  have hsc : f x - f xStar ≤ ⟪∇ f x, x - xStar⟫_ℝ - m / 2 * ‖x - xStar‖ ^ 2 := by
    have h := hf.strong_le x xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at h
    linarith only [h]
  have hyn_sq : m / 2 * ‖yNext - xStar‖ ^ 2 =
      m / 2 * ‖x - xStar‖ ^ 2 - ⟪∇ f x, x - xStar⟫_ℝ + 1 / (2 * m) * ‖∇ f x‖ ^ 2 := by
    have hz : yNext - xStar = (x - xStar) - m⁻¹ • ∇ f x := by
      dsimp [yNext]; rw [nagFreeDescentStep_apply]; abel
    rw [hz, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      inner_smul_right, real_inner_comm (x - xStar) (∇ f x)]
    field_simp [hm_pos.ne']
  have hf_nn : 0 ≤ f yNext - f xStar := hf.sub_minimizer_nonneg yNext
  have hnorm_le : m / 2 * ‖yNext - xStar‖ ^ 2 ≤ 0 := by linarith only [hdec, hsc, hyn_sq, hf_nn]
  have hsq0 : ‖yNext - xStar‖ ^ 2 ≤ 0 := by
    nlinarith only [hm_pos, hnorm_le, sq_nonneg ‖yNext - xStar‖]
  have hnorm0 : ‖yNext - xStar‖ = 0 :=
    le_antisymm (by nlinarith only [hsq0, norm_nonneg (yNext - xStar)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Unified parameter-change ascent inequality for `lyapW`, covering both
`\label{lem:sm-gc-Lyap1-ascent}` (`m₁ = m₂ = m`) and `\label{lem:sm-gc-Lyapacc-ascent}`
(`m₂ ≤ m₁`, `m₂ ≤ m`, `q₁ ≤ q₂`). -/
theorem lyapW_ascent_of_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {m₁ m₂ q₁ q₂ : ℝ}
    (hm₂_pos : 0 < m₂) (hm_le : m₂ ≤ m₁) (hm₂_le_m : m₂ ≤ m)
    (hq₁_pos : 0 < q₁) (hq_le : q₁ ≤ q₂) (s : E × E) :
    lyapW f m₂ q₂ s ≤ (q₂ / q₁) ^ 2 * lyapW f m₁ q₁ s := by
  have hm₁_pos : 0 < m₁ := hm₂_pos.trans_le hm_le
  have hq₂_pos : 0 < q₂ := hq₁_pos.trans_le hq_le
  set s₁ := Real.sqrt q₁
  set s₂ := Real.sqrt q₂
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hq₁_pos
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hq₂_pos
  have hs_le : s₁ ≤ s₂ := Real.sqrt_le_sqrt hq_le
  have hs₁_sq : s₁ ^ 2 = q₁ := Real.sq_sqrt hq₁_pos.le
  have hs₂_sq : s₂ ^ 2 = q₂ := Real.sq_sqrt hq₂_pos.le
  set r := s₂ / s₁
  have hr_ge1 : 1 ≤ r := (one_le_div hs₁_pos).mpr hs_le
  have hr_sq : r ^ 2 = q₂ / q₁ := by dsimp [r]; rw [div_pow, hs₂_sq, hs₁_sq]
  have hr4_eq : r ^ 4 = (q₂ / q₁) ^ 2 := by rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr_sq]
  have hrs₁ : r * s₁ = s₂ := div_mul_cancel₀ s₂ hs₁_pos.ne'
  set u := s.1 - minimizer f
  set d := s.1 - s.2
  set z₁ := u + s₁ • d
  set z₂ := u + s₂ • d
  set F := f s.2 - f (minimizer f)
  have hF_nn : 0 ≤ F := hf.sub_minimizer_nonneg s.2
  have hV₁_eq : lyapW f m₁ q₁ s = F + m₁ / 2 * ‖z₁‖ ^ 2 := by
    rw [lyapW_def]; dsimp [F, z₁, u, d, s₁]
    rw [show s.1 + Real.sqrt q₁ • (s.1 - s.2) - minimizer f =
      s.1 - minimizer f + Real.sqrt q₁ • (s.1 - s.2) by abel]
  have hV₂_eq : lyapW f m₂ q₂ s = F + m₂ / 2 * ‖z₂‖ ^ 2 := by
    rw [lyapW_def]; dsimp [F, z₂, u, d, s₂]
    rw [show s.1 + Real.sqrt q₂ • (s.1 - s.2) - minimizer f =
      s.1 - minimizer f + Real.sqrt q₂ • (s.1 - s.2) by abel]
  rw [hV₁_eq, hV₂_eq, ← hr4_eq]
  have hr4_ge1 : 1 ≤ r ^ 4 := one_le_pow₀ hr_ge1
  by_cases hin : 0 ≤ ⟪u, d⟫_ℝ
  · have hz₁_sq : ‖z₁‖ ^ 2 = ‖u‖ ^ 2 + 2 * s₁ * ⟪u, d⟫_ℝ + s₁ ^ 2 * ‖d‖ ^ 2 := by
      dsimp [z₁]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs₁_pos.le, mul_pow,
        inner_smul_right]; ring
    have hz₂_sq : ‖z₂‖ ^ 2 = ‖u‖ ^ 2 + 2 * s₂ * ⟪u, d⟫_ℝ + s₂ ^ 2 * ‖d‖ ^ 2 := by
      dsimp [z₂]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs₂_pos.le, mul_pow,
        inner_smul_right]; ring
    have hz_le : ‖z₂‖ ^ 2 ≤ r ^ 2 * ‖z₁‖ ^ 2 := by
      rw [hz₂_sq, hz₁_sq]
      have h1 : ‖u‖ ^ 2 ≤ r ^ 2 * ‖u‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hr_ge1)
      have h2 : 2 * s₂ * ⟪u, d⟫_ℝ ≤ r ^ 2 * (2 * s₁ * ⟪u, d⟫_ℝ) := by
        have hcoef : s₂ ≤ r ^ 2 * s₁ := by
          have : 0 ≤ r * (r - 1) * s₁ :=
            mul_nonneg (mul_nonneg (by linarith only [hr_ge1]) (sub_nonneg.mpr hr_ge1)) hs₁_pos.le
          linarith only [this, hrs₁]
        nlinarith only [hcoef, hin]
      have h3 : s₂ ^ 2 * ‖d‖ ^ 2 = r ^ 2 * (s₁ ^ 2 * ‖d‖ ^ 2) := by
        rw [← hrs₁]; ring
      linarith only [h1, h2, h3]
    have hz_le4 : ‖z₂‖ ^ 2 ≤ r ^ 4 * ‖z₁‖ ^ 2 :=
      hz_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_ge1 (by decide)) (sq_nonneg _))
    have hF_le : F ≤ r ^ 4 * F := le_mul_of_one_le_left hF_nn hr4_ge1
    have hm_mul : m₂ / 2 * ‖z₂‖ ^ 2 ≤ r ^ 4 * (m₁ / 2 * ‖z₁‖ ^ 2) := by
      have ha : m₂ / 2 * ‖z₂‖ ^ 2 ≤ m₂ / 2 * (r ^ 4 * ‖z₁‖ ^ 2) := by gcongr
      have hb : m₂ / 2 * (r ^ 4 * ‖z₁‖ ^ 2) ≤ m₁ / 2 * (r ^ 4 * ‖z₁‖ ^ 2) := by gcongr
      linarith only [ha, hb]
    linarith only [hF_le, hm_mul]
  · push Not at hin
    have hz₂_rew : z₂ = r • z₁ - (r - 1) • u := by
      dsimp [z₁, z₂]; rw [smul_add, smul_smul, hrs₁]; module
    have hcs : -2 * r * ⟪z₁, u⟫_ℝ ≤ r ^ 2 * ‖z₁‖ ^ 2 + ‖u‖ ^ 2 := by
      have hnn : 0 ≤ ‖r • z₁ + u‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by linarith only [hr_ge1]), mul_pow,
        inner_smul_left] at hnn
      simp only [conj_trivial] at hnn
      linarith only [hnn]
    have hz₂_bound : ‖z₂‖ ^ 2 ≤ r ^ 3 * ‖z₁‖ ^ 2 + (r ^ 2 - r) * ‖u‖ ^ 2 := by
      rw [hz₂_rew, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by linarith only [hr_ge1]),
        Real.norm_of_nonneg (sub_nonneg.mpr hr_ge1), mul_pow, mul_pow,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have hmul := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hr_ge1)
      linarith only [hmul]
    have hz₂_bound4 : ‖z₂‖ ^ 2 ≤ r ^ 4 * ‖z₁‖ ^ 2 + (r ^ 4 - 1) * ‖u‖ ^ 2 := by
      have h1 : r ^ 3 ≤ r ^ 4 := by
        have h : 0 ≤ r ^ 3 * (r - 1) := mul_nonneg (pow_nonneg (by linarith only [hr_ge1]) 3)
          (sub_nonneg.mpr hr_ge1)
        linarith only [h]
      have h2 : r ^ 2 - r ≤ r ^ 4 - 1 := by
        have h : 0 ≤ (r - 1) * (r ^ 3 + r ^ 2 + 1) :=
          mul_nonneg (sub_nonneg.mpr hr_ge1) (by positivity)
        linarith only [h]
      have ha := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z₁‖)
      have hb := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖u‖)
      linarith only [hz₂_bound, ha, hb]
    have hu_le_y : ‖u‖ ^ 2 ≤ ‖s.2 - minimizer f‖ ^ 2 := by
      have hrew : s.2 - minimizer f = u - d := by dsimp [u, d]; abel
      have hsub := norm_sub_sq_real u d
      rw [hrew]; linarith only [hsub, hin, sq_nonneg ‖d‖]
    have hm_u : m₂ / 2 * ‖u‖ ^ 2 ≤ F := by
      have h1a : m₂ / 2 * ‖u‖ ^ 2 ≤ m₂ / 2 * ‖s.2 - minimizer f‖ ^ 2 := by gcongr
      have h1b : m₂ / 2 * ‖s.2 - minimizer f‖ ^ 2 ≤ m / 2 * ‖s.2 - minimizer f‖ ^ 2 := by gcongr
      have h2 := hf.half_mul_norm_sub_minimizer_sq_le s.2
      linarith only [h1a, h1b, h2]
    have hmul_z := mul_le_mul_of_nonneg_left hz₂_bound4 (div_nonneg hm₂_pos.le zero_le_two)
    have hmul_u := mul_le_mul_of_nonneg_left hm_u (sub_nonneg.mpr hr4_ge1)
    have hm12 : m₂ / 2 * (r ^ 4 * ‖z₁‖ ^ 2) ≤ m₁ / 2 * (r ^ 4 * ‖z₁‖ ^ 2) := by gcongr
    linarith only [hmul_z, hmul_u, hm12]

end SharedHelpers

/-! ### Time-Varying Descent and Ascent Lemmas (`m_t ≥ m`) -/

section Case1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem backtrack_step_func_and_sq_bounds [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {Lt : ℝ} (hgt : m < Lt) (x : E)
    (hdec : satisfiesBacktrackDecrease f x Lt) :
    (f (nagFreeDescentStep f Lt x) - f x ≤ -(1 / (2 * Lt)) * ‖∇ f x‖ ^ 2) ∧
      (f x - f (minimizer f) ≤ ⟪∇ f x, x - minimizer f⟫_ℝ - m / 2 * ‖x - minimizer f‖ ^ 2) ∧
      (‖nagFreeDescentStep f Lt x - minimizer f‖ ^ 2 =
        ‖x - minimizer f‖ ^ 2 - 2 / Lt * ⟪∇ f x, x - minimizer f⟫_ℝ +
          Lt⁻¹ ^ 2 * ‖∇ f x‖ ^ 2) := by
  have hLt_pos : 0 < Lt := hf.strong_pos.trans hgt
  refine ⟨by rwa [satisfiesBacktrackDecrease_def] at hdec, ?_, ?_⟩
  · have h := hf.strong_le x (minimizer f)
    rw [show minimizer f - x = -(x - minimizer f) by abel, inner_neg_right, norm_neg] at h
    linarith only [h]
  · have hz : nagFreeDescentStep f Lt x - minimizer f = (x - minimizer f) - Lt⁻¹ • ∇ f x := by
      rw [nagFreeDescentStep_apply]; abel
    rw [hz, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLt_pos.le),
      inner_smul_right, real_inner_comm (x - minimizer f) (∇ f x)]
    ring

/-- Lemma `\label{lem:sm-gc-Lyap1-descent-GD}`: gradient-descent Lyapunov decrease for `lyapWt`
requiring only `satisfiesBacktrackDecrease f x (LSeq t)`. -/
theorem lyapWt_descent_gd [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LSeq : ℕ → ℝ) (t : ℕ) (hgt : m < LSeq t) (x : E)
    (hdec : satisfiesBacktrackDecrease f x (LSeq t)) :
    (1 + deltaGDt LSeq m (t + 1)) *
        lyapWt f m LSeq (t + 1)
          (nagFreeDescentStep f (LSeq t) x, nagFreeDescentStep f (LSeq t) x) -
        lyapWt f m LSeq t (x, x) ≤ -(1 / (2 * LSeq t)) * ‖∇ f x‖ ^ 2 := by
  set Lt := LSeq t
  set yNext := nagFreeDescentStep f Lt x
  set xStar := minimizer f
  set p := Lt / m
  set δ := rateIncr p
  have hm_pos : 0 < m := hf.strong_pos
  have hLt_pos : 0 < Lt := hm_pos.trans hgt
  have hp_gt : 1 < p := (one_lt_div hm_pos).mpr hgt
  have hδ_pos : 0 < δ := rateIncr_pos_aux hp_gt
  obtain ⟨hdl, hsc, hyn_sq⟩ := backtrack_step_func_and_sq_bounds hf hgt x hdec
  have hf_bound : (1 + δ) * (f yNext - f xStar) - (f x - f xStar) ≤
      -((1 + δ) / (2 * Lt)) * ‖∇ f x‖ ^ 2 +
        δ * ⟪∇ f x, x - xStar⟫_ℝ - δ * (m / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdl (by linarith only [hδ_pos] : 0 ≤ 1 + δ)
    have h2 := mul_le_mul_of_nonneg_left hsc hδ_pos.le
    have h3 : (1 + δ) * (-(1 / (2 * Lt)) * ‖∇ f x‖ ^ 2) = -((1 + δ) / (2 * Lt)) * ‖∇ f x‖ ^ 2 := by
      ring
    linarith only [h1, h2, h3]
  have h1δ_mul : (1 + δ) * (1 - 1 / p) = 1 := by
    rw [show δ = rateIncr p from rfl, rateIncr_apply]
    field_simp [show p - 1 ≠ 0 by linarith only [hp_gt], show p ≠ 0 by linarith only [hp_gt]]; ring
  have h1δ_div : (1 + δ) / p = δ := by
    rw [show δ = rateIncr p from rfl, rateIncr_apply]
    field_simp [show p - 1 ≠ 0 by linarith only [hp_gt], show p ≠ 0 by linarith only [hp_gt]]; ring
  have hcoeff_g : -((1 + δ) / (2 * Lt)) + (1 + δ) * (m / 2) * Lt⁻¹ ^ 2 = -(1 / (2 * Lt)) := by
    have h1 : -((1 + δ) / (2 * Lt)) + (1 + δ) * (m / 2) * Lt⁻¹ ^ 2 =
        -((1 + δ) * (1 - 1 / p)) / (2 * Lt) := by
      dsimp [p]; field_simp [hLt_pos.ne', hm_pos.ne']; ring
    rw [h1, h1δ_mul]; ring
  have hcoeff_in : δ - (1 + δ) * (m / 2) * (2 / Lt) = 0 := by
    have h1 : δ - (1 + δ) * (m / 2) * (2 / Lt) = δ - (1 + δ) / p := by
      dsimp [p]; field_simp [hLt_pos.ne', hm_pos.ne']
    rw [h1, h1δ_div]; ring
  rw [deltaGDt_succ, lyapWt_succ, lyapWt_def, lyapW_apply, lyapW_apply]
  simp only [sub_self, smul_zero, add_zero]
  change (1 + δ) * (f yNext - f xStar + m / 2 * ‖yNext - xStar‖ ^ 2) -
    (f x - f xStar + m / 2 * ‖x - xStar‖ ^ 2) ≤ -(1 / (2 * Lt)) * ‖∇ f x‖ ^ 2
  rw [hyn_sq]
  linear_combination hf_bound + ‖∇ f x‖ ^ 2 * hcoeff_g + ⟪∇ f x, x - xStar⟫_ℝ * hcoeff_in

/-- Stronger form of Lemma `\label{lem:sm-gc-Lyap1-descent-N}` with time-varying `L_t` satisfying
`satisfiesBacktrackDecrease f x (LSeq t)`. -/
theorem lyapWt_descent_nag_strong [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LSeq : ℕ → ℝ) (t : ℕ) (hgt : m < LSeq t) (x y : E)
    (hdec : satisfiesBacktrackDecrease f x (LSeq t)) :
    (1 + deltaACCt LSeq m (t + 1)) *
        lyapWt f m LSeq (t + 1)
          (nagFreeExtrapStep (LSeq t) m (nagFreeDescentStep f (LSeq t) x) y,
            nagFreeDescentStep f (LSeq t) x) -
        lyapWt f m LSeq (t + 1) (x, y) ≤ -(m / 2) * Real.sqrt (LSeq t / m) * ‖x - y‖ ^ 2 := by
  set Lt := LSeq t
  set yNext := nagFreeDescentStep f Lt x
  set xNext := nagFreeExtrapStep Lt m yNext y
  set xStar := minimizer f
  set p := Lt / m
  set s := Real.sqrt p
  set δ := rateIncr s
  have hm_pos : 0 < m := hf.strong_pos
  have hLt_pos : 0 < Lt := hm_pos.trans hgt
  have hp_pos : 0 < p := div_pos hLt_pos hm_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hm_pos).mpr hgt)
  have hs_sq : s ^ 2 = p := Real.sq_sqrt hp_pos.le
  have hδ_pos : 0 < δ := rateIncr_pos_aux hs_gt
  obtain ⟨hdl, hsc, _⟩ := backtrack_step_func_and_sq_bounds hf hgt x hdec
  have hcvx : f x - f y ≤ ⟪∇ f x, x - y⟫_ℝ := by
    have h := hf.convex_tangent_le x y
    rw [show y - x = -(x - y) by abel, inner_neg_right] at h; linarith only [h]
  have hf_bound : (1 + δ) * (f yNext - f xStar) - (f y - f xStar) ≤
      -((1 + δ) / (2 * Lt)) * ‖∇ f x‖ ^ 2 + ⟪∇ f x, x - y⟫_ℝ +
        δ * ⟪∇ f x, x - xStar⟫_ℝ - δ * (m / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdl (by linarith only [hδ_pos] : 0 ≤ 1 + δ)
    have h3 := mul_le_mul_of_nonneg_left hsc hδ_pos.le
    have h4 : (1 + δ) * (-(1 / (2 * Lt)) * ‖∇ f x‖ ^ 2) = -((1 + δ) / (2 * Lt)) * ‖∇ f x‖ ^ 2 := by
      ring
    linarith only [h1, h3, h4, hcvx]
  set θ := nagFreeMomentum Lt m
  have hθ1 : θ * (1 + s) = s - 1 := by
    rw [show θ = nagFreeMomentum Lt m from rfl, nagFreeMomentum_eq_div_cond hLt_pos.le hm_pos]
    field_simp [show s + 1 ≠ 0 by linarith only [hs_pos]]; ring
  have hz_next : xNext + s • (xNext - yNext) - xStar =
      -(s / Lt) • ∇ f x + (s - 1) • (x - y) + (x - xStar) := by
    have hxNext : xNext = yNext + θ • (yNext - y) := nagFreeExtrapStep_apply Lt m yNext y
    have hyNext : yNext = x - Lt⁻¹ • ∇ f x := nagFreeDescentStep_apply f Lt x
    have h1 : xNext + s • (xNext - yNext) - xStar =
        (yNext - xStar) + (θ * (1 + s)) • (yNext - y) := by rw [hxNext]; module
    rw [h1, hθ1, hyNext, show -(s / Lt) = -(1 + (s - 1)) * Lt⁻¹ by ring]; module
  set g := ∇ f x
  set u := x - y
  set v := x - xStar
  have hz_next_sq : ‖xNext + s • (xNext - yNext) - xStar‖ ^ 2 =
      (s / Lt) ^ 2 * ‖g‖ ^ 2 - 2 * (s / Lt) * (s - 1) * ⟪g, u⟫_ℝ -
        2 * (s / Lt) * ⟪g, v⟫_ℝ + (s - 1) ^ 2 * ‖u‖ ^ 2 + 2 * (s - 1) * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [hz_next, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_neg,
      Real.norm_of_nonneg (div_pos hs_pos hLt_pos).le,
      Real.norm_of_nonneg (by linarith only [hs_gt] : 0 ≤ s - 1), mul_pow, mul_pow, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hz_cur_sq : ‖x + s • u - xStar‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * ⟪u, v⟫_ℝ + s ^ 2 * ‖u‖ ^ 2 := by
    rw [show x + s • u - xStar = v + s • u by dsimp [v]; abel, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, real_inner_comm v u]; ring
  have h1δ_s1 : (1 + δ) * (s - 1) = s := by
    rw [show δ = rateIncr s from rfl, rateIncr_apply]
    field_simp [show s - 1 ≠ 0 by linarith only [hs_gt]]; ring
  have h1δ_s : 1 + δ = s / (s - 1) := by
    rw [show δ = rateIncr s from rfl, rateIncr_apply]
    field_simp [show s - 1 ≠ 0 by linarith only [hs_gt]]; ring
  have hm_eq : m = Lt / s ^ 2 := by rw [hs_sq]; dsimp [p]; field_simp [hm_pos.ne']
  have h_g_sq : (1 + δ) * (m / 2) * (s / Lt) ^ 2 = (1 + δ) / (2 * Lt) := by
    rw [hm_eq]; field_simp [hs_pos.ne', hLt_pos.ne']
  have h_gu : (1 + δ) * (m / 2) * (2 * (s / Lt) * (s - 1)) = 1 := by
    rw [hm_eq, show (1 + δ) * (Lt / s ^ 2 / 2) * (2 * (s / Lt) * (s - 1)) =
      ((1 + δ) * (s - 1)) * (Lt / s ^ 2 * (s / Lt)) by ring, h1δ_s1]
    field_simp [hs_pos.ne', hLt_pos.ne']
  have h_gv : (1 + δ) * (m / 2) * (2 * (s / Lt)) = δ := by
    rw [hm_eq, h1δ_s]; dsimp [δ]; rw [rateIncr_apply]
    field_simp [hs_pos.ne', hLt_pos.ne', show s - 1 ≠ 0 by linarith only [hs_gt]]
  have h_u_sq : (1 + δ) * (s - 1) ^ 2 - s ^ 2 = -s := by nlinarith only [h1δ_s1]
  have h_uv : (1 + δ) * (2 * (s - 1)) - 2 * s = 0 := by linarith only [h1δ_s1]
  rw [deltaACCt_succ, lyapWt_succ, lyapWt_succ, lyapW_apply, lyapW_apply]
  change (1 + δ) * (f yNext - f xStar + m / 2 * ‖xNext + s • (xNext - yNext) - xStar‖ ^ 2) -
      (f y - f xStar + m / 2 * ‖x + s • u - xStar‖ ^ 2) ≤ -(m / 2) * s * ‖u‖ ^ 2
  rw [hz_next_sq, hz_cur_sq]
  linear_combination hf_bound + ‖g‖ ^ 2 * h_g_sq - ⟪g, u⟫_ℝ * h_gu - ⟪g, v⟫_ℝ * h_gv +
    (m / 2 * ‖u‖ ^ 2) * h_u_sq + (m / 2 * ⟪u, v⟫_ℝ) * h_uv

/-- Lemma `\label{lem:sm-gc-Lyap1-descent-N}`: Nesterov Lyapunov decrease for `lyapWt`. -/
theorem lyapWt_descent_nag [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LSeq : ℕ → ℝ) (t : ℕ) (hgt : m < LSeq t) (x y : E)
    (hdec : satisfiesBacktrackDecrease f x (LSeq t)) :
    (1 + deltaACCt LSeq m (t + 1)) *
        lyapWt f m LSeq (t + 1)
          (nagFreeExtrapStep (LSeq t) m (nagFreeDescentStep f (LSeq t) x) y,
            nagFreeDescentStep f (LSeq t) x) -
        lyapWt f m LSeq (t + 1) (x, y) ≤ 0 := by
  have hm : 0 ≤ m := hf.strong_pos.le
  linarith only [lyapWt_descent_nag_strong hf LSeq t hgt x y hdec,
    show 0 ≤ m / 2 * Real.sqrt (LSeq t / m) * ‖x - y‖ ^ 2 by positivity]

/-- Lemma `\label{lem:sm-gc-Lyap1-ascent}`: parameter-increase ascent bound for `lyapWt`. -/
theorem lyapWt_ascent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hL_prev_pos : 0 < LSeq (t - 1)) (hL_mono : LSeq (t - 1) ≤ LSeq t) (s : E × E) :
    lyapWt f m LSeq (t + 1) s ≤
      (LSeq t / m) ^ 2 / (LSeq (t - 1) / m) ^ 2 * lyapWt f m LSeq t s := by
  have ht_ne : t ≠ 0 := by omega
  rw [lyapWt_succ, lyapWt_def]
  simp only [ht_ne, ↓reduceIte]
  have hdiv_pos : 0 < LSeq (t - 1) / m := div_pos hL_prev_pos hf.strong_pos
  have hdiv_le : LSeq (t - 1) / m ≤ LSeq t / m :=
    div_le_div_of_nonneg_right hL_mono hf.strong_pos.le
  simpa [div_pow] using lyapW_ascent_of_le hf hf.strong_pos le_rfl le_rfl hdiv_pos hdiv_le s

/-- Lemma `\label{lem:sm-gc-Lyap2-descent}`: one-step evolution bound for `lyapUt` under
`satisfiesBacktrackDecrease f x (LSeq t)`. -/
theorem lyapUt_descent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (LSeq : ℕ → ℝ) (t : ℕ) (hgt : m < LSeq t)
    (x xNext y : E) (hdec : satisfiesBacktrackDecrease f x (LSeq t)) :
    (1 + deltaGDt LSeq m (t + 1)) * lyapUt f LSeq (t + 1) (xNext, nagFreeDescentStep f (LSeq t) x) -
        lyapUt f LSeq (t + 1) (x, y) ≤
      LSeq t * ⟪x - y, x - minimizer f⟫_ℝ - LSeq t / 2 * ‖x - y‖ ^ 2 := by
  set Lt := LSeq t
  set yNext := nagFreeDescentStep f Lt x
  set xStar := minimizer f
  set p := Lt / m
  set δ := rateIncr p
  have hm_pos : 0 < m := hf.strong_pos
  have hLt_pos : 0 < Lt := hm_pos.trans hgt
  have h1δ_nonneg : 0 ≤ 1 + δ := by
    linarith only [rateIncr_pos_aux ((one_lt_div hm_pos).mpr hgt)]
  have hy_nn : 0 ≤ f y - f xStar := hf.sub_minimizer_nonneg y
  obtain ⟨hdl, hsc, hy_next_sq⟩ := backtrack_step_func_and_sq_bounds hf hgt x hdec
  have hf_bound : (1 + δ) * (f yNext - f xStar) - (f y - f xStar) ≤
      -((1 + δ) / (2 * Lt)) * ‖∇ f x‖ ^ 2 + (1 + δ) * ⟪∇ f x, x - xStar⟫_ℝ -
        (1 + δ) * (m / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdl h1δ_nonneg
    have h2 := mul_le_mul_of_nonneg_left hsc h1δ_nonneg
    have h3 : (1 + δ) * (-(1 / (2 * Lt)) * ‖∇ f x‖ ^ 2) = -((1 + δ) / (2 * Lt)) * ‖∇ f x‖ ^ 2 := by
      ring
    linarith only [h1, h2, h3, hy_nn]
  have h1δ_m : (1 + δ) * (m / 2) = δ * (Lt / 2) := by
    rw [show δ = rateIncr p from rfl, rateIncr_apply]
    dsimp [p]; field_simp [show Lt - m ≠ 0 by linarith only [hgt], hm_pos.ne']; ring
  have hy_cur_sq : ‖y - xStar‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, x - xStar⟫_ℝ + ‖x - xStar‖ ^ 2 := by
    rw [show y - xStar = (x - xStar) - (x - y) by abel, norm_sub_sq_real,
      real_inner_comm (x - xStar) (x - y)]; ring
  rw [deltaGDt_succ, lyapUt_succ, lyapUt_succ, lyapU_apply, lyapU_apply, hy_next_sq, hy_cur_sq]
  have h_g' : (1 + δ) * (Lt / 2) * Lt⁻¹ ^ 2 = (1 + δ) / (2 * Lt) := by field_simp [hLt_pos.ne']
  have h_gx' : (1 + δ) * (Lt / 2) * (2 / Lt) = 1 + δ := by field_simp [hLt_pos.ne']
  have h_x' : (1 + δ) * (Lt / 2) - Lt / 2 = (1 + δ) * (m / 2) := by linarith only [h1δ_m]
  have e1 : (1 + δ) * (Lt / 2 * (Lt⁻¹ ^ 2 * ‖∇ f x‖ ^ 2)) =
      (1 + δ) / (2 * Lt) * ‖∇ f x‖ ^ 2 := by linear_combination ‖∇ f x‖ ^ 2 * h_g'
  have e2 : (1 + δ) * (Lt / 2 * (2 / Lt * ⟪∇ f x, x - minimizer f⟫_ℝ)) =
      (1 + δ) * ⟪∇ f x, x - minimizer f⟫_ℝ := by
    linear_combination ⟪∇ f x, x - minimizer f⟫_ℝ * h_gx'
  have e3 : (1 + δ) * (Lt / 2 * ‖x - minimizer f‖ ^ 2) - Lt / 2 * ‖x - minimizer f‖ ^ 2 =
      (1 + δ) * (m / 2) * ‖x - minimizer f‖ ^ 2 := by
    linear_combination ‖x - minimizer f‖ ^ 2 * h_x'
  dsimp [xStar] at hf_bound ⊢
  linarith only [hf_bound, e1, e2, e3]

/-- Lemma `\label{lem:sm-gc-Lyap2-ascent}`: parameter-increase ascent bound for `lyapUt`. -/
theorem lyapUt_ascent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hL_prev_pos : 0 < LSeq (t - 1)) (hL_mono : LSeq (t - 1) ≤ LSeq t) (s : E × E) :
    lyapUt f LSeq (t + 1) s ≤ (LSeq t / m) / (LSeq (t - 1) / m) * lyapUt f LSeq t s := by
  have ht_ne : t ≠ 0 := by omega
  have hrat : (LSeq t / m) / (LSeq (t - 1) / m) = LSeq t / LSeq (t - 1) := by
    field_simp [hf.strong_pos.ne', hL_prev_pos.ne']
  rw [hrat, lyapUt_succ, lyapUt_def]
  simp only [ht_ne, ↓reduceIte, lyapU_def]
  have hF_nn : 0 ≤ f s.2 - f (minimizer f) := hf.sub_minimizer_nonneg s.2
  have h1 : (LSeq t - LSeq (t - 1)) / 2 * ‖s.2 - minimizer f‖ ^ 2 ≤
      (LSeq t - LSeq (t - 1)) / LSeq (t - 1) *
        (f s.2 - f (minimizer f) + LSeq (t - 1) / 2 * ‖s.2 - minimizer f‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hF_nn
      (div_nonneg (sub_nonneg.mpr hL_mono) hL_prev_pos.le)
    have hid : (LSeq t - LSeq (t - 1)) / LSeq (t - 1) *
        (LSeq (t - 1) / 2 * ‖s.2 - minimizer f‖ ^ 2) =
        (LSeq t - LSeq (t - 1)) / 2 * ‖s.2 - minimizer f‖ ^ 2 := by
      field_simp [hL_prev_pos.ne']
    linarith only [hmul, hid]
  have hrew : (LSeq t / LSeq (t - 1)) *
      (f s.2 - f (minimizer f) + LSeq (t - 1) / 2 * ‖s.2 - minimizer f‖ ^ 2) =
      (f s.2 - f (minimizer f) + LSeq (t - 1) / 2 * ‖s.2 - minimizer f‖ ^ 2) +
        (LSeq t - LSeq (t - 1)) / LSeq (t - 1) *
          (f s.2 - f (minimizer f) + LSeq (t - 1) / 2 * ‖s.2 - minimizer f‖ ^ 2) := by
    field_simp [hL_prev_pos.ne']; ring
  linarith only [h1, hrew]

private theorem nagAlpha_ratio_rew {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hax : a < x) :
    (x - b) / (x + b) / ((x - a) / (x + a)) =
      1 - 2 * (b - a) / (x - a * b / x + (b - a)) := by
  have hx_pos : 0 < x := ha.trans hax
  have hden1 : 0 < x + b := by linarith only [ha, hab, hx_pos]
  have hden2 : 0 < x - a := sub_pos.mpr hax
  have hden_eq : x - a * b / x + (b - a) = (x + b) * (x - a) / x := by
    field_simp [hx_pos.ne']; ring
  rw [hden_eq, div_div_div_eq, div_div_eq_mul_div,
    one_sub_div (mul_ne_zero hden1.ne' hden2.ne')]
  congr 1; ring

private theorem nagAlpha_mono_L {m m' L₁ L₂ : ℝ} (hm : 0 < m) (hm_le : m ≤ m') (hm'_le : m' ≤ L₁)
    (hL_le : L₁ ≤ L₂) : nagAlpha L₁ m m' ≤ nagAlpha L₂ m m' := by
  rcases eq_or_lt_of_le (hm_le.trans hm'_le) with hEq | hgt1
  · have hm'_eq : m' = m := le_antisymm (hm'_le.trans hEq.symm.le) hm_le
    rw [← hEq, hm'_eq, nagAlpha_self]
    rcases eq_or_lt_of_le (hEq.le.trans hL_le) with hEq2 | hgt2
    · rw [← hEq2, nagAlpha_self]
    · rw [nagAlpha_of_ne (ne_of_gt hgt2), div_self (nagFreeMomentum_pos_aux hm hgt2).ne']
  · have hgt2 : m < L₂ := hgt1.trans_le hL_le
    rw [nagAlpha_of_ne (ne_of_gt hgt1), nagAlpha_of_ne (ne_of_gt hgt2),
      nagFreeMomentum_def, nagFreeMomentum_def, nagFreeMomentum_def, nagFreeMomentum_def]
    set a := Real.sqrt m
    set b := Real.sqrt m'
    set x₁ := Real.sqrt L₁
    set x₂ := Real.sqrt L₂
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hm
    have hab : a ≤ b := Real.sqrt_le_sqrt hm_le
    have hbx₁ : b ≤ x₁ := Real.sqrt_le_sqrt hm'_le
    have hax₁ : a < x₁ := Real.sqrt_lt_sqrt hm.le hgt1
    have hx₁₂ : x₁ ≤ x₂ := Real.sqrt_le_sqrt hL_le
    have hax₂ : a < x₂ := hax₁.trans_le hx₁₂
    have hx₁_pos : 0 < x₁ := ha_pos.trans hax₁
    rw [nagAlpha_ratio_rew ha_pos hab hax₁, nagAlpha_ratio_rew ha_pos hab hax₂]
    have hd_nn : 0 ≤ 2 * (b - a) := by linarith only [hab]
    have hden1_pos : 0 < x₁ - a * b / x₁ + (b - a) := by
      have h1 : a * b / x₁ < x₁ := by rw [div_lt_iff₀ hx₁_pos]; nlinarith only [ha_pos, hax₁, hbx₁]
      linarith only [h1, hab]
    have hden_le : x₁ - a * b / x₁ + (b - a) ≤ x₂ - a * b / x₂ + (b - a) := by
      have hab_nn : 0 ≤ a * b := mul_nonneg ha_pos.le (ha_pos.le.trans hab)
      have hdiv_le : a * b / x₂ ≤ a * b / x₁ := div_le_div_of_nonneg_left hab_nn hx₁_pos hx₁₂
      linarith only [hx₁₂, hdiv_le]
    have hfrac_le : 2 * (b - a) / (x₂ - a * b / x₂ + (b - a)) ≤
        2 * (b - a) / (x₁ - a * b / x₁ + (b - a)) :=
      div_le_div_of_nonneg_left hd_nn hden1_pos hden_le
    linarith only [hfrac_le]

private theorem nagAlpha_anti_m {m m₁ m₂ L' : ℝ} (hm : 0 < m) (hm₂ : 0 < m₂) (hm_le : m₂ ≤ m₁)
    (hL_ge : m ≤ L') : nagAlpha L' m m₁ ≤ nagAlpha L' m m₂ := by
  rcases eq_or_lt_of_le hL_ge with hEq | hgt
  · rw [← hEq, nagAlpha_self, nagAlpha_self]
  · rw [nagAlpha_of_ne (ne_of_gt hgt), nagAlpha_of_ne (ne_of_gt hgt)]
    have hθ_pos := nagFreeMomentum_pos_aux hm hgt
    refine div_le_div_of_nonneg_right ?_ hθ_pos.le
    rw [nagFreeMomentum_def, nagFreeMomentum_def]
    have hd1 : 0 < Real.sqrt L' + Real.sqrt m₁ :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (hm₂.trans_le hm_le))
    have hd2 : 0 < Real.sqrt L' + Real.sqrt m₂ :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hm₂)
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith only [Real.sqrt_nonneg L', Real.sqrt_le_sqrt hm_le]

/-- Monotonicity half of Lemma `\label{lem:sm-gc-bar-alpha}`: `nagAlphaBarT` is nonincreasing on
`{j | j ≤ t + 1}` whenever `LSeq` is nondecreasing, `mEst` is nonincreasing with `mEst k ≤ LSeq k`,
and `m ≤ mEst t`. -/
theorem nagAlphaBarT_antitone {LSeq mEst : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (hL_mono : Monotone LSeq) (hm_anti : Antitone mEst) (hm_le_L : ∀ k, mEst k ≤ LSeq k)
    {t : ℕ} (hmt : m ≤ mEst t) :
    ∀ a b : ℕ, a ≤ b → b ≤ t + 1 → nagAlphaBarT LSeq m mEst b ≤ nagAlphaBarT LSeq m mEst a := by
  intro a b hab hbt
  set ja := if a = 0 then 0 else a - 1
  set jb := if b = 0 then 0 else b - 1
  have hj_le : ja ≤ jb := by dsimp [ja, jb]; split_ifs <;> omega
  have hjb_le : jb ≤ t := by dsimp [jb]; split_ifs <;> omega
  have hmb_ge : m ≤ mEst jb := hmt.trans (hm_anti hjb_le)
  have hma_ge : m ≤ mEst ja := hmb_ge.trans (hm_anti hj_le)
  have h1 := nagAlpha_mono_L hm hma_ge (hm_le_L ja) (hL_mono hj_le)
  have h2 := nagAlpha_anti_m hm (hm.trans_le hmb_ge) (hm_anti hj_le) (hmb_ge.trans (hm_le_L jb))
  have hLa : (if a = 0 then LSeq 0 else LSeq (a - 1)) = LSeq ja := by dsimp [ja]; split_ifs <;> rfl
  have hLb : (if b = 0 then LSeq 0 else LSeq (b - 1)) = LSeq jb := by dsimp [jb]; split_ifs <;> rfl
  have hma : (if a = 0 then mEst 0 else mEst (a - 1)) = mEst ja := by dsimp [ja]; split_ifs <;> rfl
  have hmb : (if b = 0 then mEst 0 else mEst (b - 1)) = mEst jb := by dsimp [jb]; split_ifs <;> rfl
  rw [nagAlphaBarT_def, nagAlphaBarT_def, hLa, hLb, hma, hmb]
  linarith only [h1, h2]

/-- Lemma `\label{lem:sm-gc-bar-alpha}`: nonnegativity of `lyapVGDt` and antitonicity of
`nagAlphaBarT` on all indices `j ≤ t + 1` whenever `m ≤ mEst t`. -/
theorem lyapVGDt_nonneg_and_antitone [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq mEst : ℕ → ℝ}
    (hL_mono : Monotone LSeq) (hm_anti : Antitone mEst) (hm_le_L : ∀ k, mEst k ≤ LSeq k)
    {t : ℕ} (hmt : m ≤ mEst t) :
    (∀ j ≤ t + 1, ∀ s : E × E, 0 ≤ lyapVGDt f m LSeq mEst j s) ∧
      (∀ a b : ℕ, a ≤ b → b ≤ t + 1 →
        nagAlphaBarT LSeq m mEst b ≤ nagAlphaBarT LSeq m mEst a) := by
  refine ⟨fun j hj s ↦ ?_, nagAlphaBarT_antitone hf.strong_pos hL_mono hm_anti hm_le_L hmt⟩
  set k := if j = 0 then 0 else j - 1
  have hk_le : k ≤ t := by dsimp [k]; split_ifs <;> omega
  have hmk_ge : m ≤ mEst k := hmt.trans (hm_anti hk_le)
  have hLk_ge : m ≤ LSeq k := hmk_ge.trans (hm_le_L k)
  have hLj : (if j = 0 then LSeq 0 else LSeq (j - 1)) = LSeq k := by dsimp [k]; split_ifs <;> rfl
  have hmj : (if j = 0 then mEst 0 else mEst (j - 1)) = mEst k := by dsimp [k]; split_ifs <;> rfl
  have hαBar_nn : 0 ≤ nagAlphaBarT LSeq m mEst j := by
    rw [nagAlphaBarT_def, hLj, hmj]
    rcases eq_or_lt_of_le hLk_ge with hEq | hgt
    · rw [← hEq, nagAlpha_self]; norm_num
    · linarith only [(nagAlpha_mem_Icc_aux hf.strong_pos hgt hmk_ge (hm_le_L k)).2]
  rw [lyapVGDt_def]
  have hW_nn : 0 ≤ lyapWt f m LSeq j s := by
    rw [lyapWt_def]; exact lyapW_nonneg_aux hf hf.strong_pos.le _ s
  have hU_nn : 0 ≤ lyapUt f LSeq j s := by
    rw [lyapUt_def, hLj]; exact lyapU_nonneg_aux hf (hf.strong_pos.trans_le hLk_ge).le s
  exact add_nonneg hW_nn (mul_nonneg (div_nonneg hαBar_nn (Real.sqrt_nonneg _)) hU_nn)

private theorem lyapWt_le_lyapVGDt [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq mEst : ℕ → ℝ} {t : ℕ}
    (hmt_ge : m ≤ if t = 0 then mEst 0 else mEst (t - 1))
    (hmt_le : (if t = 0 then mEst 0 else mEst (t - 1)) ≤ if t = 0 then LSeq 0 else LSeq (t - 1))
    (s : E × E) : lyapWt f m LSeq t s ≤ lyapVGDt f m LSeq mEst t s := by
  set Lk := if t = 0 then LSeq 0 else LSeq (t - 1)
  set mk := if t = 0 then mEst 0 else mEst (t - 1)
  have hαBar_nn : 0 ≤ nagAlphaBarT LSeq m mEst t := by
    rw [nagAlphaBarT_def]
    change 0 ≤ 1 - nagAlpha Lk m mk
    rcases eq_or_lt_of_le (hmt_ge.trans hmt_le) with hEq | hgt
    · rw [← hEq, nagAlpha_self]; norm_num
    · linarith only [(nagAlpha_mem_Icc_aux hf.strong_pos hgt hmt_ge hmt_le).2]
  have hU_nn : 0 ≤ lyapUt f LSeq t s := by
    rw [lyapUt_def]
    exact lyapU_nonneg_aux hf (hf.strong_pos.trans_le (hmt_ge.trans hmt_le)).le s
  rw [lyapVGDt_def]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hαBar_nn (Real.sqrt_nonneg _)) hU_nn)

private theorem lyapW_gd_gap_aux [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {Lt : ℝ} (hgt : m < Lt) (x y : E) :
    lyapW f m (Lt / m) (x, x) - lyapW f m (Lt / m) (x, y) ≤
      1 / (2 * Lt) * ‖∇ f x‖ ^ 2 - Real.sqrt (Lt * m) * ⟪x - y, x - minimizer f⟫_ℝ := by
  have hm_pos : 0 < m := hf.strong_pos
  have hLt_pos : 0 < Lt := hm_pos.trans hgt
  have hp_pos : 0 < Lt / m := div_pos hLt_pos hm_pos
  have hsq_pos : 0 < Real.sqrt (Lt / m) := Real.sqrt_pos.mpr hp_pos
  have hsc_xy : f x - f y ≤ ⟪∇ f x, x - y⟫_ℝ - m / 2 * ‖x - y‖ ^ 2 := by
    have h := hf.strong_le x y
    rw [show y - x = -(x - y) by abel, inner_neg_right, norm_neg] at h; linarith only [h]
  have hcs_xy : ⟪∇ f x, x - y⟫_ℝ ≤ 1 / (2 * Lt) * ‖∇ f x‖ ^ 2 + Lt / 2 * ‖x - y‖ ^ 2 := by
    have hnn : 0 ≤ ‖∇ f x - Lt • (x - y)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hLt_pos.le, inner_smul_right,
      real_inner_comm (x - y) (∇ f x)] at hnn
    have hm := mul_le_mul_of_nonneg_left hnn (by positivity : 0 ≤ 1 / (2 * Lt))
    rw [real_inner_comm (∇ f x) (x - y)] at hm
    have hc1 : 1 / (2 * Lt) * (2 * (Lt * ⟪∇ f x, x - y⟫_ℝ)) = ⟪∇ f x, x - y⟫_ℝ := by
      field_simp [hLt_pos.ne']
    have hc2 : 1 / (2 * Lt) * ((Lt * ‖x - y‖) ^ 2) = Lt / 2 * ‖x - y‖ ^ 2 := by
      field_simp [hLt_pos.ne']
    linarith only [hm, hc1, hc2]
  have hnorm_gap : ‖x + Real.sqrt (Lt / m) • (x - x) - minimizer f‖ ^ 2 -
      ‖x + Real.sqrt (Lt / m) • (x - y) - minimizer f‖ ^ 2 =
      -2 * Real.sqrt (Lt / m) * ⟪x - y, x - minimizer f⟫_ℝ - (Lt / m) * ‖x - y‖ ^ 2 := by
    rw [show x + Real.sqrt (Lt / m) • (x - x) - minimizer f = x - minimizer f by
        simp only [sub_self, smul_zero, add_zero],
      show x + Real.sqrt (Lt / m) • (x - y) - minimizer f =
        (x - minimizer f) + Real.sqrt (Lt / m) • (x - y) by abel,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hsq_pos.le, mul_pow,
      Real.sq_sqrt hp_pos.le, inner_smul_right, real_inner_comm (x - minimizer f) (x - y)]
    ring
  have hm_sq : m * Real.sqrt (Lt / m) = Real.sqrt (Lt * m) := by
    rw [Real.sqrt_mul hLt_pos.le, Real.sqrt_div hLt_pos.le]
    have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; nlinarith only [hsq]
  have hm_p : m / 2 * (Lt / m) = Lt / 2 := by field_simp [hm_pos.ne']
  have hdrop : 0 ≤ m / 2 * ‖x - y‖ ^ 2 := by positivity
  have e3 : m / 2 * ‖x + Real.sqrt (Lt / m) • (x - x) - minimizer f‖ ^ 2 -
      m / 2 * ‖x + Real.sqrt (Lt / m) • (x - y) - minimizer f‖ ^ 2 =
      -(Real.sqrt (Lt * m) * ⟪x - y, x - minimizer f⟫_ℝ) - Lt / 2 * ‖x - y‖ ^ 2 := by
    linear_combination (m / 2) * hnorm_gap - ⟪x - y, x - minimizer f⟫_ℝ * hm_sq -
      ‖x - y‖ ^ 2 * hm_p
  rw [lyapW_apply, lyapW_apply]
  linarith only [hsc_xy, hcs_xy, hdrop, e3]

/-- Lemma `\label{lem:sm-gc-Lyapgd-main-descent}`: one-step Lyapunov contraction of `lyapVGDt`
at fixed parameter index `t + 1` whenever `m ≤ mEst t ≤ LSeq t` and `m < LSeq t`. -/
theorem lyapVGDt_descent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {t : ℕ}
    (hgt : m < LSeq t) (hmt_ge : m ≤ mEst t) :
    (1 + deltaGDt LSeq m (t + 1)) * lyapVGDt f m LSeq mEst (t + 1) (x (t + 1), y (t + 1)) ≤
      lyapVGDt f m LSeq mEst (t + 1) (x t, y t) := by
  obtain ⟨_, _, _, hdec, hy_step, hx_step, _, _, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  set Lt := LSeq t
  set yNext := nagFreeDescentStep f Lt (x t)
  set xNAG := nagFreeExtrapStep Lt m yNext (y t)
  set α := nagAlpha Lt m (mEst t)
  set αBar := 1 - α
  have hm_pos : 0 < m := hf.strong_pos
  have hLt_pos : 0 < Lt := hm_pos.trans hgt
  have hp_gt : 1 < Lt / m := (one_lt_div hm_pos).mpr hgt
  have hsq_pos : 0 < Real.sqrt (Lt / m) := Real.sqrt_pos.mpr (zero_lt_one.trans hp_gt)
  have hsq_gt : 1 < Real.sqrt (Lt / m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hp_gt
  have hsq_le_p : Real.sqrt (Lt / m) ≤ Lt / m := by
    nlinarith only [hsq_gt, Real.sq_sqrt (zero_lt_one.trans hp_gt).le]
  have hδGD_le : rateIncr (Lt / m) ≤ rateIncr (Real.sqrt (Lt / m)) := by
    rw [rateIncr_apply, rateIncr_apply]
    exact one_div_le_one_div_of_le (sub_pos.mpr hsq_gt) (by linarith only [hsq_le_p])
  have hα_mem := nagAlpha_mem_Icc_aux hm_pos hgt hmt_ge (hm_le_L t)
  have hα_nn : 0 ≤ α := hα_mem.1
  have hαBar_nn : 0 ≤ αBar := sub_nonneg.mpr hα_mem.2
  have hα_sum : αBar + α = 1 := by ring
  have hs_comb : (x (t + 1), y (t + 1)) = αBar • (yNext, yNext) + α • (xNAG, yNext) := by
    have hyt : y (t + 1) = yNext := hy_step t
    have hxt : x (t + 1) = nagFreeExtrapStep Lt (mEst t) yNext (y t) := by rw [hx_step t, hyt]
    have hαθ : α * nagFreeMomentum Lt m = nagFreeMomentum Lt (mEst t) := by
      dsimp [α]; rw [nagAlpha_of_ne (ne_of_gt hgt),
        div_mul_cancel₀ _ (nagFreeMomentum_pos_aux hm_pos hgt).ne']
    have hx_eq : x (t + 1) = αBar • yNext + α • xNAG := by
      rw [hxt, nagFreeExtrapStep_apply,
        show xNAG = yNext + nagFreeMomentum Lt m • (yNext - y t) from
          nagFreeExtrapStep_apply Lt m yNext (y t),
        ← hαθ,
        show αBar • yNext + α • (yNext + nagFreeMomentum Lt m • (yNext - y t)) =
          (αBar + α) • yNext + (α * nagFreeMomentum Lt m) • (yNext - y t) by module,
        hα_sum, one_smul]
    ext
    · exact hx_eq
    · dsimp; rw [hyt, ← add_smul, hα_sum, one_smul]
  have hW_conv : lyapW f m (Lt / m) (x (t + 1), y (t + 1)) ≤
      αBar * lyapW f m (Lt / m) (yNext, yNext) + α * lyapW f m (Lt / m) (xNAG, yNext) := by
    rw [hs_comb]
    simpa only [smul_eq_mul] using (convexOn_lyapW hf (Lt / m)).2 (mem_univ (yNext, yNext))
      (mem_univ (xNAG, yNext)) hαBar_nn hα_nn hα_sum
  have hW_NAG := lyapWt_descent_nag hf LSeq t hgt (x t) (y t) (hdec t)
  rw [deltaACCt_succ, lyapWt_succ, lyapWt_succ] at hW_NAG
  have hW_GD := lyapWt_descent_gd hf LSeq t hgt (x t) (hdec t)
  rw [deltaGDt_succ, lyapWt_succ, lyapWt_def] at hW_GD
  have hW_xx_eq : lyapW f m ((if t = 0 then LSeq 0 else LSeq (t - 1)) / m) (x t, x t) =
      lyapW f m (Lt / m) (x t, x t) := by simp only [lyapW_apply, sub_self, smul_zero, add_zero]
  rw [hW_xx_eq] at hW_GD
  have hW_sGD_gap := lyapW_gd_gap_aux hf hgt (x t) (y t)
  have h1δ_pos : 0 < 1 + rateIncr (Lt / m) := by linarith only [rateIncr_pos_aux hp_gt]
  have hW_diff : (1 + rateIncr (Lt / m)) * lyapW f m (Lt / m) (x (t + 1), y (t + 1)) -
      lyapW f m (Lt / m) (x t, y t) ≤
      -(αBar * Real.sqrt (Lt * m) * ⟪x t - y t, x t - minimizer f⟫_ℝ) := by
    have hW_NAG_nn := lyapW_nonneg_aux hf hm_pos.le (Lt / m) (xNAG, yNext)
    have hNAG_term : (1 + rateIncr (Lt / m)) * lyapW f m (Lt / m) (xNAG, yNext) -
        lyapW f m (Lt / m) (x t, y t) ≤ 0 := by
      have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hδGD_le) hW_NAG_nn
      linarith only [hW_NAG, hneg]
    have hGD_term : (1 + rateIncr (Lt / m)) * lyapW f m (Lt / m) (yNext, yNext) -
        lyapW f m (Lt / m) (x t, y t) ≤
        -(Real.sqrt (Lt * m) * ⟪x t - y t, x t - minimizer f⟫_ℝ) := by
      linarith only [hW_GD, hW_sGD_gap]
    have hmul := mul_le_mul_of_nonneg_left hW_conv h1δ_pos.le
    have h1 := mul_le_mul_of_nonneg_left hGD_term hαBar_nn
    have h2 := mul_nonpos_of_nonneg_of_nonpos hα_nn hNAG_term
    have hcomb_eq : (1 + rateIncr (Lt / m)) *
          (αBar * lyapW f m (Lt / m) (yNext, yNext) + α * lyapW f m (Lt / m) (xNAG, yNext)) -
        lyapW f m (Lt / m) (x t, y t) =
        αBar * ((1 + rateIncr (Lt / m)) * lyapW f m (Lt / m) (yNext, yNext) -
          lyapW f m (Lt / m) (x t, y t)) +
        α * ((1 + rateIncr (Lt / m)) * lyapW f m (Lt / m) (xNAG, yNext) -
          lyapW f m (Lt / m) (x t, y t)) := by
      linear_combination -lyapW f m (Lt / m) (x t, y t) * hα_sum
    linarith only [hmul, h1, h2, hcomb_eq]
  have hU := lyapUt_descent hf LSeq t hgt (x t) (x (t + 1)) (y t) (hdec t)
  rw [deltaGDt_succ, lyapUt_succ, lyapUt_succ] at hU
  have hU_scaled : αBar / Real.sqrt (Lt / m) *
      ((1 + rateIncr (Lt / m)) * lyapU f Lt (x (t + 1), y (t + 1)) -
        lyapU f Lt (x t, y t)) ≤
      αBar * Real.sqrt (Lt * m) * ⟪x t - y t, x t - minimizer f⟫_ℝ := by
    have hdrop : 0 ≤ Lt / 2 * ‖x t - y t‖ ^ 2 := by positivity
    have hU' : (1 + rateIncr (Lt / m)) * lyapU f Lt (x (t + 1), y (t + 1)) -
        lyapU f Lt (x t, y t) ≤ Lt * ⟪x t - y t, x t - minimizer f⟫_ℝ := by
      have hyt := hy_step t; rw [hyt]; linarith only [hU, hdrop]
    have hmul := mul_le_mul_of_nonneg_left hU' (div_nonneg hαBar_nn hsq_pos.le)
    have hcoef : αBar / Real.sqrt (Lt / m) * Lt = αBar * Real.sqrt (Lt * m) := by
      rw [Real.sqrt_mul hLt_pos.le, Real.sqrt_div hLt_pos.le]
      field_simp [(Real.sqrt_pos.mpr hLt_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
      rw [Real.sq_sqrt hLt_pos.le]
    linear_combination hmul + ⟪x t - y t, x t - minimizer f⟫_ℝ * hcoef
  rw [deltaGDt_succ, lyapVGDt_succ, lyapVGDt_succ]
  change (1 + rateIncr (Lt / m)) *
      (lyapW f m (Lt / m) (x (t + 1), y (t + 1)) +
        αBar / Real.sqrt (Lt / m) * lyapU f Lt (x (t + 1), y (t + 1))) ≤
    lyapW f m (Lt / m) (x t, y t) + αBar / Real.sqrt (Lt / m) * lyapU f Lt (x t, y t)
  linarith only [hW_diff, hU_scaled]

/-- Lemma `\label{lem:sm-gc-Lyapgd-main-ascent}`: parameter-update ascent bound for `lyapVGDt`
when `L_{t-1} ≤ L_t` and `m ≤ m_t ≤ m_{t-1} ≤ L_{t-1}`. -/
theorem lyapVGDt_ascent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq mEst : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hL_mono : LSeq (t - 1) ≤ LSeq t) (hmt_ge : m ≤ mEst t)
    (hm_anti : mEst t ≤ mEst (t - 1)) (hm_prev_le : mEst (t - 1) ≤ LSeq (t - 1)) (s : E × E) :
    lyapVGDt f m LSeq mEst (t + 1) s ≤
      (LSeq t / m) ^ 2 / (LSeq (t - 1) / m) ^ 2 * lyapVGDt f m LSeq mEst t s := by
  have ht_ne : t ≠ 0 := by omega
  have hm_pos : 0 < m := hf.strong_pos
  have hL_prev_ge : m ≤ LSeq (t - 1) := (hmt_ge.trans hm_anti).trans hm_prev_le
  have hL_prev_pos : 0 < LSeq (t - 1) := hm_pos.trans_le hL_prev_ge
  have hL_cur_pos : 0 < LSeq t := hL_prev_pos.trans_le hL_mono
  have hp_prev_pos : 0 < LSeq (t - 1) / m := div_pos hL_prev_pos hm_pos
  have hp_le : LSeq (t - 1) / m ≤ LSeq t / m := div_le_div_of_nonneg_right hL_mono hm_pos.le
  have hW := lyapWt_ascent hf ht hL_prev_pos hL_mono s
  have hU := lyapUt_ascent hf ht hL_prev_pos hL_mono s
  have hα_le : nagAlphaBarT LSeq m mEst (t + 1) ≤ nagAlphaBarT LSeq m mEst t := by
    rw [nagAlphaBarT_succ, nagAlphaBarT_def]
    simp only [ht_ne, ↓reduceIte]
    have h1 := nagAlpha_mono_L hm_pos (hmt_ge.trans hm_anti) hm_prev_le hL_mono
    have h2 := nagAlpha_anti_m hm_pos (hm_pos.trans_le hmt_ge) hm_anti (hL_prev_ge.trans hL_mono)
    linarith only [h1, h2]
  have hα_nn : 0 ≤ nagAlphaBarT LSeq m mEst (t + 1) := by
    rw [nagAlphaBarT_succ]
    rcases eq_or_lt_of_le (hL_prev_ge.trans hL_mono) with hEq | hgt
    · rw [← hEq, nagAlpha_self]; norm_num
    · have hm_cur_le : mEst t ≤ LSeq t := (hm_anti.trans hm_prev_le).trans hL_mono
      linarith only [(nagAlpha_mem_Icc_aux hm_pos hgt hmt_ge hm_cur_le).2]
  have hsq_pos : 0 < Real.sqrt (LSeq (t - 1) / m) := Real.sqrt_pos.mpr hp_prev_pos
  have hsq_le : Real.sqrt (LSeq (t - 1) / m) ≤ Real.sqrt (LSeq t / m) := Real.sqrt_le_sqrt hp_le
  have hcoef_le : nagAlphaBarT LSeq m mEst (t + 1) / Real.sqrt (LSeq t / m) ≤
      nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) :=
    (div_le_div_of_nonneg_left hα_nn hsq_pos hsq_le).trans
      (div_le_div_of_nonneg_right hα_le hsq_pos.le)
  have hU_nn : 0 ≤ lyapUt f LSeq (t + 1) s := by
    rw [lyapUt_succ]; exact lyapU_nonneg_aux hf hL_cur_pos.le s
  have hU_prev_nn : 0 ≤ lyapUt f LSeq t s := by
    rw [lyapUt_def]; simp only [ht_ne, ↓reduceIte]; exact lyapU_nonneg_aux hf hL_prev_pos.le s
  have hrat_ge1 : 1 ≤ (LSeq t / m) / (LSeq (t - 1) / m) := (one_le_div hp_prev_pos).mpr hp_le
  have hrat_sq : (LSeq t / m) / (LSeq (t - 1) / m) ≤
      (LSeq t / m) ^ 2 / (LSeq (t - 1) / m) ^ 2 := by
    rw [← div_pow]; nlinarith only [hrat_ge1]
  have hcoef_prev_nn : 0 ≤ nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) :=
    div_nonneg (hα_nn.trans hα_le) hsq_pos.le
  have hU_term : nagAlphaBarT LSeq m mEst (t + 1) / Real.sqrt (LSeq t / m) *
      lyapUt f LSeq (t + 1) s ≤
      (LSeq t / m) ^ 2 / (LSeq (t - 1) / m) ^ 2 *
        (nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) * lyapUt f LSeq t s) := by
    calc nagAlphaBarT LSeq m mEst (t + 1) / Real.sqrt (LSeq t / m) * lyapUt f LSeq (t + 1) s
      _ ≤ nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) * lyapUt f LSeq (t + 1) s :=
          mul_le_mul_of_nonneg_right hcoef_le hU_nn
      _ ≤ nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) *
            ((LSeq t / m) / (LSeq (t - 1) / m) * lyapUt f LSeq t s) :=
          mul_le_mul_of_nonneg_left hU hcoef_prev_nn
      _ = ((LSeq t / m) / (LSeq (t - 1) / m)) *
            (nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) * lyapUt f LSeq t s) := by
          ring
      _ ≤ (LSeq t / m) ^ 2 / (LSeq (t - 1) / m) ^ 2 *
            (nagAlphaBarT LSeq m mEst t / Real.sqrt (LSeq (t - 1) / m) * lyapUt f LSeq t s) :=
          mul_le_mul_of_nonneg_right hrat_sq (mul_nonneg hcoef_prev_nn hU_prev_nn)
  rw [lyapVGDt_def, lyapVGDt_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ht_ne]
  linarith only [hW, hU_term]

private theorem lyapVGDt_step_gdRate [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {k : ℕ} (hmk : m ≤ mEst k) :
    lyapVGDt f m LSeq mEst (k + 1) (x (k + 1), y (k + 1)) ≤
      gdRate (LSeq k / m) * lyapVGDt f m LSeq mEst (k + 1) (x k, y k) := by
  obtain ⟨_, _, _, hdec, hy_step, hx_step, _, _, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  rcases eq_or_lt_of_le (hmk.trans (hm_le_L k)) with hEq | hgt
  · have hm_eq : mEst k = m := le_antisymm ((hm_le_L k).trans hEq.symm.le) hmk
    have hy_min : y (k + 1) = minimizer f := by
      rw [hy_step k, ← hEq]; exact descent_step_eq_minimizer_of_backtrack hf (hEq ▸ hdec k)
    have hx_min : x (k + 1) = minimizer f := by
      rw [hx_step k, ← hEq, hm_eq, nagFreeExtrapStep_apply, nagFreeMomentum_self, zero_smul,
        add_zero, hy_min]
    have hLHS0 : lyapVGDt f m LSeq mEst (k + 1) (x (k + 1), y (k + 1)) = 0 := by
      rw [lyapVGDt_succ, lyapW_apply, lyapU_apply, hx_min, hy_min]
      simp only [sub_self, smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
    have hrate0 : gdRate (LSeq k / m) = 0 := by
      rw [← hEq, div_self hf.strong_pos.ne', gdRate_apply, sub_self, zero_div]
    rw [hLHS0, hrate0, zero_mul]
  · have hdesc := lyapVGDt_descent hf htraj hgt hmk
    have hp_gt : 1 < LSeq k / m := (one_lt_div hf.strong_pos).mpr hgt
    have h1δ_pos : 0 < 1 + deltaGDt LSeq m (k + 1) := by
      rw [deltaGDt_succ]; linarith only [rateIncr_pos_aux hp_gt]
    have hmul := mul_le_mul_of_nonneg_left hdesc (inv_nonneg.mpr h1δ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ h1δ_pos.ne', one_mul, deltaGDt_succ,
      one_add_rateIncr_inv hp_gt] at hmul
    exact hmul

/-- Sharp telescopic `m_t ≥ m`-regime Lyapunov bound in terms of `lyapVGDt ... 0 (x 0, y 0)` and
the exact `gdRate` product (avoiding totalized `1 / 0` when `LSeq k = m`). -/
theorem lyapVGDt_le_initial_mul [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {t : ℕ} (hmt : m ≤ mEst t) :
    lyapVGDt f m LSeq mEst (t + 1) (x (t + 1), y (t + 1)) ≤
      ((LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2) *
        (∏ i ∈ Finset.Icc 1 (t + 1), gdRate (LSeq (i - 1) / m)) *
        lyapVGDt f m LSeq mEst 0 (x 0, y 0) := by
  obtain ⟨_, hL_mono, hL_pos, _, _, _, hm_anti, _, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  have hm_pos : 0 < m := hf.strong_pos
  induction t with
  | zero =>
    have hstep := lyapVGDt_step_gdRate hf htraj hmt
    have hV10 : lyapVGDt f m LSeq mEst 1 (x 0, y 0) = lyapVGDt f m LSeq mEst 0 (x 0, y 0) := by
      rw [lyapVGDt_zero, lyapVGDt_succ]
    rw [hV10] at hstep
    rw [Finset.Icc_self 1, Finset.prod_singleton, Nat.sub_self,
      div_self (pow_ne_zero 2 (div_pos (hL_pos 0) hm_pos).ne'), one_mul]
    exact hstep
  | succ k ih =>
    have hmk : m ≤ mEst k := hmt.trans (hm_anti (Nat.le_succ k))
    have hstep := lyapVGDt_step_gdRate hf htraj hmt
    have hasc := lyapVGDt_ascent hf (by omega : 1 ≤ k + 1) (hL_mono (Nat.le_succ k)) hmt
      (hm_anti (Nat.le_succ k)) (hm_le_L k) (x (k + 1), y (k + 1))
    simp only [Nat.add_sub_cancel] at hasc
    have hr_nn : 0 ≤ gdRate (LSeq (k + 1) / m) :=
      gdRate_nonneg_aux ((one_le_div hm_pos).mpr (hmt.trans (hm_le_L (k + 1))))
    have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
      show k + 2 - 1 = k + 1 by omega]
    have hcomb := hstep.trans (mul_le_mul_of_nonneg_left hasc hr_nn)
    have hih := ih hmk
    have hcoeff_nn : 0 ≤ gdRate (LSeq (k + 1) / m) *
        ((LSeq (k + 1) / m) ^ 2 / (LSeq k / m) ^ 2) := mul_nonneg hr_nn (by positivity)
    have hchain := (hcomb.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hih hcoeff_nn)
    have hrat_eq : (LSeq (k + 1) / m) ^ 2 / (LSeq k / m) ^ 2 *
        ((LSeq k / m) ^ 2 / (LSeq 0 / m) ^ 2) =
        (LSeq (k + 1) / m) ^ 2 / (LSeq 0 / m) ^ 2 := by
      field_simp [(hL_pos 0).ne', (hL_pos k).ne', (hL_pos (k + 1)).ne', hm_pos.ne']
    refine hchain.trans_eq ?_
    linear_combination (gdRate (LSeq (k + 1) / m) *
      (∏ i ∈ Finset.Icc 1 (k + 1), gdRate (LSeq (i - 1) / m)) *
      lyapVGDt f m LSeq mEst 0 (x 0, y 0)) * hrat_eq

/-- Initial `m_t ≥ m`-regime Lyapunov upper bound `\eqref{ineq:sm-gc-Lyapgd-main-0-ub}`:
`V^{\mathrm{GD}}_0(x_0, x_0) ≤ 2 * max L (LSeq 0) * ‖x_0 - x^\star‖ ^ 2`. -/
theorem lyapVGDt_zero_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LSeq mEst : ℕ → ℝ}
    (hm0_ge : m ≤ mEst 0) (hm0_le : mEst 0 ≤ LSeq 0) (x₀ : E) :
    lyapVGDt f m LSeq mEst 0 (x₀, x₀) ≤ 2 * max L (LSeq 0) * ‖x₀ - minimizer f‖ ^ 2 := by
  by_cases hsub : Subsingleton E
  · have hx : x₀ = minimizer f := Subsingleton.elim _ _
    rw [hx, lyapVGDt_zero, lyapW_apply, lyapU_apply]
    simp only [sub_self, smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, le_rfl]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hm_le_L : m ≤ L := hf.le_smooth
    have hL0_ge : m ≤ LSeq 0 := hm0_ge.trans hm0_le
    have hf0 := hf.sub_minimizer_le_half_mul_norm_sub_sq x₀
    have hW0 : lyapW f m (LSeq 0 / m) (x₀, x₀) ≤ L * ‖x₀ - minimizer f‖ ^ 2 := by
      rw [lyapW_apply]; simp only [sub_self, smul_zero, add_zero]
      nlinarith only [hf0, hm_le_L, sq_nonneg ‖x₀ - minimizer f‖]
    have hU0 : lyapU f (LSeq 0) (x₀, x₀) ≤ max L (LSeq 0) * ‖x₀ - minimizer f‖ ^ 2 := by
      rw [lyapU_apply]
      nlinarith only [hf0, le_max_left L (LSeq 0), le_max_right L (LSeq 0),
        sq_nonneg ‖x₀ - minimizer f‖]
    have hα0_le : (1 - nagAlpha (LSeq 0) m (mEst 0)) / Real.sqrt (LSeq 0 / m) ≤ 1 := by
      have hsq_ge1 : 1 ≤ Real.sqrt (LSeq 0 / m) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hf.strong_pos).mpr hL0_ge)
      have hnum_le1 : 1 - nagAlpha (LSeq 0) m (mEst 0) ≤ 1 := by
        rcases eq_or_lt_of_le hL0_ge with hEq | hgt
        · rw [← hEq, nagAlpha_self]; norm_num
        · linarith only [(nagAlpha_mem_Icc_aux hf.strong_pos hgt hm0_ge hm0_le).1]
      exact (div_le_one (zero_lt_one.trans_le hsq_ge1)).mpr (hnum_le1.trans hsq_ge1)
    have hU_nn : 0 ≤ lyapU f (LSeq 0) (x₀, x₀) :=
      lyapU_nonneg_aux hf (hf.strong_pos.trans_le hL0_ge).le (x₀, x₀)
    have hmul := mul_le_of_le_one_left hU_nn hα0_le
    have hL_le : L * ‖x₀ - minimizer f‖ ^ 2 ≤ max L (LSeq 0) * ‖x₀ - minimizer f‖ ^ 2 := by
      gcongr; exact le_max_left _ _
    rw [lyapVGDt_zero]
    linarith only [hW0, hU0, hmul, hL_le]

/-- Theorem `\label{thm:sm-gc-Lyapgd-main}`: telescopic `m_t ≥ m`-regime Lyapunov convergence bound
for any `IsNagFreeAdaptiveTrajectory` with `m ≤ mEst t`. -/
theorem lyapVGDt_main [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {t : ℕ} (hmt : m ≤ mEst t) :
    lyapVGDt f m LSeq mEst (t + 1) (x (t + 1), y (t + 1)) ≤
      2 * max L (LSeq 0) * ((LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2) *
        ‖x 0 - minimizer f‖ ^ 2 *
        ∏ i ∈ Finset.Icc 1 (t + 1), (1 + deltaGDt LSeq m i)⁻¹ := by
  obtain ⟨hy0, hL_mono, _, _, _, _, hm_anti, _, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  have hm0_ge : m ≤ mEst 0 := hmt.trans (hm_anti (Nat.zero_le t))
  have hmain := lyapVGDt_le_initial_mul hf htraj hmt
  have hV0 := lyapVGDt_zero_le hf hm0_ge (hm_le_L 0) (x 0)
  rw [hy0] at hmain
  have hprod_le : ∏ i ∈ Finset.Icc 1 (t + 1), gdRate (LSeq (i - 1) / m) ≤
      ∏ i ∈ Finset.Icc 1 (t + 1), (1 + deltaGDt LSeq m i)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i hi ↦ ?_)
    · exact gdRate_nonneg_aux ((one_le_div hf.strong_pos).mpr
        ((hm0_ge.trans (hm_le_L 0)).trans (hL_mono (Nat.zero_le _))))
    · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hLi : m ≤ LSeq (i - 1) := (hm0_ge.trans (hm_le_L 0)).trans (hL_mono (Nat.zero_le _))
      have hi_ne : i ≠ 0 := by omega
      rw [deltaGDt_def]; simp only [hi_ne, ↓reduceIte]
      rcases eq_or_lt_of_le hLi with hEq | hgt
      · rw [← hEq, div_self hf.strong_pos.ne', gdRate_apply, rateIncr_apply]; norm_num
      · rw [one_add_rateIncr_inv ((one_lt_div hf.strong_pos).mpr hgt)]
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 (t + 1), gdRate (LSeq (i - 1) / m) :=
    Finset.prod_nonneg fun i _ ↦ gdRate_nonneg_aux ((one_le_div hf.strong_pos).mpr
      ((hm0_ge.trans (hm_le_L 0)).trans (hL_mono (Nat.zero_le _))))
  have hV0_nn : 0 ≤ lyapVGDt f m LSeq mEst 0 (x 0, x 0) :=
    (lyapVGDt_nonneg_and_antitone hf hL_mono hm_anti hm_le_L hmt).1 0 (Nat.zero_le _) _
  have ha := mul_le_mul_of_nonneg_left hprod_le
    (by positivity : 0 ≤ (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2)
  have hcoeff_nn : 0 ≤ (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2 *
      ∏ i ∈ Finset.Icc 1 (t + 1), (1 + deltaGDt LSeq m i)⁻¹ :=
    (mul_nonneg (by positivity) hprod_nn).trans ha
  exact ((hmain.trans (mul_le_mul_of_nonneg_right ha hV0_nn)).trans
    (mul_le_mul_of_nonneg_left hV0 hcoeff_nn)).trans_eq (by ring)

/-- Uniform upper-bound form of Theorem `\label{thm:sm-gc-Lyapgd-main}` when `LSeq k ≤ LMax`. -/
theorem lyapVGDt_main_of_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {x y : ℕ → E} {LSeq mEst : ℕ → ℝ}
    (htraj : IsNagFreeAdaptiveTrajectory f x y LSeq mEst) {LMax : ℝ}
    (hL_ub : ∀ k, LSeq k ≤ LMax) {t : ℕ} (hmt : m ≤ mEst t) :
    lyapVGDt f m LSeq mEst (t + 1) (x (t + 1), y (t + 1)) ≤
      (1 - m / LMax) ^ (t + 1) *
        (2 * max L (LSeq 0) * ((LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2) *
          ‖x 0 - minimizer f‖ ^ 2) := by
  obtain ⟨hy0, hL_mono, _, _, _, _, hm_anti, _, hm_le_L⟩ :=
    (isNagFreeAdaptiveTrajectory_def f x y LSeq mEst).mp htraj
  have hm_pos : 0 < m := hf.strong_pos
  have hm0_ge : m ≤ mEst 0 := hmt.trans (hm_anti (Nat.zero_le t))
  have hLMax_pos : 0 < LMax := (hm_pos.trans_le (hm0_ge.trans (hm_le_L 0))).trans_le (hL_ub 0)
  have hmain := lyapVGDt_le_initial_mul hf htraj hmt
  have hV0 := lyapVGDt_zero_le hf hm0_ge (hm_le_L 0) (x 0)
  rw [hy0] at hmain
  have hrate_eq : gdRate (LMax / m) = 1 - m / LMax := by
    rw [gdRate_apply]; field_simp [hm_pos.ne', hLMax_pos.ne']
  have hprod_le : ∏ i ∈ Finset.Icc 1 (t + 1), gdRate (LSeq (i - 1) / m) ≤
      (1 - m / LMax) ^ (t + 1) := by
    have h1 : ∏ i ∈ Finset.Icc 1 (t + 1), gdRate (LSeq (i - 1) / m) ≤
        ∏ _i ∈ Finset.Icc 1 (t + 1), gdRate (LMax / m) :=
      Finset.prod_le_prod₀
        (fun i _ ↦ gdRate_nonneg_aux ((one_le_div hm_pos).mpr
          ((hm0_ge.trans (hm_le_L 0)).trans (hL_mono (Nat.zero_le _)))))
        (fun i _ ↦ gdRate_le_of_le_aux ((one_le_div hm_pos).mpr
          ((hm0_ge.trans (hm_le_L 0)).trans (hL_mono (Nat.zero_le _))))
          (div_le_div_of_nonneg_right (hL_ub (i - 1)) hm_pos.le))
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, hrate_eq] at h1
    exact h1
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 (t + 1), gdRate (LSeq (i - 1) / m) :=
    Finset.prod_nonneg fun i _ ↦ gdRate_nonneg_aux ((one_le_div hm_pos).mpr
      ((hm0_ge.trans (hm_le_L 0)).trans (hL_mono (Nat.zero_le _))))
  have hV0_nn : 0 ≤ lyapVGDt f m LSeq mEst 0 (x 0, x 0) :=
    (lyapVGDt_nonneg_and_antitone hf hL_mono hm_anti hm_le_L hmt).1 0 (Nat.zero_le _) _
  have ha := mul_le_mul_of_nonneg_left hprod_le
    (by positivity : 0 ≤ (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2)
  have hcoeff_nn : 0 ≤ (LSeq t / m) ^ 2 / (LSeq 0 / m) ^ 2 * (1 - m / LMax) ^ (t + 1) :=
    (mul_nonneg (by positivity) hprod_nn).trans ha
  exact ((hmain.trans (mul_le_mul_of_nonneg_right ha hV0_nn)).trans
    (mul_le_mul_of_nonneg_left hV0 hcoeff_nn)).trans_eq (by ring)

/-! ### Fixed-Step NAG Corollary: Overestimate `m' ∈ [m, L]` -/

/-- All-iterate form of the fixed-step NAG corollary, valid for every `t : ℕ`
including `t = 0`. -/
theorem nag_global_convergence_all [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {m' : ℝ} (hm' : m' ∈ Icc m L) (x₀ : E) (t : ℕ) :
    f (nagY f L m' x₀ t) - f (minimizer f) ≤
      (1 - 1 / (L / m)) ^ t * 2 * L * (L / m) ^ 2 * ‖x₀ - minimizer f‖ ^ 2 := by
  by_cases hsub : Subsingleton E
  · have hy : nagY f L m' x₀ t = minimizer f := Subsingleton.elim _ _
    have hx : x₀ = minimizer f := Subsingleton.elim _ _
    rw [hy, hx]; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, le_rfl]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hm_pos : 0 < m := hf.strong_pos
    have hL_pos : 0 < L := hf.smooth_pos
    have hm_le_L : m ≤ L := hf.le_smooth
    have hκ_ge1 : 1 ≤ L / m := (one_le_div hm_pos).mpr hm_le_L
    have hκ2_ge1 : 1 ≤ (L / m) ^ 2 := one_le_pow₀ hκ_ge1
    cases t with
    | zero =>
      rw [nagY_zero, pow_zero, one_mul]
      have hf0 := hf.sub_minimizer_le_half_mul_norm_sub_sq x₀
      have hmul := mul_le_mul_of_nonneg_left hκ2_ge1
        (show 0 ≤ 2 * L * ‖x₀ - minimizer f‖ ^ 2 by positivity)
      nlinarith only [hf0, hmul, hL_pos, sq_nonneg ‖x₀ - minimizer f‖]
    | succ k =>
      have htraj := hf.isNagFreeAdaptiveTrajectory_nag hm' x₀
      have hV := lyapVGDt_main_of_le hf htraj (LMax := L) (fun _ ↦ le_rfl) (t := k) hm'.1
      have hW_le : lyapWt f m (fun _ ↦ L) (k + 1)
            (nagX f L m' x₀ (k + 1), nagY f L m' x₀ (k + 1)) ≤
          lyapVGDt f m (fun _ ↦ L) (fun _ ↦ m') (k + 1)
            (nagX f L m' x₀ (k + 1), nagY f L m' x₀ (k + 1)) :=
        lyapWt_le_lyapVGDt hf (by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hm'.1)
          (by simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hm'.2) _
      have hf_le : f (nagY f L m' x₀ (k + 1)) - f (minimizer f) ≤
          lyapWt f m (fun _ ↦ L) (k + 1) (nagX f L m' x₀ (k + 1), nagY f L m' x₀ (k + 1)) := by
        rw [lyapWt_succ, lyapW_apply]
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hm_pos.le zero_le_two) (sq_nonneg _))
      have hrate_eq : 1 - m / L = 1 - 1 / (L / m) := by field_simp [hm_pos.ne', hL_pos.ne']
      have hrate_nn : 0 ≤ 1 - 1 / (L / m) := by
        rw [← hrate_eq]; exact sub_nonneg.mpr ((div_le_one hL_pos).mpr hm_le_L)
      have hbound := (hf_le.trans hW_le).trans hV
      simp only [max_self, nagX_zero, div_self (pow_ne_zero 2 (div_pos hL_pos hm_pos).ne'),
        mul_one, hrate_eq] at hbound
      have hmul := mul_le_mul_of_nonneg_left hκ2_ge1
        (show 0 ≤ (1 - 1 / (L / m)) ^ (k + 1) * (2 * L * ‖x₀ - minimizer f‖ ^ 2) by positivity)
      linarith only [hbound, hmul]

/-- Fixed-step NAG corollary (`\label{cor:nag}`, `sec_convergence_guarantees.tex:70-81`): standard
NAG parameterized with any strong-convexity overestimate `m' ∈ [m, L]` converges at least as fast
as gradient descent, for all `t : ℕ` (including the degenerate `m = L` case). -/
theorem nag_global_convergence [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {m' : ℝ} (hm' : m' ∈ Icc m L) (x₀ : E) (t : ℕ) :
    f (nagY f L m' x₀ (t + 1)) - f (minimizer f) ≤
      (1 - 1 / (L / m)) ^ t * 2 * L * (L / m) ^ 2 * ‖x₀ - minimizer f‖ ^ 2 := by
  by_cases hsub : Subsingleton E
  · have hy : nagY f L m' x₀ (t + 1) = minimizer f := Subsingleton.elim _ _
    have hx : x₀ = minimizer f := Subsingleton.elim _ _
    rw [hy, hx]; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, le_rfl]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hrate_eq : 1 - 1 / (L / m) = 1 - m / L := by
      field_simp [hf.strong_pos.ne', hf.smooth_pos.ne']
    have hrate_nn : 0 ≤ 1 - 1 / (L / m) := by
      rw [hrate_eq]; exact sub_nonneg.mpr ((div_le_one hf.smooth_pos).mpr hf.le_smooth)
    have hrate_le1 : 1 - 1 / (L / m) ≤ 1 := by
      rw [hrate_eq]; linarith only [div_pos hf.strong_pos hf.smooth_pos]
    have hpow : (1 - 1 / (L / m)) ^ (t + 1) ≤ (1 - 1 / (L / m)) ^ t := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hrate_nn t) hrate_le1
    have hbase := nag_global_convergence_all hf hm' x₀ (t + 1)
    have hL_nn : 0 ≤ L := hf.smooth_pos.le
    have hmul := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ 2 * L * (L / m) ^ 2 * ‖x₀ - minimizer f‖ ^ 2 by positivity)
    linarith only [hbase, hmul]

end Case1

end

end Papers.arxiv_2506_13033
