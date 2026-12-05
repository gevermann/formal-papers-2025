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

public import Papers.arxiv_2506_13033.Defs

/-!
# Global Convergence Guarantees for Constant-`\bar{L}` NAG-Free

Constant-`\bar{L}` Lyapunov bounds and global linear convergence
for NAG-free, complementing the adaptive backtracking formalization of `\label{thm:gc}` in
`AdaptiveLyapunov.lean` and `AdaptiveGlobalConvergence.lean` (`arXiv:2506.13033v3`).

## Main declarations

- `lyapW`, `lyapU`, `nagAlpha`, `nagAlphaBar`, `lyapVGD`, `hatDeltaNAG`, `lyapVNAG`: Lyapunov
  functions and coefficients, plus Case 1 (`m_t ≥ m`) bounds `global_convergence` /
  `nagFree_global_convergence` and Case 2 (`m_t < m`) bounds `lyapVNAG_sub_minimizer_le` /
  `global_convergence_geometric_update`, with iterate norm bounds `norm_*_sub_minimizer*`.

## Formalization notes

- In `appendices/app_global_convergence.tex:2003-2011`,
  the printed product runs over `i = N..t+1` with `q_t^2 / q_N^2`; `lyapVNAG_sub_minimizer_le`
  proves the shifted `\bar{L}` bound `∏ i ∈ Icc (T + 1) (t + 1)` with `q_{T-1}^2`.
  See `Papers/arxiv_2506_13033/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2506_13033

noncomputable section

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace BigOperators

/-! ### Lyapunov Functions and Auxiliary Coefficients -/

section Definitions

/-- Common GD/NAG Lyapunov function (constant-`\bar{L}` analogue of `\eqref{def:sm-gc-Lyap1}`):
`W(x, y) = f y - f (minimizer f) + (m / 2) * ‖x + √κBar • (x - y) - minimizer f‖ ^ 2`. -/
def lyapW {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m κBar : ℝ) (s : E × E) : ℝ :=
  f s.2 - f (minimizer f) + m / 2 * ‖s.1 + Real.sqrt κBar • (s.1 - s.2) - minimizer f‖ ^ 2

theorem lyapW_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m κBar : ℝ) (s : E × E) :
    lyapW f m κBar s = f s.2 - f (minimizer f) +
      m / 2 * ‖s.1 + Real.sqrt κBar • (s.1 - s.2) - minimizer f‖ ^ 2 := by rfl

@[simp, grind =]
theorem lyapW_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (m κBar : ℝ) (x y : E) :
    lyapW f m κBar (x, y) =
      f y - f (minimizer f) + m / 2 * ‖x + Real.sqrt κBar • (x - y) - minimizer f‖ ^ 2 := by rfl

/-- Auxiliary Lyapunov term (constant-`\bar{L}` analogue of `\eqref{def:sm-gc-Lyap2}`):
`U(x, y) = f y - f (minimizer f) + (LBar / 2) * ‖y - minimizer f‖ ^ 2`. -/
def lyapU {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LBar : ℝ) (s : E × E) : ℝ :=
  f s.2 - f (minimizer f) + LBar / 2 * ‖s.2 - minimizer f‖ ^ 2

theorem lyapU_def {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LBar : ℝ) (s : E × E) :
    lyapU f LBar s = f s.2 - f (minimizer f) + LBar / 2 * ‖s.2 - minimizer f‖ ^ 2 := by rfl

@[simp, grind =]
theorem lyapU_apply {E : Type*} [NormedAddCommGroup E]
    (f : E → ℝ) (LBar : ℝ) (x y : E) :
    lyapU f LBar (x, y) = f y - f (minimizer f) + LBar / 2 * ‖y - minimizer f‖ ^ 2 := by rfl

/-- Convex combination parameter `\alpha_t = \beta_t / \theta` (constant-`\bar{L}` analogue of
`\eqref{def:sm-gc-Lyapgd}`), returning `1` in the degenerate `LBar = m` limit. -/
def nagAlpha (LBar m mt : ℝ) : ℝ :=
  if LBar = m then 1 else nagFreeMomentum LBar mt / nagFreeMomentum LBar m

theorem nagAlpha_def (LBar m mt : ℝ) :
    nagAlpha LBar m mt =
      if LBar = m then 1 else nagFreeMomentum LBar mt / nagFreeMomentum LBar m := by rfl

@[simp]
theorem nagAlpha_of_ne {LBar m : ℝ} (hne : LBar ≠ m) (mt : ℝ) :
    nagAlpha LBar m mt = nagFreeMomentum LBar mt / nagFreeMomentum LBar m := by
  rw [nagAlpha_def]; split_ifs with h
  · exact (hne h).elim
  · rfl

@[simp]
theorem nagAlpha_self (LBar mt : ℝ) : nagAlpha LBar LBar mt = 1 := by
  rw [nagAlpha_def]; split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- Complementary weight `\bar{\alpha}_{t-1}` (constant-`\bar{L}` `\eqref{def:sm-gc-Lyapgd}`),
equal to `1 - \alpha_0` for `t = 0` and `1 - \alpha_{t-1}` for `t ≥ 1`. -/
def nagAlphaBar (LBar m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - nagAlpha LBar m (if t = 0 then mEst 0 else mEst (t - 1))

theorem nagAlphaBar_def (LBar m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) :
    nagAlphaBar LBar m mEst t =
      1 - nagAlpha LBar m (if t = 0 then mEst 0 else mEst (t - 1)) := by rfl

@[simp]
theorem nagAlphaBar_zero (LBar m : ℝ) (mEst : ℕ → ℝ) :
    nagAlphaBar LBar m mEst 0 = 1 - nagAlpha LBar m (mEst 0) := by rw [nagAlphaBar_def]; simp

@[simp]
theorem nagAlphaBar_succ (LBar m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) :
    nagAlphaBar LBar m mEst (t + 1) = 1 - nagAlpha LBar m (mEst t) := by rw [nagAlphaBar_def]; simp

/-- Case 1 Lyapunov function (constant-`\bar{L}` analogue of `\eqref{def:sm-gc-Lyapgd}`):
`V^{GD}_t(s) = W(s) + (\bar{\alpha}_{t-1} / √(LBar / m)) * U(s)`. -/
def lyapVGD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) (s : E × E) : ℝ :=
  lyapW f m (LBar / m) s + nagAlphaBar LBar m mEst t / Real.sqrt (LBar / m) * lyapU f LBar s

theorem lyapVGD_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVGD f LBar m mEst t s = lyapW f m (LBar / m) s +
      nagAlphaBar LBar m mEst t / Real.sqrt (LBar / m) * lyapU f LBar s := by rfl

@[simp, grind =]
theorem lyapVGD_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar m : ℝ) (mEst : ℕ → ℝ) (t : ℕ) (x y : E) :
    lyapVGD f LBar m mEst t (x, y) = lyapW f m (LBar / m) (x, y) +
      nagAlphaBar LBar m mEst t / Real.sqrt (LBar / m) * lyapU f LBar (x, y) := by rfl

/-- Time-indexed accelerated rate increment `\hat{\delta}^{\mathrm{ACC}}_t`
(constant-`\bar{L}` analogue of `\eqref{def:sm-gc-Lyapacc-deltahat}`). -/
def hatDeltaNAG (LBar : ℝ) (mEst : ℕ → ℝ) (t : ℕ) : ℝ :=
  rateIncr (Real.sqrt (LBar / (if t = 0 then mEst 0 else mEst (t - 1))))

theorem hatDeltaNAG_def (LBar : ℝ) (mEst : ℕ → ℝ) (t : ℕ) :
    hatDeltaNAG LBar mEst t =
      rateIncr (Real.sqrt (LBar / (if t = 0 then mEst 0 else mEst (t - 1)))) := by rfl

@[simp]
theorem hatDeltaNAG_zero (LBar : ℝ) (mEst : ℕ → ℝ) :
    hatDeltaNAG LBar mEst 0 = rateIncr (Real.sqrt (LBar / mEst 0)) := by rw [hatDeltaNAG_def]; simp

@[simp]
theorem hatDeltaNAG_succ (LBar : ℝ) (mEst : ℕ → ℝ) (t : ℕ) :
    hatDeltaNAG LBar mEst (t + 1) = rateIncr (Real.sqrt (LBar / mEst t)) := by
  rw [hatDeltaNAG_def]; simp

/-- Case 2 accelerated Lyapunov (constant-`\bar{L}` analogue of `\eqref{def:sm-gc-Lyapacc}`). -/
def lyapVNAG {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar : ℝ) (mEst : ℕ → ℝ) (t : ℕ) (s : E × E) : ℝ :=
  let mPrev := if t = 0 then mEst 0 else mEst (t - 1)
  lyapW f mPrev (LBar / mPrev) s

theorem lyapVNAG_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar : ℝ) (mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVNAG f LBar mEst t s =
      let mPrev := if t = 0 then mEst 0 else mEst (t - 1)
      lyapW f mPrev (LBar / mPrev) s := by rfl

@[simp]
theorem lyapVNAG_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar : ℝ) (mEst : ℕ → ℝ) (s : E × E) :
    lyapVNAG f LBar mEst 0 s = lyapW f (mEst 0) (LBar / mEst 0) s := by rw [lyapVNAG_def]; simp

@[simp]
theorem lyapVNAG_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (LBar : ℝ) (mEst : ℕ → ℝ) (t : ℕ) (s : E × E) :
    lyapVNAG f LBar mEst (t + 1) s = lyapW f (mEst t) (LBar / mEst t) s := by
  rw [lyapVNAG_def]; simp

end Definitions

section GlobalConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Helper Algebraic & Nonnegativity Facts -/

private theorem lyapW_nonneg [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {m' : ℝ} (hm' : 0 ≤ m') (κBar : ℝ) (s : E × E) :
    0 ≤ lyapW f m' κBar s := by
  rw [lyapW_def]; linarith [hf.sub_minimizer_nonneg s.2,
    show 0 ≤ m' / 2 * ‖s.1 + Real.sqrt κBar • (s.1 - s.2) - minimizer f‖ ^ 2 by positivity]

private theorem lyapU_nonneg [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hLBar : 0 ≤ LBar) (s : E × E) :
    0 ≤ lyapU f LBar s := by
  rw [lyapU_def]; linarith [hf.sub_minimizer_nonneg s.2,
    show 0 ≤ LBar / 2 * ‖s.2 - minimizer f‖ ^ 2 by positivity]

private theorem nagFreeMomentum_pos_of_lt {LBar m : ℝ} (hm : 0 < m) (hgt : m < LBar) :
    0 < nagFreeMomentum LBar m := by
  rw [nagFreeMomentum_def]; exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hgt))
    (add_pos (Real.sqrt_pos.mpr (hm.trans hgt)) (Real.sqrt_pos.mpr hm))

private theorem gdRate_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ gdRate z := by
  rw [gdRate_apply]; exact div_nonneg (sub_nonneg.mpr hz) (zero_lt_one.trans_le hz).le

private theorem gdRate_le_one {z : ℝ} (hz : 1 ≤ z) : gdRate z ≤ 1 := by
  rw [gdRate_apply, div_le_one (zero_lt_one.trans_le hz)]; linarith

private theorem gdRate_le_of_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : gdRate a ≤ gdRate b := by
  rw [gdRate_apply, gdRate_apply,
    div_le_div_iff₀ (zero_lt_one.trans_le ha) (zero_lt_one.trans_le (ha.trans hab))]; nlinarith

private theorem rateIncr_pos {z : ℝ} (hz : 1 < z) : 0 < rateIncr z := by
  rw [rateIncr_apply]; exact one_div_pos.mpr (sub_pos.mpr hz)

private theorem nagAlpha_mem_Icc {LBar m mt : ℝ} (hm : 0 < m) (hgt : m < LBar)
    (hm_le : m ≤ mt) (hmt_le : mt ≤ LBar) : nagAlpha LBar m mt ∈ Icc (0 : ℝ) 1 := by
  rw [nagAlpha_of_ne (ne_of_gt hgt)]
  have hθ_pos := nagFreeMomentum_pos_of_lt hm hgt
  refine ⟨div_nonneg (nagFreeMomentum_nonneg hmt_le) hθ_pos.le, ?_⟩
  rw [div_le_one hθ_pos, nagFreeMomentum_def, nagFreeMomentum_def]
  have hd1 : 0 < Real.sqrt LBar + Real.sqrt mt :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (hm.trans_le hm_le))
  have hd2 : 0 < Real.sqrt LBar + Real.sqrt m :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hm)
  rw [div_le_div_iff₀ hd1 hd2]; nlinarith [Real.sqrt_nonneg LBar, Real.sqrt_le_sqrt hm_le]

private theorem norm_convex_comb_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (hab : a + b = 1) (u v : V) :
    ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
  have h1 : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have ha : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb : b ^ 2 = b - a * b := by linear_combination b * hab
  rw [h1, h2, ha, hb]; ring

private theorem lyapW_comb_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (κBar : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (s₁ s₂ : E × E) :
    lyapW f m κBar (a • s₁ + b • s₂) ≤ a * lyapW f m κBar s₁ + b * lyapW f m κBar s₂ := by
  rw [lyapW_def, lyapW_def, lyapW_def]
  have hfc := hf.convexOn.2 (mem_univ s₁.2) (mem_univ s₂.2) ha hb hab
  simp only [smul_eq_mul] at hfc
  have hf_le : f (a • s₁ + b • s₂).2 - f (minimizer f) ≤
      a * (f s₁.2 - f (minimizer f)) + b * (f s₂.2 - f (minimizer f)) := by
    change f (a • s₁.2 + b • s₂.2) - f (minimizer f) ≤ _
    have hconst : (a + b) * f (minimizer f) = f (minimizer f) := by rw [hab, one_mul]
    linarith
  set u := s₁.1 + Real.sqrt κBar • (s₁.1 - s₁.2) - minimizer f
  set v := s₂.1 + Real.sqrt κBar • (s₂.1 - s₂.2) - minimizer f
  have hvec : (a • s₁ + b • s₂).1 + Real.sqrt κBar • ((a • s₁ + b • s₂).1 -
      (a • s₁ + b • s₂).2) - minimizer f = a • u + b • v := by
    change (a • s₁.1 + b • s₂.1) + Real.sqrt κBar • ((a • s₁.1 + b • s₂.1) -
      (a • s₁.2 + b • s₂.2)) - minimizer f = a • u + b • v
    have hm1 : minimizer f = (a + b) • minimizer f := by rw [hab, one_smul]
    conv_lhs => rhs; rw [hm1]
    simp only [u, v, smul_sub, smul_add, smul_smul]; module
  rw [hvec, norm_convex_comb_sq a b hab u v]
  have hm : 0 ≤ m := hf.strong_pos.le
  nlinarith [show 0 ≤ m / 2 * (a * b * ‖u - v‖ ^ 2) by positivity]

/-- Convexity of the common GD/NAG Lyapunov function `lyapW` on `E × E`. -/
theorem convexOn_lyapW [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (κBar : ℝ) :
    ConvexOn ℝ univ (lyapW f m κBar) :=
  ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ by
    simpa only [smul_eq_mul] using lyapW_comb_le hf κBar ha hb hab s₁ s₂⟩

private theorem half_norm_sub_le_quad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C r : ℝ} (hC : 1 < C) (hCr : C * r ^ 2 ≤ (C - 1) ^ 2) (B w : V) :
    (1 / 2 : ℝ) * ‖B - r • w‖ ^ 2 ≤
      C * ((1 / 2 : ℝ) * ‖B‖ ^ 2) + (C - 1) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) := by
  have hC1 : 0 < C - 1 := sub_pos.mpr hC
  have hsq1 : 0 < Real.sqrt (C - 1) := Real.sqrt_pos.mpr hC1
  have hnonneg : 0 ≤ ‖Real.sqrt (C - 1) • B + (r / Real.sqrt (C - 1)) • w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hsq1.le, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, div_pow, Real.sq_sqrt hC1.le,
    inner_smul_left, inner_smul_right] at hnonneg
  simp only [conj_trivial] at hnonneg
  have hcross : Real.sqrt (C - 1) * (r / Real.sqrt (C - 1)) = r := mul_div_cancel₀ _ hsq1.ne'
  have h2 : 2 * (Real.sqrt (C - 1) * (r / Real.sqrt (C - 1) * ⟪B, w⟫_ℝ)) = 2 * r * ⟪B, w⟫_ℝ := by
    linear_combination 2 * ⟪B, w⟫_ℝ * hcross
  have hcoef : r ^ 2 / (C - 1) ≤ C - 1 - r ^ 2 := by rw [div_le_iff₀ hC1]; nlinarith
  have hBr : ‖B - r • w‖ ^ 2 = ‖B‖ ^ 2 - 2 * r * ⟪B, w⟫_ℝ + r ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
  have hwn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  nlinarith

private theorem half_mul_norm_add_sqrt_div {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {m' LBar : ℝ} (hm' : 0 < m') (hLBar : 0 ≤ LBar) (u d : V) :
    m' / 2 * ‖u + Real.sqrt (LBar / m') • d‖ ^ 2 =
      (1 / 2 : ℝ) * ‖Real.sqrt m' • u + Real.sqrt LBar • d‖ ^ 2 := by
  have hvec : Real.sqrt m' • (u + Real.sqrt (LBar / m') • d) =
      Real.sqrt m' • u + Real.sqrt LBar • d := by
    rw [smul_add, smul_smul, Real.sqrt_div hLBar, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm').ne']
  have hnorm : ‖Real.sqrt m' • (u + Real.sqrt (LBar / m') • d)‖ ^ 2 =
      m' * ‖u + Real.sqrt (LBar / m') • d‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hm'.le]
  rw [← hvec, hnorm]; ring

private theorem norm_y_sq_of_func_sub_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {C : ℝ} (y : E) (hfc : f y - f (minimizer f) ≤ C) :
    ‖y - minimizer f‖ ^ 2 ≤ 2 / m * C := by
  have hm_pos : 0 < m := hf.strong_pos
  have hsc := hf.half_mul_norm_sub_minimizer_sq_le y
  calc ‖y - minimizer f‖ ^ 2 = (2 / m) * (m / 2 * ‖y - minimizer f‖ ^ 2) := by
        field_simp [hm_pos.ne']
    _ ≤ (2 / m) * (f y - f (minimizer f)) := mul_le_mul_of_nonneg_left hsc (by positivity)
    _ ≤ 2 / m * C := mul_le_mul_of_nonneg_left hfc (by positivity)

private theorem norm_extrap_sub_minimizer_le_of_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {LBar mt A r : ℝ}
    (hm_t_pos : 0 < mt) (hm_t_le : mt ≤ LBar) (hA : 0 ≤ A) (hr_nn : 0 ≤ r) (hr_le1 : r ≤ 1)
    {yCur yNext xStar x₀ : V} {t : ℕ}
    (hyCur : ‖yCur - xStar‖ ^ 2 ≤ 4 * A * r ^ t * ‖x₀ - xStar‖ ^ 2)
    (hyNext : ‖yNext - xStar‖ ^ 2 ≤ 4 * A * r ^ (t + 1) * ‖x₀ - xStar‖ ^ 2) :
    ‖nagFreeExtrapStep LBar mt yNext yCur - xStar‖ ≤
      6 * Real.sqrt A * (Real.sqrt r) ^ t * ‖x₀ - xStar‖ := by
  set β := nagFreeMomentum LBar mt
  have hβ_nn : 0 ≤ β := nagFreeMomentum_nonneg hm_t_le
  have hβ_lt : β < 1 := nagFreeMomentum_lt_one LBar hm_t_pos
  have htri : ‖nagFreeExtrapStep LBar mt yNext yCur - xStar‖ ≤
      2 * ‖yNext - xStar‖ + ‖yCur - xStar‖ := by
    rw [show nagFreeExtrapStep LBar mt yNext yCur - xStar =
      (1 + β) • (yNext - xStar) - β • (yCur - xStar) by rw [nagFreeExtrapStep_apply]; module]
    have h1 := norm_sub_le ((1 + β) • (yNext - xStar)) (β • (yCur - xStar))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hβ_nn] at h1
    have h2 : (1 + β) * ‖yNext - xStar‖ ≤ 2 * ‖yNext - xStar‖ := by gcongr; linarith
    have h3 : β * ‖yCur - xStar‖ ≤ ‖yCur - xStar‖ := mul_le_of_le_one_left (norm_nonneg _) hβ_lt.le
    linarith
  have hpow_le : r ^ (t + 1) ≤ r ^ t := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hr_nn t) hr_le1
  set B := 2 * Real.sqrt A * (Real.sqrt r) ^ t * ‖x₀ - xStar‖
  have hB_nn : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = 4 * A * r ^ t * ‖x₀ - xStar‖ ^ 2 := by
    dsimp [B]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm t 2, pow_mul,
      Real.sq_sqrt hA, Real.sq_sqrt hr_nn]; ring
  have hyNext' : ‖yNext - xStar‖ ^ 2 ≤ B ^ 2 := by
    rw [hB_sq]; exact hyNext.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (sq_nonneg _))
  have h1 : ‖yNext - xStar‖ ≤ B := by
    simpa [abs_of_nonneg (norm_nonneg _)] using (abs_le_of_sq_le_sq' hyNext' hB_nn).2
  have h2 : ‖yCur - xStar‖ ≤ B := by
    simpa [abs_of_nonneg (norm_nonneg _)] using (abs_le_of_sq_le_sq' (hB_sq ▸ hyCur) hB_nn).2
  dsimp [B] at h1 h2; linarith

/-! ### Case 1 (`m_t ≥ m`): Descent Lemmas and Global Convergence -/

private theorem descent_step_func_and_sq_bounds [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar) (x : E) :
    (f (nagFreeDescentStep f LBar x) - f x ≤ -(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2) ∧
      (f x - f (minimizer f) ≤ ⟪∇ f x, x - minimizer f⟫_ℝ - m / 2 * ‖x - minimizer f‖ ^ 2) ∧
      (‖nagFreeDescentStep f LBar x - minimizer f‖ ^ 2 =
        ‖x - minimizer f‖ ^ 2 - 2 / LBar * ⟪∇ f x, x - minimizer f⟫_ℝ +
          LBar⁻¹ ^ 2 * ‖∇ f x‖ ^ 2) := by
  have hLBar_pos : 0 < LBar := hf.strong_pos.trans hgt
  refine ⟨by simpa [nagFreeDescentStep_apply] using hf.descent_step_sub_le hL x, ?_, ?_⟩
  · have h := hf.strong_le x (minimizer f)
    rw [show minimizer f - x = -(x - minimizer f) by abel, inner_neg_right, norm_neg] at h
    linarith
  · have hz : nagFreeDescentStep f LBar x - minimizer f = (x - minimizer f) - LBar⁻¹ • ∇ f x := by
      rw [nagFreeDescentStep_apply]; abel
    rw [hz, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLBar_pos.le),
      inner_smul_right, real_inner_comm (x - minimizer f) (∇ f x)]; ring

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyap1-descent-GD}`: gradient-descent
Lyapunov decrease for `lyapW` from `(x, x)` to `(yNext, yNext)`. -/
theorem lyapW_descent_gd [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar) (x : E) :
    (1 + rateIncr (LBar / m)) *
        lyapW f m (LBar / m) (nagFreeDescentStep f LBar x, nagFreeDescentStep f LBar x) -
        lyapW f m (LBar / m) (x, x) ≤ -(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2 := by
  set yNext := nagFreeDescentStep f LBar x
  set xStar := minimizer f
  set κBar := LBar / m
  set δ := rateIncr κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  have hκ_gt : 1 < κBar := (one_lt_div hm_pos).mpr hgt
  have hδ_pos : 0 < δ := rateIncr_pos hκ_gt
  obtain ⟨hdl, hsc, hyn_sq⟩ := descent_step_func_and_sq_bounds hf hL hgt x
  have hf_bound : (1 + δ) * (f yNext - f xStar) - (f x - f xStar) ≤
      -((1 + δ) / (2 * LBar)) * ‖∇ f x‖ ^ 2 +
        δ * ⟪∇ f x, x - xStar⟫_ℝ - δ * (m / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdl (by linarith : 0 ≤ 1 + δ)
    have h2 := mul_le_mul_of_nonneg_left hsc hδ_pos.le
    linarith [show (1 + δ) * (-(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2) =
      -((1 + δ) / (2 * LBar)) * ‖∇ f x‖ ^ 2 by ring]
  have h1δ_mul : (1 + δ) * (1 - 1 / κBar) = 1 := by
    rw [show δ = rateIncr κBar from rfl, rateIncr_apply]
    field_simp [show κBar - 1 ≠ 0 by linarith, show κBar ≠ 0 by linarith]; ring
  have h1δ_div : (1 + δ) / κBar = δ := by
    rw [show δ = rateIncr κBar from rfl, rateIncr_apply]
    field_simp [show κBar - 1 ≠ 0 by linarith, show κBar ≠ 0 by linarith]; ring
  have hcoeff_g : -((1 + δ) / (2 * LBar)) + (1 + δ) * (m / 2) * LBar⁻¹ ^ 2 = -(1 / (2 * LBar)) := by
    have h1 : -((1 + δ) / (2 * LBar)) + (1 + δ) * (m / 2) * LBar⁻¹ ^ 2 =
        -((1 + δ) * (1 - 1 / κBar)) / (2 * LBar) := by
      dsimp [κBar]; field_simp [hLBar_pos.ne', hm_pos.ne']; ring
    rw [h1, h1δ_mul]; ring
  have hcoeff_in : δ - (1 + δ) * (m / 2) * (2 / LBar) = 0 := by
    have h1 : δ - (1 + δ) * (m / 2) * (2 / LBar) = δ - (1 + δ) / κBar := by
      dsimp [κBar]; field_simp [hLBar_pos.ne', hm_pos.ne']
    rw [h1, h1δ_div]; ring
  rw [lyapW_apply, lyapW_apply]
  simp only [sub_self, smul_zero, add_zero]
  change (1 + δ) * (f yNext - f xStar + m / 2 * ‖yNext - xStar‖ ^ 2) -
    (f x - f xStar + m / 2 * ‖x - xStar‖ ^ 2) ≤ -(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2
  rw [hyn_sq]
  linear_combination hf_bound + ‖∇ f x‖ ^ 2 * hcoeff_g + ⟪∇ f x, x - xStar⟫_ℝ * hcoeff_in

/-- Stronger form of constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyap1-descent-N}`:
Nesterov Lyapunov decrease for `lyapW`, yielding `≤ -(m / 2) * √(LBar / m) * ‖x - y‖ ^ 2`. -/
theorem lyapW_descent_nag_strong [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar) (x y : E) :
    (1 + rateIncr (Real.sqrt (LBar / m))) *
        lyapW f m (LBar / m)
          (nagFreeExtrapStep LBar m (nagFreeDescentStep f LBar x) y,
            nagFreeDescentStep f LBar x) -
        lyapW f m (LBar / m) (x, y) ≤ -(m / 2) * Real.sqrt (LBar / m) * ‖x - y‖ ^ 2 := by
  set yNext := nagFreeDescentStep f LBar x
  set xNext := nagFreeExtrapStep LBar m yNext y
  set xStar := minimizer f
  set κBar := LBar / m
  set s := Real.sqrt κBar
  set δ := rateIncr s
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  have hκ_pos : 0 < κBar := div_pos hLBar_pos hm_pos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hκ_pos
  have hs_gt : 1 < s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hm_pos).mpr hgt)
  have hs_sq : s ^ 2 = κBar := Real.sq_sqrt hκ_pos.le
  have hδ_pos : 0 < δ := rateIncr_pos hs_gt
  obtain ⟨hdl, hsc, _⟩ := descent_step_func_and_sq_bounds hf hL hgt x
  have hcvx : f x - f y ≤ ⟪∇ f x, x - y⟫_ℝ := by
    have h := hf.convex_tangent_le x y
    rw [show y - x = -(x - y) by abel, inner_neg_right] at h; linarith
  have hf_bound : (1 + δ) * (f yNext - f xStar) - (f y - f xStar) ≤
      -((1 + δ) / (2 * LBar)) * ‖∇ f x‖ ^ 2 + ⟪∇ f x, x - y⟫_ℝ +
        δ * ⟪∇ f x, x - xStar⟫_ℝ - δ * (m / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdl (by linarith : 0 ≤ 1 + δ)
    have h3 := mul_le_mul_of_nonneg_left hsc hδ_pos.le
    linarith [show (1 + δ) * (-(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2) =
      -((1 + δ) / (2 * LBar)) * ‖∇ f x‖ ^ 2 by ring]
  set θ := nagFreeMomentum LBar m
  have hθ1 : θ * (1 + s) = s - 1 := by
    rw [show θ = nagFreeMomentum LBar m from rfl, nagFreeMomentum_eq_div_cond hLBar_pos.le hm_pos]
    field_simp [show s + 1 ≠ 0 by linarith]; ring
  have hz_next : xNext + s • (xNext - yNext) - xStar =
      -(s / LBar) • ∇ f x + (s - 1) • (x - y) + (x - xStar) := by
    have hxNext : xNext = yNext + θ • (yNext - y) := nagFreeExtrapStep_apply LBar m yNext y
    have hyNext : yNext = x - LBar⁻¹ • ∇ f x := nagFreeDescentStep_apply f LBar x
    have h1 : xNext + s • (xNext - yNext) - xStar =
        (yNext - xStar) + (θ * (1 + s)) • (yNext - y) := by rw [hxNext]; module
    rw [h1, hθ1, hyNext, show -(s / LBar) = -(1 + (s - 1)) * LBar⁻¹ by ring]; module
  set g := ∇ f x
  set u := x - y
  set v := x - xStar
  have hz_next_sq : ‖xNext + s • (xNext - yNext) - xStar‖ ^ 2 =
      (s / LBar) ^ 2 * ‖g‖ ^ 2 - 2 * (s / LBar) * (s - 1) * ⟪g, u⟫_ℝ -
        2 * (s / LBar) * ⟪g, v⟫_ℝ + (s - 1) ^ 2 * ‖u‖ ^ 2 + 2 * (s - 1) * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [hz_next, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_neg,
      Real.norm_of_nonneg (div_pos hs_pos hLBar_pos).le,
      Real.norm_of_nonneg (by linarith : 0 ≤ s - 1), mul_pow, mul_pow, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have hz_cur_sq : ‖x + s • u - xStar‖ ^ 2 = ‖v‖ ^ 2 + 2 * s * ⟪u, v⟫_ℝ + s ^ 2 * ‖u‖ ^ 2 := by
    rw [show x + s • u - xStar = v + s • u by dsimp [v]; abel, norm_add_sq_real, inner_smul_right,
      norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, real_inner_comm v u]; ring
  have h1δ_s1 : (1 + δ) * (s - 1) = s := by
    rw [show δ = rateIncr s from rfl, rateIncr_apply]; field_simp [show s - 1 ≠ 0 by linarith]; ring
  have h1δ_s : 1 + δ = s / (s - 1) := by
    rw [show δ = rateIncr s from rfl, rateIncr_apply]; field_simp [show s - 1 ≠ 0 by linarith]; ring
  have hm_eq : m = LBar / s ^ 2 := by rw [hs_sq]; dsimp [κBar]; field_simp [hm_pos.ne']
  have h_g_sq : (1 + δ) * (m / 2) * (s / LBar) ^ 2 = (1 + δ) / (2 * LBar) := by
    rw [hm_eq]; field_simp [hs_pos.ne', hLBar_pos.ne']
  have h_gu : (1 + δ) * (m / 2) * (2 * (s / LBar) * (s - 1)) = 1 := by
    rw [hm_eq, show (1 + δ) * (LBar / s ^ 2 / 2) * (2 * (s / LBar) * (s - 1)) =
      ((1 + δ) * (s - 1)) * (LBar / s ^ 2 * (s / LBar)) by ring, h1δ_s1]
    field_simp [hs_pos.ne', hLBar_pos.ne']
  have h_gv : (1 + δ) * (m / 2) * (2 * (s / LBar)) = δ := by
    rw [hm_eq, h1δ_s]; dsimp [δ]; rw [rateIncr_apply]
    field_simp [hs_pos.ne', hLBar_pos.ne', show s - 1 ≠ 0 by linarith]
  have h_u_sq : (1 + δ) * (s - 1) ^ 2 - s ^ 2 = -s := by nlinarith [h1δ_s1]
  have h_uv : (1 + δ) * (2 * (s - 1)) - 2 * s = 0 := by linarith [h1δ_s1]
  rw [lyapW_apply, lyapW_apply]
  change (1 + δ) * (f yNext - f xStar + m / 2 * ‖xNext + s • (xNext - yNext) - xStar‖ ^ 2) -
      (f y - f xStar + m / 2 * ‖x + s • u - xStar‖ ^ 2) ≤ -(m / 2) * s * ‖u‖ ^ 2
  rw [hz_next_sq, hz_cur_sq]
  linear_combination hf_bound + ‖g‖ ^ 2 * h_g_sq - ⟪g, u⟫_ℝ * h_gu - ⟪g, v⟫_ℝ * h_gv +
    (m / 2 * ‖u‖ ^ 2) * h_u_sq + (m / 2 * ⟪u, v⟫_ℝ) * h_uv

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyap1-descent-N}`: Nesterov Lyapunov
decrease for `lyapW`. -/
theorem lyapW_descent_nag [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar) (x y : E) :
    (1 + rateIncr (Real.sqrt (LBar / m))) *
        lyapW f m (LBar / m)
          (nagFreeExtrapStep LBar m (nagFreeDescentStep f LBar x) y,
            nagFreeDescentStep f LBar x) -
        lyapW f m (LBar / m) (x, y) ≤ 0 := by
  have hm : 0 ≤ m := hf.strong_pos.le
  linarith [lyapW_descent_nag_strong hf hL hgt x y,
    show 0 ≤ m / 2 * Real.sqrt (LBar / m) * ‖x - y‖ ^ 2 by positivity]

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyap2-descent}`: one-step evolution bound
for the auxiliary Lyapunov term `lyapU` when `yNext = nagFreeDescentStep f LBar x`. -/
theorem lyapU_descent [CompleteSpace E] {L m : ℝ} {f : E → ℝ} (hf : IsSmoothStronglyConvex L m f)
    {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar) (x xNext y : E) :
    (1 + rateIncr (LBar / m)) * lyapU f LBar (xNext, nagFreeDescentStep f LBar x) -
        lyapU f LBar (x, y) ≤
      LBar * ⟪x - y, x - minimizer f⟫_ℝ - LBar / 2 * ‖x - y‖ ^ 2 := by
  set yNext := nagFreeDescentStep f LBar x
  set xStar := minimizer f
  set κBar := LBar / m
  set δ := rateIncr κBar
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  have h1δ_nonneg : 0 ≤ 1 + δ := by linarith [rateIncr_pos ((one_lt_div hm_pos).mpr hgt)]
  have hy_nn : 0 ≤ f y - f xStar := hf.sub_minimizer_nonneg y
  obtain ⟨hdl, hsc, hy_next_sq⟩ := descent_step_func_and_sq_bounds hf hL hgt x
  have hf_bound : (1 + δ) * (f yNext - f xStar) - (f y - f xStar) ≤
      -((1 + δ) / (2 * LBar)) * ‖∇ f x‖ ^ 2 + (1 + δ) * ⟪∇ f x, x - xStar⟫_ℝ -
        (1 + δ) * (m / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdl h1δ_nonneg
    have h2 := mul_le_mul_of_nonneg_left hsc h1δ_nonneg
    linarith [show (1 + δ) * (-(1 / (2 * LBar)) * ‖∇ f x‖ ^ 2) =
      -((1 + δ) / (2 * LBar)) * ‖∇ f x‖ ^ 2 by ring]
  have h1δ_m : (1 + δ) * (m / 2) = δ * (LBar / 2) := by
    rw [show δ = rateIncr κBar from rfl, rateIncr_apply]
    dsimp [κBar]; field_simp [show LBar - m ≠ 0 by linarith, show m ≠ 0 by linarith]; ring
  have hy_cur_sq : ‖y - xStar‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪x - y, x - xStar⟫_ℝ + ‖x - xStar‖ ^ 2 := by
    rw [show y - xStar = (x - xStar) - (x - y) by abel, norm_sub_sq_real,
      real_inner_comm (x - xStar) (x - y)]; ring
  rw [lyapU_apply, lyapU_apply, hy_next_sq, hy_cur_sq]
  have h_g' : (1 + δ) * (LBar / 2) * LBar⁻¹ ^ 2 = (1 + δ) / (2 * LBar) := by
    field_simp [hLBar_pos.ne']
  have h_gx' : (1 + δ) * (LBar / 2) * (2 / LBar) = 1 + δ := by field_simp [hLBar_pos.ne']
  have h_x' : (1 + δ) * (LBar / 2) - LBar / 2 = (1 + δ) * (m / 2) := by linarith [h1δ_m]
  have e1 : (1 + δ) * (LBar / 2 * (LBar⁻¹ ^ 2 * ‖∇ f x‖ ^ 2)) =
      (1 + δ) / (2 * LBar) * ‖∇ f x‖ ^ 2 := by linear_combination ‖∇ f x‖ ^ 2 * h_g'
  have e2 : (1 + δ) * (LBar / 2 * (2 / LBar * ⟪∇ f x, x - minimizer f⟫_ℝ)) =
      (1 + δ) * ⟪∇ f x, x - minimizer f⟫_ℝ := by
    linear_combination ⟪∇ f x, x - minimizer f⟫_ℝ * h_gx'
  have e3 : (1 + δ) * (LBar / 2 * ‖x - minimizer f‖ ^ 2) - LBar / 2 * ‖x - minimizer f‖ ^ 2 =
      (1 + δ) * (m / 2) * ‖x - minimizer f‖ ^ 2 := by
    linear_combination ‖x - minimizer f‖ ^ 2 * h_x'
  dsimp [xStar] at hf_bound ⊢
  linarith [hf_bound, e1, e2, e3]

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-bar-alpha}`: when `mEst` is
nonincreasing with `mEst 0 ≤ LBar` and `m ≤ mEst t`, `lyapVGD` is nonnegative at every
`t' ≤ t` and `nagAlphaBar` is antitone. -/
theorem lyapVGD_nonneg_and_antitone_nagAlphaBar [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hgt : m < LBar) {mEst : ℕ → ℝ}
    (hant : Antitone mEst) (hm0_le : mEst 0 ≤ LBar) {t : ℕ} (hm_ge : m ≤ mEst t) :
    (∀ t' ≤ t, ∀ s : E × E, 0 ≤ lyapVGD f LBar m mEst t' s) ∧
      Antitone (nagAlphaBar LBar m mEst) := by
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  refine ⟨fun t' ht' s ↦ ?_, fun a b hab ↦ ?_⟩
  · set k := if t' = 0 then 0 else t' - 1
    have hk_le : k ≤ t := by dsimp [k]; split_ifs <;> omega
    have hα := nagAlpha_mem_Icc hm_pos hgt (hm_ge.trans (hant hk_le))
      ((hant (Nat.zero_le k)).trans hm0_le)
    have hαBar_nn : 0 ≤ nagAlphaBar LBar m mEst t' := by
      rw [nagAlphaBar_def]; dsimp [k] at hα
      have hα' : nagAlpha LBar m (if t' = 0 then mEst 0 else mEst (t' - 1)) ∈
          Set.Icc (0 : ℝ) 1 := by split_ifs at hα ⊢ <;> exact hα
      linarith [hα'.2]
    have hmul_nn := mul_nonneg (div_nonneg hαBar_nn (Real.sqrt_nonneg (LBar / m)))
      (lyapU_nonneg hf hLBar_pos.le s)
    rw [lyapVGD_def]; linarith [lyapW_nonneg hf hm_pos.le (LBar / m) s]
  · rw [nagAlphaBar_def, nagAlphaBar_def, nagAlpha_of_ne (ne_of_gt hgt),
      nagAlpha_of_ne (ne_of_gt hgt)]
    set ja := if a = 0 then 0 else a - 1
    set jb := if b = 0 then 0 else b - 1
    have hj : ja ≤ jb := by dsimp [ja, jb]; split_ifs <;> omega
    have hθ_pos := nagFreeMomentum_pos_of_lt hm_pos hgt
    have hβ_le : nagFreeMomentum LBar (mEst ja) ≤ nagFreeMomentum LBar (mEst jb) := by
      rw [nagFreeMomentum_def, nagFreeMomentum_def]
      have hd1 : 0 < Real.sqrt LBar + Real.sqrt (mEst ja) :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hLBar_pos) (Real.sqrt_nonneg _)
      have hd2 : 0 < Real.sqrt LBar + Real.sqrt (mEst jb) :=
        add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hLBar_pos) (Real.sqrt_nonneg _)
      rw [div_le_div_iff₀ hd1 hd2]; nlinarith [Real.sqrt_nonneg LBar, Real.sqrt_le_sqrt (hant hj)]
    have hdiv := div_le_div_of_nonneg_right hβ_le hθ_pos.le
    dsimp [ja, jb] at hdiv; split_ifs at hdiv ⊢ <;> linarith

private theorem lyapW_le_lyapVGD_of_ge [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hgt : m < LBar) {mEst : ℕ → ℝ} {t : ℕ}
    (hmt : m ≤ mEst (if t = 0 then 0 else t - 1)) (hm0_le : mEst 0 ≤ LBar) (hant : Antitone mEst)
    (s : E × E) : lyapW f m (LBar / m) s ≤ lyapVGD f LBar m mEst t s := by
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  have hα_nn : 0 ≤ nagAlphaBar LBar m mEst t := by
    rw [nagAlphaBar_def]; by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte] at hmt ⊢; linarith [(nagAlpha_mem_Icc hm_pos hgt hmt hm0_le).2]
    · simp only [h0, ↓reduceIte] at hmt ⊢
      linarith [(nagAlpha_mem_Icc hm_pos hgt hmt ((hant (Nat.zero_le _)).trans hm0_le)).2]
  have hmul_nn := mul_nonneg (div_nonneg hα_nn (Real.sqrt_nonneg (LBar / m)))
    (lyapU_nonneg hf hLBar_pos.le s)
  rw [lyapVGD_def]; linarith

private theorem lyapVGD_step_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    {k : ℕ} (hmk : m ≤ mEst k) :
    lyapVGD f LBar m mEst (k + 1) (x (k + 1), y (k + 1)) ≤
      gdRate (LBar / m) * lyapVGD f LBar m mEst k (x k, y k) := by
  obtain ⟨_, hy_step, hx_step, hant, hm0_le, _, _, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  set yNext := nagFreeDescentStep f LBar (x k)
  set xNAG := nagFreeExtrapStep LBar m yNext (y k)
  set α := nagAlpha LBar m (mEst k)
  set αBar := 1 - α
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  have hκ_gt : 1 < LBar / m := (one_lt_div hm_pos).mpr hgt
  have hsq_pos : 0 < Real.sqrt (LBar / m) := Real.sqrt_pos.mpr (zero_lt_one.trans hκ_gt)
  have hsq_gt : 1 < Real.sqrt (LBar / m) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ_gt
  have hsq_le_κ : Real.sqrt (LBar / m) ≤ LBar / m := by
    nlinarith [Real.sq_sqrt (zero_lt_one.trans hκ_gt).le]
  have hδGD_le : rateIncr (LBar / m) ≤ rateIncr (Real.sqrt (LBar / m)) := by
    rw [rateIncr_apply, rateIncr_apply]
    exact one_div_le_one_div_of_le (sub_pos.mpr hsq_gt) (by linarith)
  have hα_mem := nagAlpha_mem_Icc hm_pos hgt hmk ((hant (Nat.zero_le k)).trans (hm0_le.trans hL))
  have hα_nn : 0 ≤ α := hα_mem.1
  have hαBar_nn : 0 ≤ αBar := by linarith [hα_mem.2]
  have hα_sum : αBar + α = 1 := by ring
  have hs_comb : (x (k + 1), y (k + 1)) = αBar • (yNext, yNext) + α • (xNAG, yNext) := by
    have hyk : y (k + 1) = yNext := hy_step k
    have hxk : x (k + 1) = nagFreeExtrapStep LBar (mEst k) yNext (y k) := by rw [hx_step k, hyk]
    have hαθ : α * nagFreeMomentum LBar m = nagFreeMomentum LBar (mEst k) := by
      dsimp [α]; rw [nagAlpha_of_ne (ne_of_gt hgt),
        div_mul_cancel₀ _ (nagFreeMomentum_pos_of_lt hm_pos hgt).ne']
    have hx_eq : x (k + 1) = αBar • yNext + α • xNAG := by
      rw [hxk, nagFreeExtrapStep_apply, show xNAG = yNext + nagFreeMomentum LBar m • (yNext - y k)
        from nagFreeExtrapStep_apply LBar m yNext (y k), ← hαθ,
        show αBar • yNext + α • (yNext + nagFreeMomentum LBar m • (yNext - y k)) =
          (αBar + α) • yNext + (α * nagFreeMomentum LBar m) • (yNext - y k) by module,
        hα_sum, one_smul]
    ext
    · exact hx_eq
    · dsimp; rw [hyk, ← add_smul, hα_sum, one_smul]
  have hW_conv := hs_comb ▸ lyapW_comb_le hf (LBar / m) hαBar_nn hα_nn hα_sum
    (yNext, yNext) (xNAG, yNext)
  have hW_NAG := lyapW_descent_nag hf hL hgt (x k) (y k)
  have hW_GD := lyapW_descent_gd hf hL hgt (x k)
  have hW_sGD_gap : lyapW f m (LBar / m) (x k, x k) - lyapW f m (LBar / m) (x k, y k) ≤
      1 / (2 * LBar) * ‖∇ f (x k)‖ ^ 2 -
        Real.sqrt (LBar * m) * ⟪x k - y k, x k - minimizer f⟫_ℝ := by
    have hsc_xy : f (x k) - f (y k) ≤ ⟪∇ f (x k), x k - y k⟫_ℝ - m / 2 * ‖x k - y k‖ ^ 2 := by
      have h := hf.strong_le (x k) (y k)
      rw [show y k - x k = -(x k - y k) by abel, inner_neg_right, norm_neg] at h; linarith
    have hcs_xy : ⟪∇ f (x k), x k - y k⟫_ℝ ≤
        1 / (2 * LBar) * ‖∇ f (x k)‖ ^ 2 + LBar / 2 * ‖x k - y k‖ ^ 2 := by
      have hnn : 0 ≤ ‖∇ f (x k) - LBar • (x k - y k)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hLBar_pos.le, inner_smul_right,
        real_inner_comm (x k - y k) (∇ f (x k))] at hnn
      have hm := mul_le_mul_of_nonneg_left hnn (by positivity : 0 ≤ 1 / (2 * LBar))
      rw [real_inner_comm (∇ f (x k)) (x k - y k)] at hm
      have hc1 : 1 / (2 * LBar) * (2 * (LBar * ⟪∇ f (x k), x k - y k⟫_ℝ)) =
          ⟪∇ f (x k), x k - y k⟫_ℝ := by field_simp [hLBar_pos.ne']
      have hc2 : 1 / (2 * LBar) * ((LBar * ‖x k - y k‖) ^ 2) = LBar / 2 * ‖x k - y k‖ ^ 2 := by
        field_simp [hLBar_pos.ne']
      linarith [mul_zero (1 / (2 * LBar))]
    have hnorm_gap : ‖x k + Real.sqrt (LBar / m) • (x k - x k) - minimizer f‖ ^ 2 -
        ‖x k + Real.sqrt (LBar / m) • (x k - y k) - minimizer f‖ ^ 2 =
        -2 * Real.sqrt (LBar / m) * ⟪x k - y k, x k - minimizer f⟫_ℝ -
          (LBar / m) * ‖x k - y k‖ ^ 2 := by
      rw [show x k + Real.sqrt (LBar / m) • (x k - x k) - minimizer f = x k - minimizer f by
          simp only [sub_self, smul_zero, add_zero],
        show x k + Real.sqrt (LBar / m) • (x k - y k) - minimizer f =
          (x k - minimizer f) + Real.sqrt (LBar / m) • (x k - y k) by abel,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg hsq_pos.le, mul_pow,
        Real.sq_sqrt (zero_lt_one.trans hκ_gt).le, inner_smul_right,
        real_inner_comm (x k - minimizer f) (x k - y k)]; ring
    have hm_sq : m * Real.sqrt (LBar / m) = Real.sqrt (LBar * m) := by
      rw [Real.sqrt_mul hLBar_pos.le, Real.sqrt_div hLBar_pos.le]
      have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; nlinarith [hsq]
    have hm_κ : m / 2 * (LBar / m) = LBar / 2 := by field_simp [hm_pos.ne']
    have hdrop : 0 ≤ m / 2 * ‖x k - y k‖ ^ 2 := by positivity
    have e1 : m / 2 * (-2 * Real.sqrt (LBar / m) * ⟪x k - y k, x k - minimizer f⟫_ℝ) =
        -(Real.sqrt (LBar * m) * ⟪x k - y k, x k - minimizer f⟫_ℝ) := by
      linear_combination -⟪x k - y k, x k - minimizer f⟫_ℝ * hm_sq
    have e2 : m / 2 * (-(LBar / m * ‖x k - y k‖ ^ 2)) = -(LBar / 2 * ‖x k - y k‖ ^ 2) := by
      linear_combination -‖x k - y k‖ ^ 2 * hm_κ
    have e3 : m / 2 * ‖x k + Real.sqrt (LBar / m) • (x k - x k) - minimizer f‖ ^ 2 -
        m / 2 * ‖x k + Real.sqrt (LBar / m) • (x k - y k) - minimizer f‖ ^ 2 =
        -(Real.sqrt (LBar * m) * ⟪x k - y k, x k - minimizer f⟫_ℝ) -
          LBar / 2 * ‖x k - y k‖ ^ 2 := by
      linear_combination (m / 2) * hnorm_gap + e1 + e2
    rw [lyapW_apply, lyapW_apply]; linarith
  have h1δ_pos : 0 < 1 + rateIncr (LBar / m) := by linarith [rateIncr_pos hκ_gt]
  have hW_diff : (1 + rateIncr (LBar / m)) * lyapW f m (LBar / m) (x (k + 1), y (k + 1)) -
      lyapW f m (LBar / m) (x k, y k) ≤
      -(αBar * Real.sqrt (LBar * m) * ⟪x k - y k, x k - minimizer f⟫_ℝ) := by
    have hW_NAG_nn := lyapW_nonneg hf hm_pos.le (LBar / m) (xNAG, yNext)
    have hNAG_term : (1 + rateIncr (LBar / m)) * lyapW f m (LBar / m) (xNAG, yNext) -
        lyapW f m (LBar / m) (x k, y k) ≤ 0 := by
      linarith [hW_NAG, mul_nonpos_of_nonpos_of_nonneg (by linarith :
        rateIncr (LBar / m) - rateIncr (Real.sqrt (LBar / m)) ≤ 0) hW_NAG_nn]
    have hGD_term : (1 + rateIncr (LBar / m)) * lyapW f m (LBar / m) (yNext, yNext) -
        lyapW f m (LBar / m) (x k, y k) ≤
        -(Real.sqrt (LBar * m) * ⟪x k - y k, x k - minimizer f⟫_ℝ) := by
      linarith [hW_GD, hW_sGD_gap]
    have hmul := mul_le_mul_of_nonneg_left hW_conv h1δ_pos.le
    have h1 := mul_le_mul_of_nonneg_left hGD_term hαBar_nn
    have h2 := mul_nonpos_of_nonneg_of_nonpos hα_nn hNAG_term; nlinarith [hα_sum]
  have hU := lyapU_descent hf hL hgt (x k) (x (k + 1)) (y k)
  have hU_scaled : αBar / Real.sqrt (LBar / m) *
      ((1 + rateIncr (LBar / m)) * lyapU f LBar (x (k + 1), y (k + 1)) -
        lyapU f LBar (x k, y k)) ≤
      αBar * Real.sqrt (LBar * m) * ⟪x k - y k, x k - minimizer f⟫_ℝ := by
    have hdrop : 0 ≤ LBar / 2 * ‖x k - y k‖ ^ 2 := by positivity
    have hU' : (1 + rateIncr (LBar / m)) * lyapU f LBar (x (k + 1), y (k + 1)) -
        lyapU f LBar (x k, y k) ≤ LBar * ⟪x k - y k, x k - minimizer f⟫_ℝ := by
      have hyk := hy_step k; rw [hyk]; linarith
    have hmul := mul_le_mul_of_nonneg_left hU' (div_nonneg hαBar_nn hsq_pos.le)
    have hcoef : αBar / Real.sqrt (LBar / m) * LBar = αBar * Real.sqrt (LBar * m) := by
      rw [Real.sqrt_mul hLBar_pos.le, Real.sqrt_div hLBar_pos.le]
      have hsq : Real.sqrt LBar * Real.sqrt LBar = LBar := Real.mul_self_sqrt hLBar_pos.le
      field_simp [(Real.sqrt_pos.mpr hLBar_pos).ne', (Real.sqrt_pos.mpr hm_pos).ne']
      nlinarith [hsq]
    linear_combination hmul + ⟪x k - y k, x k - minimizer f⟫_ℝ * hcoef
  have hV_step1 : (1 + rateIncr (LBar / m)) * lyapVGD f LBar m mEst (k + 1) (x (k + 1), y (k + 1)) ≤
      lyapVGD f LBar m mEst (k + 1) (x k, y k) := by
    rw [lyapVGD_def, lyapVGD_def, nagAlphaBar_succ]
    change (1 + rateIncr (LBar / m)) *
        (lyapW f m (LBar / m) (x (k + 1), y (k + 1)) +
          αBar / Real.sqrt (LBar / m) * lyapU f LBar (x (k + 1), y (k + 1))) ≤
      lyapW f m (LBar / m) (x k, y k) + αBar / Real.sqrt (LBar / m) * lyapU f LBar (x k, y k)
    linarith [hW_diff, hU_scaled]
  have hV_ascent :
      lyapVGD f LBar m mEst (k + 1) (x k, y k) ≤ lyapVGD f LBar m mEst k (x k, y k) := by
    have hle := (lyapVGD_nonneg_and_antitone_nagAlphaBar hf hgt hant (hm0_le.trans hL) hmk).2
      (Nat.le_succ k)
    have hU_nn := lyapU_nonneg hf hLBar_pos.le (x k, y k)
    rw [lyapVGD_def, lyapVGD_def]
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hsq_pos.le) hU_nn]
  have hmul := mul_le_mul_of_nonneg_left (hV_step1.trans hV_ascent) (inv_nonneg.mpr h1δ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ h1δ_pos.ne', one_mul, one_add_rateIncr_inv hκ_gt] at hmul
  exact hmul

/-- Sharper inductive `V^{GD}_t` bound (for all `t : ℕ` when `∀ k < t, m ≤ mEst k`):
`lyapVGD f LBar m mEst t (x t, y t) ≤
  2 * LBar * gdRate (LBar / m) ^ t * ‖x 0 - minimizer f‖ ^ 2`. -/
theorem lyapVGD_le_of_ge [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) (t : ℕ)
    (hm_ge : ∀ k < t, m ≤ mEst k) :
    lyapVGD f LBar m mEst t (x t, y t) ≤
      2 * LBar * gdRate (LBar / m) ^ t * ‖x 0 - minimizer f‖ ^ 2 := by
  obtain ⟨hy0, _, _, _, hm0_le, _⟩ := (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hm_pos.trans hgt
  have hκ_gt : 1 < LBar / m := (one_lt_div hm_pos).mpr hgt
  have hr_nn := gdRate_nonneg hκ_gt.le
  induction t with
  | zero =>
    rw [pow_zero, mul_one, lyapVGD_apply, lyapW_apply, lyapU_apply, hy0]
    have hf0 := (hf.mono_smooth hL).sub_minimizer_le_half_mul_norm_sub_sq (x 0)
    have hW0 : f (x 0) - f (minimizer f) +
        m / 2 * ‖x 0 + Real.sqrt (LBar / m) • (x 0 - x 0) - minimizer f‖ ^ 2 ≤
        LBar * ‖x 0 - minimizer f‖ ^ 2 := by
      simp only [sub_self, smul_zero, add_zero]; nlinarith [sq_nonneg ‖x 0 - minimizer f‖]
    have hU0 : f (x 0) - f (minimizer f) + LBar / 2 * ‖x 0 - minimizer f‖ ^ 2 ≤
        LBar * ‖x 0 - minimizer f‖ ^ 2 := by linarith
    have hα0_le : nagAlphaBar LBar m mEst 0 / Real.sqrt (LBar / m) ≤ 1 := by
      rw [nagAlphaBar_zero, nagAlpha_of_ne (ne_of_gt hgt)]
      have h1 : 1 - nagFreeMomentum LBar (mEst 0) / nagFreeMomentum LBar m ≤ 1 := by
        have := div_nonneg (nagFreeMomentum_nonneg (hm0_le.trans hL))
          (nagFreeMomentum_pos_of_lt hm_pos hgt).le; linarith
      have hsq : 1 < Real.sqrt (LBar / m) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ_gt
      exact (div_le_one (zero_lt_one.trans hsq)).mpr (h1.trans hsq.le)
    have hmul := mul_le_of_le_one_left (lyapU_nonneg hf hLBar_pos.le (x 0, x 0)) hα0_le
    rw [lyapU_apply] at hmul; linarith
  | succ k ih =>
    have hstep := lyapVGD_step_le hf hL hgt htraj (hm_ge k (Nat.lt_succ_self k))
    have hmul := mul_le_mul_of_nonneg_left (ih (fun j hj ↦ hm_ge j (Nat.lt_succ_of_lt hj))) hr_nn
    rw [pow_succ']; linarith

/-- Constant-`\bar{L}` analogue of `\label{thm:sm-gc-Lyapgd-main}`: paper-indexed
`V^{GD}_{t+1}(s_{t+1})` bound. -/
theorem lyapVGD_succ_le_aux [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (hgt : m < LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) (t : ℕ)
    (hm_ge : ∀ k ≤ t, m ≤ mEst k) :
    lyapVGD f LBar m mEst (t + 1) (x (t + 1), y (t + 1)) ≤
      2 * LBar * ((1 + rateIncr (LBar / m)) ^ t)⁻¹ * ‖x 0 - minimizer f‖ ^ 2 := by
  have hκ_gt : 1 < LBar / m := (one_lt_div hf.strong_pos).mpr hgt
  have hpow : gdRate (LBar / m) ^ (t + 1) ≤ gdRate (LBar / m) ^ t := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (gdRate_nonneg hκ_gt.le) t)
      (gdRate_le_one hκ_gt.le)
  have hV := lyapVGD_le_of_ge hf hL hgt htraj (t + 1) (fun k hk ↦ hm_ge k (Nat.lt_succ_iff.mp hk))
  rw [show ((1 + rateIncr (LBar / m)) ^ t)⁻¹ = gdRate (LBar / m) ^ t by
    rw [← inv_pow, one_add_rateIncr_inv hκ_gt]]
  have hnn : 0 ≤ 2 * LBar := by linarith [hf.smooth_pos.trans_le hL]
  exact hV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hnn) (sq_nonneg _))

private theorem eq_of_isSmoothStronglyConvex_self [CompleteSpace E] {L : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L L f) (x : E) : ∇ f x = L • (x - minimizer f) := by
  set xStar := minimizer f
  have hbh := hf.baillon_haddad x xStar
  have hsc := hf.mul_norm_sq_le_inner_grad_sub x xStar
  rw [hf.gradient_minimizer, sub_zero] at hbh hsc
  have hL_nn : 0 ≤ L := hf.smooth_pos.le
  have hnorm : ‖∇ f x - L • (x - xStar)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hL_nn, inner_smul_right]; nlinarith
  have hnorm0 : ‖∇ f x - L • (x - xStar)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (∇ f x - L • (x - xStar))]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Constant-`\bar{L}` analogue of `\label{thm:gc}` for any valid `IsNagFreeTrajectory` satisfying
`∀ k < t, m ≤ mEst k` (valid for all `LBar ≥ L`, including `LBar = m`). -/
theorem global_convergence [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {x y : ℕ → E}
    {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) (t : ℕ)
    (hm_ge : ∀ k < t, m ≤ mEst k) :
    f (y t) - f (minimizer f) ≤
      2 * LBar * ((LBar / m - 1) / (LBar / m)) ^ t * ‖x 0 - minimizer f‖ ^ 2 := by
  obtain ⟨hy0, hy_step, _, hant, hm0_le, _⟩ := (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hm_pos : 0 < m := hf.strong_pos
  have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  rw [← gdRate_apply (LBar / m)]
  by_cases hsub : Subsingleton E
  · have hy : y t = minimizer f := Subsingleton.elim _ _
    have hx : x 0 = minimizer f := Subsingleton.elim _ _
    simp [hy, hx]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hm_le_L : m ≤ L := hf.le_smooth
    cases t with
    | zero =>
      rw [hy0, pow_zero, mul_one]
      have hf0 := (hf.mono_smooth hL).sub_minimizer_le_half_mul_norm_sub_sq (x 0)
      linarith [show 0 ≤ LBar * ‖x 0 - minimizer f‖ ^ 2 by positivity]
    | succ k =>
      rcases lt_or_eq_of_le (hm_le_L.trans hL) with hgt | heq
      · have hV := lyapVGD_le_of_ge hf hL hgt htraj (k + 1) hm_ge
        have hmt : m ≤ mEst (if k + 1 = 0 then 0 else k + 1 - 1) := by
          simpa using hm_ge k (Nat.lt_succ_self k)
        exact (lyapW_le_lyapVGD_of_ge hf hgt hmt (hm0_le.trans hL) hant
          (x (k + 1), y (k + 1))).trans' (by
          rw [lyapW_apply]; have hm := hm_pos.le; linarith [show 0 ≤ m / 2 *
            ‖x (k + 1) + Real.sqrt (LBar / m) • (x (k + 1) - y (k + 1)) - minimizer f‖ ^ 2 by
            positivity]) |>.trans hV
      · have hL_eq : L = m := le_antisymm (heq.symm ▸ hL) hm_le_L
        have hy_min : y (k + 1) = minimizer f := by
          rw [hy_step k, nagFreeDescentStep_apply]
          have hfmm : IsSmoothStronglyConvex m m f := by simpa [hL_eq] using hf
          rw [eq_of_isSmoothStronglyConvex_self hfmm (x k), heq.symm, smul_smul,
            inv_mul_cancel₀ hm_pos.ne', one_smul]; abel
        rw [hy_min, sub_self, heq.symm, div_self hm_pos.ne', gdRate_apply, sub_self, zero_div,
          zero_pow (Nat.succ_ne_zero k)]
        simp

/-- Constant-`\bar{L}` `\label{thm:gc}` (`m_t ≥ m` regime) specialized to `nagFreeY`. -/
theorem nagFree_global_convergence [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (x₀ : E) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc m L) (t : ℕ) :
    f (nagFreeY f LBar x₀ m₀ t) - f (minimizer f) ≤
      2 * LBar * ((LBar / m - 1) / (LBar / m)) ^ t * ‖x₀ - minimizer f‖ ^ 2 := by
  have htraj := hf.isNagFreeTrajectory_nagFree LBar x₀ hm₀
  have hge : ∀ k < t, m ≤ nagFreeM f LBar x₀ m₀ k :=
    fun k _ ↦ (hf.nagFreeM_mem_Icc LBar x₀ hm₀ k).1
  simpa [nagFreeX_zero] using global_convergence hf hL htraj t hge

/-! ### Case 2 (`m_t < m`): Accelerated Lyapunov Bounds -/

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyapacc-descent}`: one-step decrease of
`lyapVNAG` when `0 < mEst t`, `mEst t ≤ m`, and `mEst t < LBar`. -/
theorem lyapVNAG_descent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {x y : ℕ → E}
    {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) {t : ℕ}
    (hmt_pos : 0 < mEst t) (hmt_le : mEst t ≤ m) (hmt_lt_LBar : mEst t < LBar) :
    (1 + hatDeltaNAG LBar mEst (t + 1)) * lyapVNAG f LBar mEst (t + 1) (x (t + 1), y (t + 1)) -
        lyapVNAG f LBar mEst (t + 1) (x t, y t) ≤ 0 := by
  have htraj' := (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hW := lyapW_descent_nag (hf.mono_strong hmt_pos hmt_le) hL hmt_lt_LBar (x t) (y t)
  rw [← htraj'.2.1 t, ← htraj'.2.2.1 t] at hW
  simpa [hatDeltaNAG_succ, lyapVNAG_succ] using hW

private theorem norm_sqrt_add_le_of_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m₁ m₂ LBar : ℝ} (hm₁ : 0 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hLBar : 0 ≤ LBar) {u d : V}
    (hin : 0 ≤ ⟪u, d⟫_ℝ) :
    ‖Real.sqrt m₁ • u + Real.sqrt LBar • d‖ ^ 2 ≤
      ‖Real.sqrt m₂ • u + Real.sqrt LBar • d‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hm₁, Real.sq_sqrt (hm₁.trans hm₁₂), Real.sq_sqrt hLBar,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm₁₂) (Real.sqrt_nonneg LBar)) hin
  have hu_nn : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  nlinarith

private theorem half_mul_norm_u_le_of_inner_neg [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (s : E × E)
    (hin : ⟪s.1 - minimizer f, s.1 - s.2⟫_ℝ < 0) :
    m / 2 * ‖s.1 - minimizer f‖ ^ 2 ≤ f s.2 - f (minimizer f) := by
  have hm := hf.strong_pos.le
  have hy_ge : ‖s.1 - minimizer f‖ ^ 2 ≤ ‖s.2 - minimizer f‖ ^ 2 := by
    have hrew : s.2 - minimizer f = (s.1 - minimizer f) - (s.1 - s.2) := by abel
    have hsub := norm_sub_sq_real (s.1 - minimizer f) (s.1 - s.2)
    rw [hrew]; linarith [sq_nonneg ‖s.1 - s.2‖]
  exact (mul_le_mul_of_nonneg_left hy_ge (by positivity)).trans
    (hf.half_mul_norm_sub_minimizer_sq_le s.2)

private theorem half_mul_norm_change_le {u d : E} {m₁ m₂ mTrue LBar C C_out : ℝ}
    (hm₁_pos : 0 < m₁) (hm₂_pos : 0 < m₂) (hmTrue_pos : 0 < mTrue) (hm₁₂ : m₁ ≤ m₂)
    (hLBar : 0 ≤ LBar) (hC : 1 < C) (hC_le : C ≤ C_out)
    (hCr : C * (1 - Real.sqrt (m₁ / m₂)) ^ 2 ≤ (C - 1) ^ 2)
    (hRatio : (C - 1) * (m₂ / mTrue) ≤ C_out - 1)
    (F : ℝ) (hF_ge : mTrue / 2 * ‖u - d‖ ^ 2 ≤ F) :
    F + m₁ / 2 * ‖u + Real.sqrt (LBar / m₁) • d‖ ^ 2 ≤
      C_out * (F + m₂ / 2 * ‖u + Real.sqrt (LBar / m₂) • d‖ ^ 2) := by
  have hmTrue := hmTrue_pos.le
  have hF_nn : 0 ≤ F := le_trans (by positivity) hF_ge
  have hCout_ge1 : 1 ≤ C_out := hC.le.trans hC_le
  by_cases hL0 : LBar = 0
  · rw [hL0, zero_div, zero_div, Real.sqrt_zero, zero_smul, add_zero]
    have h1 : F + m₁ / 2 * ‖u‖ ^ 2 ≤ F + m₂ / 2 * ‖u‖ ^ 2 := by gcongr
    exact h1.trans (le_mul_of_one_le_left (by positivity) hCout_ge1)
  rw [half_mul_norm_add_sqrt_div hm₁_pos hLBar, half_mul_norm_add_sqrt_div hm₂_pos hLBar]
  set A := Real.sqrt m₁ • u + Real.sqrt LBar • d
  set B := Real.sqrt m₂ • u + Real.sqrt LBar • d
  by_cases hin : 0 ≤ ⟪u, d⟫_ℝ
  · have hA_le_B : ‖A‖ ^ 2 ≤ ‖B‖ ^ 2 := norm_sqrt_add_le_of_le hm₁_pos.le hm₁₂ hLBar hin
    exact (by linarith : F + (1 / 2 : ℝ) * ‖A‖ ^ 2 ≤ F + (1 / 2 : ℝ) * ‖B‖ ^ 2).trans
      (le_mul_of_one_le_left (by positivity) hCout_ge1)
  · push Not at hin
    have hy_ge_u : ‖u‖ ^ 2 ≤ ‖u - d‖ ^ 2 := by
      have hsub := norm_sub_sq_real u d; linarith [sq_nonneg ‖d‖]
    have hF_u : mTrue / 2 * ‖u‖ ^ 2 ≤ F :=
      (mul_le_mul_of_nonneg_left hy_ge_u (by positivity)).trans hF_ge
    set w := Real.sqrt m₂ • u
    set r := 1 - Real.sqrt (m₁ / m₂)
    have hA_eq : A = B - r • w := by
      dsimp [A, B, r, w]; rw [smul_smul, sub_mul, one_mul, Real.sqrt_div hm₁_pos.le,
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm₂_pos).ne']; module
    have hw_eq : (1 / 2 : ℝ) * ‖w‖ ^ 2 = (m₂ / mTrue) * (mTrue / 2 * ‖u‖ ^ 2) := by
      dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hm₂_pos.le]; field_simp [hmTrue_pos.ne']
    have hw_le : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (m₂ / mTrue) * F :=
      hw_eq ▸ mul_le_mul_of_nonneg_left hF_u (by positivity)
    have hquad := half_norm_sub_le_quad hC hCr B w
    have hB_le : C * ((1 / 2 : ℝ) * ‖B‖ ^ 2) ≤ C_out * ((1 / 2 : ℝ) * ‖B‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    have hw_term : (C - 1) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) ≤ (C_out - 1) * F :=
      (mul_le_mul_of_nonneg_left hw_le (by linarith)).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hRatio hF_nn)
    rw [hA_eq]; linarith

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyapacc-ascent}`: parameter-switch ascent
bound for `lyapVNAG` when `t ≥ 1`, `0 < mEst t`, `mEst t ≤ mEst (t - 1)`, and `mEst t ≤ m`. -/
theorem lyapVNAG_ascent [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {mEst : ℕ → ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hmt_pos : 0 < mEst t) (hm_anti : mEst t ≤ mEst (t - 1))
    (hm_le : mEst t ≤ m) (s : E × E) :
    lyapVNAG f LBar mEst (t + 1) s ≤
      (LBar / mEst t) ^ 2 / (LBar / mEst (t - 1)) ^ 2 * lyapVNAG f LBar mEst t s := by
  have hm_prev_pos : 0 < mEst (t - 1) := hmt_pos.trans_le hm_anti
  have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  have ht_ne : t ≠ 0 := by omega
  have hcoeff : (mEst (t - 1) / mEst t) ^ 2 =
      (LBar / mEst t) ^ 2 / (LBar / mEst (t - 1)) ^ 2 := by
    field_simp [hLBar_pos.ne', hmt_pos.ne', hm_prev_pos.ne']
  rw [← hcoeff]
  rcases eq_or_lt_of_le hm_anti with heq | hlt
  · rw [lyapVNAG_succ, lyapVNAG_def]; simp only [ht_ne, ↓reduceIte, heq, div_self hm_prev_pos.ne',
      one_pow, one_mul, le_rfl]
  · set m₁ := mEst t
    set m₂ := mEst (t - 1)
    set q := Real.sqrt (m₂ / m₁)
    have hq_gt1 : 1 < q := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hmt_pos).mpr hlt)
    have hq_sq : q ^ 2 = m₂ / m₁ := Real.sq_sqrt (div_nonneg hm_prev_pos.le hmt_pos.le)
    have hq2_gt1 : 1 < q ^ 2 := one_lt_pow₀ hq_gt1 (by decide)
    have hCr : q ^ 2 * (1 - Real.sqrt (m₁ / m₂)) ^ 2 ≤ (q ^ 2 - 1) ^ 2 := by
      have h1 : q * (1 - Real.sqrt (m₁ / m₂)) = q - 1 := by
        dsimp [q]; rw [Real.sqrt_div hmt_pos.le, Real.sqrt_div hm_prev_pos.le]
        field_simp [(Real.sqrt_pos.mpr hmt_pos).ne', (Real.sqrt_pos.mpr hm_prev_pos).ne']
      have h2 : q ^ 2 * (1 - Real.sqrt (m₁ / m₂)) ^ 2 = (q - 1) ^ 2 := by
        linear_combination (q * (1 - Real.sqrt (m₁ / m₂)) + q - 1) * h1
      rw [h2]; exact sq_le_sq' (by nlinarith) (by nlinarith)
    have hRatio : (q ^ 2 - 1) * (m₂ / m) ≤ (q ^ 2) ^ 2 - 1 := by
      have hdiv : m₂ / m ≤ q ^ 2 :=
        (div_le_div_of_nonneg_left hm_prev_pos.le hmt_pos hm_le).trans_eq hq_sq.symm
      nlinarith [mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ q ^ 2 - 1)]
    have hF_ge : m / 2 * ‖(s.1 - minimizer f) - (s.1 - s.2)‖ ^ 2 ≤ f s.2 - f (minimizer f) := by
      rw [show (s.1 - minimizer f) - (s.1 - s.2) = s.2 - minimizer f by abel]
      exact hf.half_mul_norm_sub_minimizer_sq_le s.2
    have hbound := half_mul_norm_change_le hmt_pos hm_prev_pos hf.strong_pos hm_anti hLBar_pos.le
      hq2_gt1 (by nlinarith : q ^ 2 ≤ (q ^ 2) ^ 2) hCr hRatio (f s.2 - f (minimizer f)) hF_ge
    rw [lyapVNAG_succ, lyapVNAG_def]; simp only [ht_ne, ↓reduceIte, lyapW_def]
    rw [show s.1 + Real.sqrt (LBar / m₁) • (s.1 - s.2) - minimizer f =
          (s.1 - minimizer f) + Real.sqrt (LBar / m₁) • (s.1 - s.2) by abel,
        show s.1 + Real.sqrt (LBar / m₂) • (s.1 - s.2) - minimizer f =
          (s.1 - minimizer f) + Real.sqrt (LBar / m₂) • (s.1 - s.2) by abel]
    simpa only [hq_sq] using hbound

private theorem inv_one_add_hatDeltaNAG_nonneg {mEst : ℕ → ℝ} {LBar : ℝ}
    (hm_pos : ∀ k, 0 < mEst k) (hm_le : ∀ k, mEst k ≤ LBar) (i : ℕ) :
    0 ≤ (1 + hatDeltaNAG LBar mEst i)⁻¹ := by
  have hsub : ∀ k, 0 ≤ 1 + rateIncr (Real.sqrt (LBar / mEst k)) := fun k ↦ by
    have hsq : 1 ≤ Real.sqrt (LBar / mEst k) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div (hm_pos k)).mpr (hm_le k))
    rw [rateIncr_apply]; linarith [one_div_nonneg.mpr (sub_nonneg.mpr hsq)]
  rw [hatDeltaNAG_def]; split_ifs
  · exact inv_nonneg.mpr (hsub 0)
  · exact inv_nonneg.mpr (hsub (i - 1))

private theorem lyapVNAG_step_le_of_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {x y : ℕ → E}
    {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) {k : ℕ}
    (hmk_le : mEst k ≤ m) :
    lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) ≤
      (1 + hatDeltaNAG LBar mEst (k + 1))⁻¹ * lyapVNAG f LBar mEst (k + 1) (x k, y k) := by
  obtain ⟨_, hy_step, hx_step, hant, hm0_le, hm_pos, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hmk_pos : 0 < mEst k := hm_pos k
  have hmk_le_LBar : mEst k ≤ LBar := (hant (Nat.zero_le k)).trans (hm0_le.trans hL)
  rcases lt_or_eq_of_le hmk_le_LBar with hlt | heq
  · have hdesc := lyapVNAG_descent hf hL htraj hmk_pos hmk_le hlt
    have hsq_gt : 1 < Real.sqrt (LBar / mEst k) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hmk_pos).mpr hlt)
    have hδ_pos : 0 < 1 + hatDeltaNAG LBar mEst (k + 1) := by
      rw [hatDeltaNAG_succ]; linarith [rateIncr_pos hsq_gt]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        (1 + hatDeltaNAG LBar mEst (k + 1)) * lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) ≤
          lyapVNAG f LBar mEst (k + 1) (x k, y k)) (inv_nonneg.mpr hδ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul] at hmul; exact hmul
  · by_cases hsub : Subsingleton E
    · have hx1 : x (k + 1) = minimizer f := Subsingleton.elim _ _
      have hy1 : y (k + 1) = minimizer f := Subsingleton.elim _ _
      have hx0 : x k = minimizer f := Subsingleton.elim _ _
      have hy0 : y k = minimizer f := Subsingleton.elim _ _
      rw [lyapVNAG_succ, lyapW_apply, hx1, hy1, hx0, hy0]; simp
    · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
      have hL_eq : L = m := le_antisymm ((hL.trans heq.symm.le).trans hmk_le) hf.le_smooth
      have hm_eq : m = LBar := le_antisymm (hf.le_smooth.trans hL) (heq ▸ hmk_le)
      have hy_min : y (k + 1) = minimizer f := by
        rw [hy_step k, nagFreeDescentStep_apply]
        have hfmm : IsSmoothStronglyConvex m m f := by simpa [hL_eq] using hf
        rw [eq_of_isSmoothStronglyConvex_self hfmm (x k), ← hm_eq, smul_smul,
          inv_mul_cancel₀ hf.strong_pos.ne', one_smul]; abel
      have hx_eq_y : x (k + 1) = y (k + 1) := by
        rw [hx_step k, nagFreeExtrapStep_apply, heq, nagFreeMomentum_self, zero_smul, add_zero]
      have hLHS0 : lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) = 0 := by
        rw [lyapVNAG_succ, lyapW_apply, hx_eq_y, hy_min]; simp
      have hRHS_nn : 0 ≤ (1 + hatDeltaNAG LBar mEst (k + 1))⁻¹ *
          lyapVNAG f LBar mEst (k + 1) (x k, y k) := by
        rw [hatDeltaNAG_succ, lyapVNAG_succ]
        have hd_nn := inv_one_add_hatDeltaNAG_nonneg hm_pos
          (fun j ↦ (hant (Nat.zero_le j)).trans (hm0_le.trans hL)) (k + 1)
        rw [hatDeltaNAG_succ] at hd_nn
        exact mul_nonneg hd_nn (lyapW_nonneg hf hmk_pos.le (LBar / mEst k) (x k, y k))
      linarith

/-- Shifted constant-`\bar{L}` analogue of `\label{thm:sm-gc-Lyapacc-main}`: accelerated Lyapunov
decay for `t ≥ T ≥ 1` with `mEst T ≤ m`, using the product over `Icc (T + 1) (t + 1)`. -/
theorem lyapVNAG_sub_minimizer_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {x y : ℕ → E}
    {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) {T t : ℕ}
    (hT : 1 ≤ T) (hTm : mEst T ≤ m) (hTt : T ≤ t) :
    f (y (t + 1)) - f (minimizer f) ≤
      (LBar / mEst t) ^ 2 / (LBar / mEst (T - 1)) ^ 2 *
        (∏ i ∈ Finset.Icc (T + 1) (t + 1), (1 + hatDeltaNAG LBar mEst i)⁻¹) *
        lyapVNAG f LBar mEst T (x T, y T) := by
  obtain ⟨_, _, _, hant, hm0_le, hm_pos, _⟩ := (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  have hV_bound : ∀ k : ℕ, T ≤ k →
      lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) ≤
        (LBar / mEst k) ^ 2 / (LBar / mEst (T - 1)) ^ 2 *
          (∏ i ∈ Finset.Icc (T + 1) (k + 1), (1 + hatDeltaNAG LBar mEst i)⁻¹) *
          lyapVNAG f LBar mEst T (x T, y T) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hdesc := lyapVNAG_step_le_of_le hf hL htraj hTm
      have hasc := lyapVNAG_ascent hf hL hT (hm_pos T) (hant (Nat.sub_le T 1)) hTm (x T, y T)
      have hδ_nn := inv_one_add_hatDeltaNAG_nonneg hm_pos
        (fun j ↦ (hant (Nat.zero_le j)).trans (hm0_le.trans hL)) (T + 1)
      rw [Finset.Icc_self (T + 1), Finset.prod_singleton]
      exact (hdesc.trans (mul_le_mul_of_nonneg_left hasc hδ_nn)).trans_eq (by ring)
    | succ k hk ih =>
      have hmk_le : mEst (k + 1) ≤ m := (hant (Nat.le_succ k)).trans ((hant hk).trans hTm)
      have hdesc := lyapVNAG_step_le_of_le hf hL htraj hmk_le
      have hasc := lyapVNAG_ascent hf hL (by omega : 1 ≤ k + 1) (hm_pos (k + 1))
        (hant (Nat.le_succ k)) hmk_le (x (k + 1), y (k + 1))
      simp only [Nat.add_sub_cancel] at hasc
      have hδ_nn := inv_one_add_hatDeltaNAG_nonneg hm_pos
        (fun j ↦ (hant (Nat.zero_le j)).trans (hm0_le.trans hL)) (k + 2)
      have hIcc : Finset.Icc (T + 1) (k + 2) = insert (k + 2) (Finset.Icc (T + 1) (k + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      have hratio_eq : (LBar / mEst (k + 1)) ^ 2 / (LBar / mEst k) ^ 2 *
          ((LBar / mEst k) ^ 2 / (LBar / mEst (T - 1)) ^ 2) =
          (LBar / mEst (k + 1)) ^ 2 / (LBar / mEst (T - 1)) ^ 2 := by
        field_simp [hLBar_pos.ne', (hm_pos k).ne', (hm_pos (k + 1)).ne', (hm_pos (T - 1)).ne']
      have hcoeff_nn : 0 ≤ (1 + hatDeltaNAG LBar mEst (k + 2))⁻¹ *
          ((LBar / mEst (k + 1)) ^ 2 / (LBar / mEst k) ^ 2) := mul_nonneg hδ_nn (by positivity)
      have hstep1 : lyapVNAG f LBar mEst (k + 2) (x (k + 2), y (k + 2)) ≤
          (1 + hatDeltaNAG LBar mEst (k + 2))⁻¹ *
            ((LBar / mEst (k + 1)) ^ 2 / (LBar / mEst k) ^ 2) *
            lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) := by
        linarith [hdesc.trans (mul_le_mul_of_nonneg_left hasc hδ_nn)]
      refine (hstep1.trans (mul_le_mul_of_nonneg_left ih hcoeff_nn)).trans_eq ?_
      linear_combination ((1 + hatDeltaNAG LBar mEst (k + 2))⁻¹ *
        (∏ i ∈ Finset.Icc (T + 1) (k + 1), (1 + hatDeltaNAG LBar mEst i)⁻¹) *
        lyapVNAG f LBar mEst T (x T, y T)) * hratio_eq
  have hf_le : f (y (t + 1)) - f (minimizer f) ≤
      lyapVNAG f LBar mEst (t + 1) (x (t + 1), y (t + 1)) := by
    rw [lyapVNAG_succ, lyapW_apply]; have hm := (hm_pos t).le; linarith [show 0 ≤ mEst t / 2 *
      ‖x (t + 1) + Real.sqrt (LBar / mEst t) • (x (t + 1) - y (t + 1)) - minimizer f‖ ^ 2 by
      positivity]
  exact hf_le.trans (hV_bound t hTt)

/-- Constant-`\bar{L}` analogue of `\label{lem:sm-gc-Lyapgd-2-Lyapacc-ascent}`: bridge between
`lyapVNAG` and `lyapVGD` when `t ≥ 1` and `m ≤ mEst (t - 1)`. -/
theorem lyapVNAG_le_mul_lyapVGD [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {mEst : ℕ → ℝ}
    (hant : Antitone mEst) (hm₀ : mEst 0 ≤ LBar) {t : ℕ} (ht : 1 ≤ t)
    (hmt : m ≤ mEst (t - 1)) (s : E × E) :
    lyapVNAG f LBar mEst t s ≤ (mEst (t - 1) / m) * lyapVGD f LBar m mEst t s := by
  set mPrev := mEst (t - 1)
  have hm_pos : 0 < m := hf.strong_pos
  have hmPrev_pos : 0 < mPrev := hm_pos.trans_le hmt
  have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  have ht_ne : t ≠ 0 := by omega
  set u := s.1 - minimizer f
  set d := s.1 - s.2
  set F := f s.2 - f (minimizer f)
  have hVGD_ge : lyapW f m (LBar / m) s ≤ lyapVGD f LBar m mEst t s := by
    rcases lt_or_eq_of_le (hmt.trans ((hant (Nat.zero_le _)).trans hm₀)) with hgt | heq
    · exact lyapW_le_lyapVGD_of_ge hf hgt (by simpa [ht_ne] using hmt) hm₀ hant s
    · rw [lyapVGD_def, nagAlphaBar_def]; simp [ht_ne, heq.symm]
  have hVNAG : lyapVNAG f LBar mEst t s =
      F + (1 / 2 : ℝ) * ‖Real.sqrt mPrev • u + Real.sqrt LBar • d‖ ^ 2 := by
    rw [lyapVNAG_def]; simp only [ht_ne, ↓reduceIte, lyapW_def]
    rw [show s.1 + Real.sqrt (LBar / mEst (t - 1)) • (s.1 - s.2) - minimizer f =
        u + Real.sqrt (LBar / mPrev) • d by dsimp [u, d, mPrev]; abel,
      half_mul_norm_add_sqrt_div hmPrev_pos hLBar_pos.le]
  have hW : lyapW f m (LBar / m) s =
      F + (1 / 2 : ℝ) * ‖Real.sqrt m • u + Real.sqrt LBar • d‖ ^ 2 := by
    rw [lyapW_def, show s.1 + Real.sqrt (LBar / m) • (s.1 - s.2) - minimizer f =
      u + Real.sqrt (LBar / m) • d by dsimp [u, d]; abel,
      half_mul_norm_add_sqrt_div hm_pos hLBar_pos.le]
  have hF_nn : 0 ≤ F := hf.sub_minimizer_nonneg s.2
  have hVNAG_le_W : lyapVNAG f LBar mEst t s ≤ mPrev / m * lyapW f m (LBar / m) s := by
    rw [hVNAG, hW]
    set A := Real.sqrt mPrev • u + Real.sqrt LBar • d
    set B := Real.sqrt m • u + Real.sqrt LBar • d
    by_cases hin : 0 ≤ ⟪u, d⟫_ℝ
    · have hA_le : (1 / 2 : ℝ) * ‖A‖ ^ 2 ≤ (mPrev / m) * ((1 / 2 : ℝ) * ‖B‖ ^ 2) := by
        have hA_sq : ‖A‖ ^ 2 = mPrev * ‖u‖ ^ 2 +
            2 * (Real.sqrt mPrev * Real.sqrt LBar) * ⟪u, d⟫_ℝ + LBar * ‖d‖ ^ 2 := by
          dsimp [A]; rw [norm_add_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, mul_pow, Real.sq_sqrt hmPrev_pos.le, Real.sq_sqrt hLBar_pos.le,
            inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
        have hB_sq : ‖B‖ ^ 2 = m * ‖u‖ ^ 2 +
            2 * (Real.sqrt m * Real.sqrt LBar) * ⟪u, d⟫_ℝ + LBar * ‖d‖ ^ 2 := by
          dsimp [B]; rw [norm_add_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hLBar_pos.le,
            inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
        have h1 : mPrev / m * m = mPrev := div_mul_cancel₀ _ hm_pos.ne'
        have h2 : Real.sqrt mPrev * Real.sqrt LBar ≤
            mPrev / m * (Real.sqrt m * Real.sqrt LBar) := by
          have hsqP : Real.sqrt mPrev * Real.sqrt mPrev = mPrev := Real.mul_self_sqrt hmPrev_pos.le
          have hsqM : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
          have hmul := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmt) (Real.sqrt_nonneg mPrev)
          rw [hsqP, mul_comm (Real.sqrt mPrev)] at hmul; rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
          have h3 := mul_le_mul_of_nonneg_right hmul (mul_nonneg (Real.sqrt_nonneg m)
            (Real.sqrt_nonneg LBar))
          have h4 : Real.sqrt m * Real.sqrt mPrev * (Real.sqrt m * Real.sqrt LBar) =
              Real.sqrt mPrev * Real.sqrt LBar * (Real.sqrt m * Real.sqrt m) := by ring
          rw [h4, hsqM] at h3; exact h3
        have h3 : LBar ≤ mPrev / m * LBar :=
          le_mul_of_one_le_left hLBar_pos.le ((one_le_div hm_pos).mpr hmt)
        have hd_nn : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
        rw [hA_sq, hB_sq]; nlinarith
      linarith [le_mul_of_one_le_left hF_nn ((one_le_div hm_pos).mpr hmt)]
    · push Not at hin
      have hF_u : m / 2 * ‖u‖ ^ 2 ≤ F := half_mul_norm_u_le_of_inner_neg hf s hin
      rcases eq_or_lt_of_le hmt with heq | hlt
      · dsimp [A, B]; rw [heq, div_self hmPrev_pos.ne', one_mul]
      · set w := Real.sqrt m • u
        set r := Real.sqrt (mPrev / m) - 1
        have hw_eq : (1 / 2 : ℝ) * ‖w‖ ^ 2 = m / 2 * ‖u‖ ^ 2 := by
          dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hm_pos.le]; ring
        have hA_eq : A = B - (-r) • w := by
          dsimp [A, B, r, w]; rw [neg_smul, sub_neg_eq_add, smul_smul, sub_mul, one_mul,
            Real.sqrt_div hmPrev_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm_pos).ne']; module
        have hC : 1 < mPrev / m := (one_lt_div hm_pos).mpr hlt
        have hCr : mPrev / m * (-r) ^ 2 ≤ (mPrev / m - 1) ^ 2 := by
          have hsq : Real.sqrt (mPrev / m) ^ 2 = mPrev / m := Real.sq_sqrt (zero_lt_one.trans hC).le
          have h2 : mPrev / m * (-r) ^ 2 = (mPrev / m - Real.sqrt (mPrev / m)) ^ 2 := by
            rw [neg_sq]; dsimp [r]; calc
              mPrev / m * (Real.sqrt (mPrev / m) - 1) ^ 2 =
                  Real.sqrt (mPrev / m) ^ 2 * (Real.sqrt (mPrev / m) - 1) ^ 2 := by rw [hsq]
              _ = (Real.sqrt (mPrev / m) ^ 2 - Real.sqrt (mPrev / m)) ^ 2 := by ring
              _ = (mPrev / m - Real.sqrt (mPrev / m)) ^ 2 := by rw [hsq]
          have hsq_gt1 : 1 < Real.sqrt (mPrev / m) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hC
          rw [h2]; exact sq_le_sq' (by nlinarith) (by linarith)
        have hquad := half_norm_sub_le_quad hC hCr B w
        rw [← hA_eq, hw_eq] at hquad
        linarith [mul_le_mul_of_nonneg_left hF_u (by linarith : 0 ≤ mPrev / m - 1)]
  exact hVNAG_le_W.trans (mul_le_mul_of_nonneg_left hVGD_ge (div_nonneg hmPrev_pos.le hm_pos.le))

private theorem lyapVNAG_transition_le_geom [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar γ : ℝ} (hL : L ≤ LBar) (hγ : 1 < γ)
    {mT : ℝ} (hmT_lb : m / γ ≤ mT) (hmT_le : mT ≤ m) (s : E × E) :
    lyapW f mT (LBar / mT) s ≤ γ * lyapW f m (LBar / m) s := by
  have hm_pos : 0 < m := hf.strong_pos
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hmT_pos : 0 < mT := (div_pos hm_pos hγ_pos).trans_le hmT_lb
  have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  have hF_ge : m / 2 * ‖(s.1 - minimizer f) - (s.1 - s.2)‖ ^ 2 ≤ f s.2 - f (minimizer f) := by
    rw [show (s.1 - minimizer f) - (s.1 - s.2) = s.2 - minimizer f by abel]
    exact hf.half_mul_norm_sub_minimizer_sq_le s.2
  have hγr : γ * (1 - Real.sqrt (mT / m)) ^ 2 ≤ (γ - 1) ^ 2 := by
    have hlb : 1 / γ ≤ mT / m := by
      rw [div_le_div_iff₀ hγ_pos hm_pos]
      have hm := mul_le_mul_of_nonneg_right hmT_lb hγ_pos.le
      rw [div_mul_cancel₀ _ hγ_pos.ne'] at hm; linarith
    have hr_nn : 0 ≤ 1 - Real.sqrt (mT / m) := by
      rw [sub_nonneg, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((div_le_one hm_pos).mpr hmT_le)
    have hr_le : 1 - Real.sqrt (mT / m) ≤ (Real.sqrt γ - 1) / Real.sqrt γ := by
      have hsq : 1 / Real.sqrt γ ≤ Real.sqrt (mT / m) := by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one γ]; exact Real.sqrt_le_sqrt hlb
      calc 1 - Real.sqrt (mT / m) ≤ 1 - 1 / Real.sqrt γ := by linarith
        _ = (Real.sqrt γ - 1) / Real.sqrt γ := by field_simp [(Real.sqrt_pos.mpr hγ_pos).ne']
    have hmul : γ * (1 - Real.sqrt (mT / m)) ^ 2 ≤ (Real.sqrt γ - 1) ^ 2 :=
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hr_le) hγ_pos.le).trans_eq (by
        rw [div_pow, Real.sq_sqrt hγ_pos.le]; field_simp [hγ_pos.ne'])
    have hsqrt_gt1 : 1 < Real.sqrt γ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hγ
    exact hmul.trans (sq_le_sq' (by linarith) (by nlinarith [Real.sq_sqrt hγ_pos.le]))
  rw [lyapW_def, lyapW_def,
    show s.1 + Real.sqrt (LBar / mT) • (s.1 - s.2) - minimizer f =
      (s.1 - minimizer f) + Real.sqrt (LBar / mT) • (s.1 - s.2) by abel,
    show s.1 + Real.sqrt (LBar / m) • (s.1 - s.2) - minimizer f =
      (s.1 - minimizer f) + Real.sqrt (LBar / m) • (s.1 - s.2) by abel]
  exact half_mul_norm_change_le hmT_pos hm_pos hm_pos hmT_le hLBar_pos.le hγ le_rfl hγr
    (by rw [div_self hm_pos.ne', mul_one]) (f s.2 - f (minimizer f)) hF_ge

/-- Constant-`\bar{L}` `\label{thm:gc}` (`m_t < m` regime): global convergence for any
`IsNagFreeTrajectory` satisfying `SatisfiesGeometricUpdateWeak m γ mEst` (and `m ≤ mEst 0`). -/
theorem global_convergence_geometric_update [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar γ : ℝ} (hL : L ≤ LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst) (hm0_ge : m ≤ mEst 0) (t : ℕ) :
    f (y t) - f (minimizer f) ≤
      2 * γ * LBar * (LBar / m) ^ 2 *
        ((γ * (LBar / m) - 1) / (γ * (LBar / m))) ^ t * ‖x 0 - minimizer f‖ ^ 2 := by
  rw [← gdRate_apply (γ * (LBar / m))]
  obtain ⟨_, _, _, hant, hm0_le, hm_pos, hm_dec, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  obtain ⟨hγ, hm_lb, _⟩ := satisfiesGeometricUpdateWeak_iff.mp hgeom
  have hm_pos_val : 0 < m := hf.strong_pos
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  by_cases hsub : Subsingleton E
  · have hy : y t = minimizer f := Subsingleton.elim _ _
    have hx : x 0 = minimizer f := Subsingleton.elim _ _
    rw [hy, hx]; simp
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hm_le_L : m ≤ L := hf.le_smooth
    have hκ_ge1 : 1 ≤ LBar / m := (one_le_div hm_pos_val).mpr (hm_le_L.trans hL)
    have hγκ_gt1 : 1 < γ * (LBar / m) := by nlinarith
    have hrate_pos : 0 < gdRate (γ * (LBar / m)) := by
      rw [gdRate_apply]; exact div_pos (sub_pos.mpr hγκ_gt1) (zero_lt_one.trans hγκ_gt1)
    have hm_freeze : ∀ T k : ℕ, mEst T ≤ m → T ≤ k → mEst k = mEst T := fun T k hTm hTk ↦ by
      induction k, hTk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rcases lt_or_eq_of_le (hant (Nat.le_succ k)) with hlt | heq
        · obtain ⟨hne, hclt, _⟩ := hm_dec k hlt
          exact (lt_irrefl m (((hf.effectiveCurvature_mem_Icc hne).1.trans_lt hclt).trans_le
            (ih.symm ▸ hTm))).elim
        · exact heq.trans ih
    have hgd_le := gdRate_le_of_le hκ_ge1 (by nlinarith : LBar / m ≤ γ * (LBar / m))
    have hgd_nn := gdRate_nonneg hκ_ge1
    by_cases hall : ∀ k < t, m ≤ mEst k
    · have hgc := global_convergence hf hL htraj t hall
      rw [← gdRate_apply (LBar / m)] at hgc
      have h1 : 1 ≤ γ * (LBar / m) ^ 2 := one_le_mul_of_one_le_of_one_le hγ.le (one_le_pow₀ hκ_ge1)
      have hcoeff_le : 2 * LBar ≤ 2 * γ * LBar * (LBar / m) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * LBar)]
      exact hgc.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcoeff_le
        (pow_le_pow_left₀ hgd_nn hgd_le t) (pow_nonneg hgd_nn t) (by positivity)) (sq_nonneg _))
    · push Not at hall
      obtain ⟨k₀, hk₀_lt, hk₀_ltm⟩ := hall
      have h_exists : ∃ T : ℕ, mEst T < m := ⟨k₀, hk₀_ltm⟩
      classical
      let T := Nat.find h_exists
      have hT_spec : mEst T < m := Nat.find_spec h_exists
      have hT_min : ∀ k < T, m ≤ mEst k := fun k hk ↦ by
        by_contra hlt; push Not at hlt; exact Nat.find_min h_exists hk hlt
      have hT_lt_t : T < t := lt_of_le_of_lt (Nat.find_le hk₀_ltm) hk₀_lt
      have hT_ge1 : 1 ≤ T := by
        by_contra h0; have hT0 : T = 0 := by omega
        rw [hT0] at hT_spec; linarith
      have hgt : m < LBar := by
        rcases lt_or_eq_of_le (hm_le_L.trans hL) with hlt | heq
        · exact hlt
        · have heq0 : mEst 0 = m := le_antisymm (hm0_le.trans (hL.trans heq.symm.le)) hm0_ge
          linarith [(hm_freeze 0 T heq0.le (Nat.zero_le T)).trans heq0]
      have hVGD_T' : lyapVGD f LBar m mEst T (x T, y T) ≤
          2 * LBar * gdRate (γ * (LBar / m)) ^ T * ‖x 0 - minimizer f‖ ^ 2 :=
        (lyapVGD_le_of_ge hf hL hgt htraj T hT_min).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgd_nn hgd_le T) (by linarith))
          (sq_nonneg _))
      have hW_T : lyapW f m (LBar / m) (x T, y T) ≤ lyapVGD f LBar m mEst T (x T, y T) := by
        have hT_ne : T ≠ 0 := by omega
        exact lyapW_le_lyapVGD_of_ge hf hgt (by simpa [hT_ne] using hT_min (T - 1) (by omega))
          (hm0_le.trans hL) hant (x T, y T)
      have htrans : lyapVNAG f LBar mEst (T + 1) (x T, y T) ≤
          γ * lyapVGD f LBar m mEst T (x T, y T) := by
        rw [lyapVNAG_succ]
        exact (lyapVNAG_transition_le_geom hf hL hγ (hm_lb T) hT_spec.le (x T, y T)).trans
          (mul_le_mul_of_nonneg_left hW_T hγ_pos.le)
      have hinv_T : (1 + hatDeltaNAG LBar mEst (T + 1))⁻¹ ≤ gdRate (γ * (LBar / m)) := by
        rw [← one_add_rateIncr_inv hγκ_gt1, hatDeltaNAG_succ]
        have hκT_gt : 1 < LBar / mEst T := (one_lt_div (hm_pos T)).mpr (hT_spec.trans hgt)
        have hsqT_gt : 1 < Real.sqrt (LBar / mEst T) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκT_gt
        have hκ_ub : LBar / mEst T ≤ γ * (LBar / m) := by
          rw [show γ * (LBar / m) = LBar / (m / γ) by field_simp [hm_pos_val.ne', hγ_pos.ne']]
          exact div_le_div_of_nonneg_left hLBar_pos.le (div_pos hm_pos_val hγ_pos) (hm_lb T)
        have hsq1 : 1 ≤ Real.sqrt (LBar / mEst T) := hsqT_gt.le
        have hsq_ub : Real.sqrt (LBar / mEst T) ≤ γ * (LBar / m) :=
          (by nlinarith [Real.sq_sqrt (div_nonneg hLBar_pos.le (hm_pos T).le)] :
            Real.sqrt (LBar / mEst T) ≤ LBar / mEst T).trans hκ_ub
        have hδ_ge : rateIncr (γ * (LBar / m)) ≤ rateIncr (Real.sqrt (LBar / mEst T)) := by
          rw [rateIncr_apply, rateIncr_apply]
          exact one_div_le_one_div_of_le (sub_pos.mpr hsqT_gt) (by linarith)
        exact inv_anti₀ (by linarith [rateIncr_pos hγκ_gt1]) (by linarith)
      have hrate_step : ∀ k : ℕ, T ≤ k →
          lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) ≤
            gdRate (γ * (LBar / m)) ^ (k + 1 - T) * lyapVNAG f LBar mEst (T + 1) (x T, y T) := by
        intro k hk; induction k, hk using Nat.le_induction with
        | base =>
          have hV_nn : 0 ≤ lyapVNAG f LBar mEst (T + 1) (x T, y T) := by
            rw [lyapVNAG_succ]; exact lyapW_nonneg hf (hm_pos T).le (LBar / mEst T) _
          rw [show T + 1 - T = 1 by omega, pow_one]
          exact (lyapVNAG_step_le_of_le hf hL htraj hT_spec.le).trans
            (mul_le_mul_of_nonneg_right hinv_T hV_nn)
        | succ k hk ih =>
          have hconst : mEst (k + 1) = mEst T := hm_freeze T (k + 1) hT_spec.le (by omega)
          have hk_const : mEst k = mEst T := hm_freeze T k hT_spec.le hk
          have hV_nn : 0 ≤ lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) := by
            rw [lyapVNAG_succ]; exact lyapW_nonneg hf (hm_pos k).le (LBar / mEst k) _
          have h1 : lyapVNAG f LBar mEst (k + 2) (x (k + 2), y (k + 2)) ≤
              gdRate (γ * (LBar / m)) * lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) :=
            (lyapVNAG_step_le_of_le hf hL htraj (hconst ▸ hT_spec.le)).trans (by
              rw [show lyapVNAG f LBar mEst (k + 2) (x (k + 1), y (k + 1)) =
                  lyapVNAG f LBar mEst (k + 1) (x (k + 1), y (k + 1)) by
                    simp [lyapVNAG_succ, hconst, hk_const],
                show hatDeltaNAG LBar mEst (k + 2) = hatDeltaNAG LBar mEst (T + 1) by
                  simp [hatDeltaNAG_succ, hconst]]
              exact mul_le_mul_of_nonneg_right hinv_T hV_nn)
          have h2 := h1.trans (mul_le_mul_of_nonneg_left ih hrate_pos.le)
          rw [show k + 1 + 1 - T = (k + 1 - T) + 1 by omega, pow_succ']; linear_combination h2
      have ht_eq : t - 1 + 1 = t := by omega
      have hfinal := hrate_step (t - 1) (by omega); rw [ht_eq] at hfinal
      have hf_le : f (y t) - f (minimizer f) ≤ lyapVNAG f LBar mEst t (x t, y t) := by
        rw [show lyapVNAG f LBar mEst t (x t, y t) =
          lyapVNAG f LBar mEst (t - 1 + 1) (x (t - 1 + 1), y (t - 1 + 1)) by rw [ht_eq],
          lyapVNAG_succ, lyapW_apply, ht_eq]
        have hm := (hm_pos (t - 1)).le; linarith [show 0 ≤ mEst (t - 1) / 2 *
          ‖x t + Real.sqrt (LBar / mEst (t - 1)) • (x t - y t) - minimizer f‖ ^ 2 by positivity]
      have hpow_sum : gdRate (γ * (LBar / m)) ^ (t - T) * gdRate (γ * (LBar / m)) ^ T =
          gdRate (γ * (LBar / m)) ^ t := by rw [← pow_add, Nat.sub_add_cancel hT_lt_t.le]
      have hchain := hf_le.trans (hfinal.trans (mul_le_mul_of_nonneg_left
        (htrans.trans (mul_le_mul_of_nonneg_left hVGD_T' hγ_pos.le))
        (pow_nonneg hrate_pos.le (t - T))))
      rw [show gdRate (γ * (LBar / m)) ^ (t - T) *
          (γ * (2 * LBar * gdRate (γ * (LBar / m)) ^ T * ‖x 0 - minimizer f‖ ^ 2)) =
          2 * γ * LBar * gdRate (γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ ^ 2 by
        linear_combination (2 * γ * LBar * ‖x 0 - minimizer f‖ ^ 2) * hpow_sum] at hchain
      linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hκ_ge1 : 1 ≤ (LBar / m) ^ 2)
        (by positivity : 0 ≤ 2 * γ * LBar * gdRate (γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ ^ 2)]

/-- Constant-`\bar{L}` `\label{thm:gc}` (`m_t < m` regime) specialized to `nagFreeGeomY`. -/
theorem nagFreeGeom_global_convergence [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar γ : ℝ} (hL : L ≤ LBar) (hγ : 1 < γ) (x₀ : E)
    {m₀ : ℝ} (hm₀ : m₀ ∈ Icc m L) (t : ℕ) :
    f (nagFreeGeomY f LBar γ x₀ m₀ t) - f (minimizer f) ≤
      2 * γ * LBar * (LBar / m) ^ 2 *
        ((γ * (LBar / m) - 1) / (γ * (LBar / m))) ^ t * ‖x₀ - minimizer f‖ ^ 2 := by
  obtain ⟨htraj, hgeom⟩ := hf.nagFreeGeom_trajectory_and_update LBar hγ x₀ hm₀
  simpa [nagFreeGeomX_zero] using
    global_convergence_geometric_update hf hL htraj hgeom (by simpa using hm₀.1) t

/-! ### Iterate Norm Decay Bounds -/

/-- Squared iterate-to-minimizer distance decay for `y t` (`m_t ≥ m` regime). -/
theorem norm_y_sub_minimizer_sq_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) {x y : ℕ → E}
    {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst) (t : ℕ)
    (hm_ge : ∀ k < t, m ≤ mEst k) :
    ‖y t - minimizer f‖ ^ 2 ≤ 4 * (LBar / m) * gdRate (LBar / m) ^ t * ‖x 0 - minimizer f‖ ^ 2 := by
  have hgc := global_convergence hf hL htraj t hm_ge; rw [← gdRate_apply (LBar / m)] at hgc
  exact (norm_y_sq_of_func_sub_le hf (y t) hgc).trans_eq (by ring)

/-- Squared iterate-to-minimizer distance decay for `nagFreeY` (`m_t ≥ m` regime). -/
theorem norm_nagFreeY_sub_minimizer_sq_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (x₀ : E) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc m L) (t : ℕ) :
    ‖nagFreeY f LBar x₀ m₀ t - minimizer f‖ ^ 2 ≤
      4 * (LBar / m) * gdRate (LBar / m) ^ t * ‖x₀ - minimizer f‖ ^ 2 := by
  simpa [nagFreeX_zero] using norm_y_sub_minimizer_sq_le hf hL
    (hf.isNagFreeTrajectory_nagFree LBar x₀ hm₀) t (fun k _ ↦ (hf.nagFreeM_mem_Icc LBar x₀ hm₀ k).1)

/-- Iterate norm decay for `nagFreeX` (`m_t ≥ m` regime, `\eqref{la:ineq:xt-norm-gd-bound}`). -/
theorem norm_nagFreeX_sub_minimizer_le [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar : ℝ} (hL : L ≤ LBar) (x₀ : E) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Icc m L) (t : ℕ) :
    ‖nagFreeX f LBar x₀ m₀ (t + 1) - minimizer f‖ ≤
      6 * Real.sqrt (LBar / m) * (Real.sqrt (gdRate (LBar / m))) ^ t * ‖x₀ - minimizer f‖ := by
  have hm_pos : 0 < m := hf.strong_pos; have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  have hm_mem := hf.nagFreeM_mem_Icc LBar x₀ hm₀ t
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (nagFreeX f LBar x₀ m₀ (t + 1)) (minimizer f),
      Subsingleton.elim x₀ (minimizer f), sub_self, norm_zero, mul_zero]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hκ_ge1 : 1 ≤ LBar / m := (one_le_div hm_pos).mpr (hf.le_smooth.trans hL)
    rw [nagFreeX_succ]
    exact norm_extrap_sub_minimizer_le_of_sq (hm_pos.trans_le hm_mem.1) (hm_mem.2.trans hL)
      (div_nonneg hLBar_pos.le hm_pos.le) (gdRate_nonneg hκ_ge1) (gdRate_le_one hκ_ge1)
      (norm_nagFreeY_sub_minimizer_sq_le hf hL x₀ hm₀ t)
      (norm_nagFreeY_sub_minimizer_sq_le hf hL x₀ hm₀ (t + 1))

/-- Squared iterate-to-minimizer distance decay for `y t` (`m_t < m` regime). -/
theorem norm_y_sub_minimizer_sq_le_geom [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar γ : ℝ} (hL : L ≤ LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst) (hm0_ge : m ≤ mEst 0) (t : ℕ) :
    ‖y t - minimizer f‖ ^ 2 ≤
      4 * γ * (LBar / m) ^ 3 * gdRate (γ * (LBar / m)) ^ t * ‖x 0 - minimizer f‖ ^ 2 := by
  have hgc := global_convergence_geometric_update hf hL htraj hgeom hm0_ge t
  rw [← gdRate_apply (γ * (LBar / m))] at hgc
  exact (norm_y_sq_of_func_sub_le hf (y t) hgc).trans_eq (by ring)

/-- Iterate-to-minimizer norm decay for `x (t + 1)` (`m_t < m` regime). -/
theorem norm_x_sub_minimizer_le_geom [CompleteSpace E] {L m : ℝ} {f : E → ℝ}
    (hf : IsSmoothStronglyConvex L m f) {LBar γ : ℝ} (hL : L ≤ LBar)
    {x y : ℕ → E} {mEst : ℕ → ℝ} (htraj : IsNagFreeTrajectory L f LBar x y mEst)
    (hgeom : SatisfiesGeometricUpdateWeak m γ mEst) (hm0_ge : m ≤ mEst 0) (t : ℕ) :
    ‖x (t + 1) - minimizer f‖ ≤
      6 * Real.sqrt (γ * (LBar / m) ^ 3) * (Real.sqrt (gdRate (γ * (LBar / m)))) ^ t *
        ‖x 0 - minimizer f‖ := by
  obtain ⟨_, _, hx_step, hant, hm0_le, hm_pos_all, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  have hγ : 1 < γ := (satisfiesGeometricUpdateWeak_iff.mp hgeom).1
  have hm_pos : 0 < m := hf.strong_pos; have hLBar_pos : 0 < LBar := hf.smooth_pos.trans_le hL
  by_cases hsub : Subsingleton E
  · rw [Subsingleton.elim (x (t + 1)) (minimizer f), Subsingleton.elim (x 0) (minimizer f),
      sub_self, norm_zero, mul_zero]
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hκ_ge1 : 1 ≤ LBar / m := (one_le_div hm_pos).mpr (hf.le_smooth.trans hL)
    have hγκ_gt1 : 1 < γ * (LBar / m) := by nlinarith
    rw [hx_step t]
    exact norm_extrap_sub_minimizer_le_of_sq (hm_pos_all t)
      ((hant (Nat.zero_le t)).trans (hm0_le.trans hL)) (by positivity)
      (gdRate_nonneg hγκ_gt1.le) (gdRate_le_one hγκ_gt1.le)
      (by simpa only [mul_assoc] using norm_y_sub_minimizer_sq_le_geom hf hL htraj hgeom hm0_ge t)
      (by simpa only [mul_assoc] using
        norm_y_sub_minimizer_sq_le_geom hf hL htraj hgeom hm0_ge (t + 1))

end GlobalConvergence
end
end Papers.arxiv_2506_13033
