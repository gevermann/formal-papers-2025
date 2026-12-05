module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Zammit, Christopher Zerafa, "A
   Simplified and Numerically Stable Approach to the BG/NBD Churn Prediction model",
   arXiv:2502.12912 (v1), https://arxiv.org/abs/2502.12912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12912.Derivation

/-!
# Log-Sum-Exp Stabilization and Underflow Mitigation for BG/NBD Churn

This module formalizes Section 3 of Zammit and Zerafa (`arXiv:2502.12912v1`), proving that the
BG/NBD zero-purchase probability $P_t$ equals the log-sum-exp stabilized expression and
establishing the nonpositivity and $[1, 2]$-range bounds on the shifted exponents and exponential
sums that prevent numerical underflow and overflow.

## Main declarations

- `Papers.arxiv_2502_12912.mul_rpow_eq_exp_log_add_mul_log`: log-exponential identity
  $u v^\phi = \exp(\log u + \phi \log v)$ for $u, v > 0$.
- `Papers.arxiv_2502_12912.churnProbSimple_eq_exp_ratio`: rewrites $P_t$ as
  $(e^{K_E} + e^{K_{F_t}}) / (e^{K_E} + e^{K_G})$.
- `Papers.arxiv_2502_12912.churnProbSimple_eq_churnProbStable`: factors out $e^K$ and $e^{K'}$
  to establish the log-sum-exp shift identity.
- `Papers.arxiv_2502_12912.churnProbOrig_eq_churnProbStable`: end-to-end equality between the
  original BG/NBD expression and the stabilized log-sum-exp form.
- `Papers.arxiv_2502_12912.logTermE_sub_logMaxNum_nonpos`,
  `Papers.arxiv_2502_12912.logTermFt_sub_logMaxNum_nonpos`,
  `Papers.arxiv_2502_12912.logTermE_sub_logMaxDen_nonpos`,
  `Papers.arxiv_2502_12912.logTermG_sub_logMaxDen_nonpos`,
  `Papers.arxiv_2502_12912.stable_num_mem_Icc`,
  `Papers.arxiv_2502_12912.stable_den_mem_Icc`,
  `Papers.arxiv_2502_12912.exp_logMaxNum_sub_logMaxDen_mem_Ioc`: numerical stability bounds
  confirming that all shifted exponents are nonpositive (with at least one zero in numerator and
  denominator), the shifted exponential sums lie in $[1, 2]$, and $0 < e^{K - K'} \le 1$ for
  $t \ge 0$.

## Source correspondence

- `gig_churn_prediction_numerical_stability.tex`:
  - Section 3, unnumbered log-exponential display (line 105):
    `mul_rpow_eq_exp_log_add_mul_log`, `betaAliveDropoutTerm_eq_exp_logTermE`,
    `betaAliveHorizonTerm_eq_exp_logTermFt`, and `betaAliveObservationTerm_eq_exp_logTermG`.
  - Section 3, Equation (9) (line 108): `churnProbSimple_eq_exp_ratio`.
  - Section 3, Equations (10)–(11) (lines 112–129): `churnProbSimple_eq_churnProbStable` and
    `churnProbOrig_eq_churnProbStable`.
  - Section 3, underflow/overflow mitigation claim (line 114): `stable_num_mem_Icc`,
    `stable_den_mem_Icc`, and `exp_logMaxNum_sub_logMaxDen_mem_Ioc`.
-/

public section

namespace Papers.arxiv_2502_12912

open ProbabilityTheory Real Set

/-! ### Log-exponential transformation -/

/-- For positive $u, v > 0$ and any real exponent $\phi$, $u v^\phi = \exp(\log u + \phi \log v)$.
-/
theorem mul_rpow_eq_exp_log_add_mul_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (φ : ℝ) :
    u * v ^ φ = Real.exp (Real.log u + φ * Real.log v) := by
  rw [Real.rpow_def_of_pos hv]
  conv_lhs => rw [← Real.exp_log hu]
  rw [← Real.exp_add]
  ring_nf

/-- Exponential representation $B_1 E^\phi = e^{K_E}$ of the first numerator/denominator term. -/
theorem betaAliveDropoutTerm_eq_exp_logTermE {r a b α x tx : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hE : 0 < α + tx) :
    betaAliveDropoutCoeff a b x * recencyOffset α tx ^ negShapePlusCount r x =
      Real.exp (logTermE r a b α x tx) := by
  rw [mul_rpow_eq_exp_log_add_mul_log (betaAliveDropoutCoeff_pos ha hbx1)
    (by simpa only [recencyOffset_apply] using hE), logTermE_def, negShapePlusCount_apply]
  ring_nf

/-- Exponential representation $B_2 F_t^\phi = e^{K_{F_t}}$ of the second numerator term. -/
theorem betaAliveHorizonTerm_eq_exp_logTermFt {r a b α x T t : ℝ} (ha : 0 < a) (hbx : 0 < b + x)
    (hFt : 0 < α + T + t) :
    betaAliveCoeff a b x * horizonOffset α T t ^ negShapePlusCount r x =
      Real.exp (logTermFt r a b α x T t) := by
  rw [mul_rpow_eq_exp_log_add_mul_log (betaAliveCoeff_pos ha hbx)
    (by simpa only [horizonOffset_apply] using hFt), logTermFt_def, negShapePlusCount_apply]
  ring_nf

/-- Exponential representation $B_2 G^\phi = e^{K_G}$ of the second denominator term. -/
theorem betaAliveObservationTerm_eq_exp_logTermG {r a b α x T : ℝ} (ha : 0 < a) (hbx : 0 < b + x)
    (hG : 0 < α + T) :
    betaAliveCoeff a b x * observationOffset α T ^ negShapePlusCount r x =
      Real.exp (logTermG r a b α x T) := by
  rw [mul_rpow_eq_exp_log_add_mul_log (betaAliveCoeff_pos ha hbx)
    (by simpa only [observationOffset_apply] using hG), logTermG_def, negShapePlusCount_apply]
  ring_nf

/-- Rewriting $P_t = \frac{B_1 E^\phi + B_2 F_t^\phi}{B_1 E^\phi + B_2 G^\phi}$ as the ratio of
exponentials $\frac{e^{K_E} + e^{K_{F_t}}}{e^{K_E} + e^{K_G}}$. -/
theorem churnProbSimple_eq_exp_ratio {r a b α x tx T t : ℝ} (ha : 0 < a) (hbx1 : 0 < b + x - 1)
    (hbx : 0 < b + x) (hE : 0 < α + tx) (hG : 0 < α + T) (hFt : 0 < α + T + t) :
    churnProbSimple r a b α x tx T t =
      (Real.exp (logTermE r a b α x tx) + Real.exp (logTermFt r a b α x T t)) /
        (Real.exp (logTermE r a b α x tx) + Real.exp (logTermG r a b α x T)) := by
  rw [churnProbSimple_def, betaAliveDropoutTerm_eq_exp_logTermE ha hbx1 hE,
    betaAliveHorizonTerm_eq_exp_logTermFt ha hbx hFt,
    betaAliveObservationTerm_eq_exp_logTermG ha hbx hG]

/-! ### Log-sum-exp shift identity -/

private lemma exp_add_exp_eq_exp_max_mul (u v : ℝ) :
    Real.exp u + Real.exp v =
      Real.exp (max u v) * (Real.exp (u - max u v) + Real.exp (v - max u v)) := by
  rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_sub_cancel, add_sub_cancel]

/-- Equivalence between the shorthand probability ratio `churnProbSimple` and its log-sum-exp
stabilized form `churnProbStable`. -/
theorem churnProbSimple_eq_churnProbStable {r a b α x tx T t : ℝ} (ha : 0 < a)
    (hbx1 : 0 < b + x - 1) (hbx : 0 < b + x) (hE : 0 < α + tx) (hG : 0 < α + T)
    (hFt : 0 < α + T + t) :
    churnProbSimple r a b α x tx T t = churnProbStable r a b α x tx T t := by
  rw [churnProbSimple_eq_exp_ratio ha hbx1 hbx hE hG hFt, churnProbStable_def,
    logMaxNum_def, logMaxDen_def]
  set u := logTermE r a b α x tx
  set v := logTermFt r a b α x T t
  set w := logTermG r a b α x T
  have hnum : Real.exp u + Real.exp v =
      Real.exp (max u v) * (Real.exp (u - max u v) + Real.exp (v - max u v)) :=
    exp_add_exp_eq_exp_max_mul u v
  have hden : Real.exp u + Real.exp w =
      Real.exp (max u w) * (Real.exp (u - max u w) + Real.exp (w - max u w)) :=
    exp_add_exp_eq_exp_max_mul u w
  rw [hnum, hden]
  have hmax_ne : Real.exp (max u w) ≠ 0 := Real.exp_ne_zero _
  have hshift_ne : Real.exp (u - max u w) + Real.exp (w - max u w) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hmax_ne, hshift_ne]
  rw [← Real.exp_add, add_sub_cancel]

/-- End-to-end equivalence between the unsimplified BG/NBD churn probability `churnProbOrig` and
the numerically stabilized log-sum-exp formula `churnProbStable`. -/
theorem churnProbOrig_eq_churnProbStable {r a b α x tx T t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : 0 < α) (hbx1 : 0 < b + x - 1) (hbx : 0 < b + x) (hrx : 0 < r + x)
    (hE : 0 < α + tx) (hG : 0 < α + T) (hFt : 0 < α + T + t) :
    churnProbOrig r a b α x tx T t = churnProbStable r a b α x tx T t :=
  (churnProbOrig_eq_churnProbSimple ha hb hr hα hrx hE hG hFt).trans
    (churnProbSimple_eq_churnProbStable ha hbx1 hbx hE hG hFt)

/-! ### Underflow and overflow bounds on shifted exponents -/

/-- Shifted numerator exponent $K_E - K \le 0$. -/
theorem logTermE_sub_logMaxNum_nonpos (r a b α x tx T t : ℝ) :
    logTermE r a b α x tx - logMaxNum r a b α x tx T t ≤ 0 := by
  rw [logMaxNum_def]
  exact sub_nonpos.mpr (le_max_left _ _)

/-- Shifted numerator exponent $K_{F_t} - K \le 0$. -/
theorem logTermFt_sub_logMaxNum_nonpos (r a b α x tx T t : ℝ) :
    logTermFt r a b α x T t - logMaxNum r a b α x tx T t ≤ 0 := by
  rw [logMaxNum_def]
  exact sub_nonpos.mpr (le_max_right _ _)

/-- Shifted denominator exponent $K_E - K' \le 0$. -/
theorem logTermE_sub_logMaxDen_nonpos (r a b α x tx T : ℝ) :
    logTermE r a b α x tx - logMaxDen r a b α x tx T ≤ 0 := by
  rw [logMaxDen_def]
  exact sub_nonpos.mpr (le_max_left _ _)

/-- Shifted denominator exponent $K_G - K' \le 0$. -/
theorem logTermG_sub_logMaxDen_nonpos (r a b α x tx T : ℝ) :
    logTermG r a b α x T - logMaxDen r a b α x tx T ≤ 0 := by
  rw [logMaxDen_def]
  exact sub_nonpos.mpr (le_max_right _ _)

/-- At least one shifted numerator exponent equals $0$: $\max(K_E - K, K_{F_t} - K) = 0$. -/
theorem max_shifted_num_exponents_eq_zero (r a b α x tx T t : ℝ) :
    max (logTermE r a b α x tx - logMaxNum r a b α x tx T t)
      (logTermFt r a b α x T t - logMaxNum r a b α x tx T t) = 0 := by
  rw [logMaxNum_def]
  rcases le_total (logTermE r a b α x tx) (logTermFt r a b α x T t) with h | h <;>
    simp [h]

/-- At least one shifted denominator exponent equals $0$: $\max(K_E - K', K_G - K') = 0$. -/
theorem max_shifted_den_exponents_eq_zero (r a b α x tx T : ℝ) :
    max (logTermE r a b α x tx - logMaxDen r a b α x tx T)
      (logTermG r a b α x T - logMaxDen r a b α x tx T) = 0 := by
  rw [logMaxDen_def]
  rcases le_total (logTermE r a b α x tx) (logTermG r a b α x T) with h | h <;>
    simp [h]

private lemma exp_sub_max_add_exp_sub_max_mem_Icc (u v : ℝ) :
    Real.exp (u - max u v) + Real.exp (v - max u v) ∈ Icc (1 : ℝ) 2 := by
  refine ⟨?_, ?_⟩
  · rcases le_total u v with huv | hvu
    · have hv : v - max u v = 0 := by simp [max_eq_right huv]
      have hu_pos : 0 ≤ Real.exp (u - max u v) := (Real.exp_pos _).le
      rw [hv, Real.exp_zero]
      linarith
    · have hu : u - max u v = 0 := by simp [max_eq_left hvu]
      have hv_pos : 0 ≤ Real.exp (v - max u v) := (Real.exp_pos _).le
      rw [hu, Real.exp_zero]
      linarith
  · have he1 : Real.exp (u - max u v) ≤ 1 :=
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_max_left u v))
    have he2 : Real.exp (v - max u v) ≤ 1 :=
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_max_right u v))
    linarith

/-- The shifted numerator sum $e^{K_E - K} + e^{K_{F_t} - K}$ always lies in $[1, 2]$, preventing
both numerical underflow to $0$ and overflow. -/
theorem stable_num_mem_Icc (r a b α x tx T t : ℝ) :
    Real.exp (logTermE r a b α x tx - logMaxNum r a b α x tx T t) +
      Real.exp (logTermFt r a b α x T t - logMaxNum r a b α x tx T t) ∈ Icc (1 : ℝ) 2 := by
  rw [logMaxNum_def]
  exact exp_sub_max_add_exp_sub_max_mem_Icc _ _

/-- The shifted denominator sum $e^{K_E - K'} + e^{K_G - K'}$ always lies in $[1, 2]$, preventing
both numerical underflow to $0$ and overflow. -/
theorem stable_den_mem_Icc (r a b α x tx T : ℝ) :
    Real.exp (logTermE r a b α x tx - logMaxDen r a b α x tx T) +
      Real.exp (logTermG r a b α x T - logMaxDen r a b α x tx T) ∈ Icc (1 : ℝ) 2 := by
  rw [logMaxDen_def]
  exact exp_sub_max_add_exp_sub_max_mem_Icc _ _

/-- For $t \ge 0$ and $r + x \ge 0$, $K_{F_t} \le K_G$ and hence $K \le K'$, so the outer factor
$e^{K - K'}$ lies in $(0, 1]$. -/
theorem exp_logMaxNum_sub_logMaxDen_mem_Ioc {r a b α x tx T t : ℝ} (hrx : 0 ≤ r + x)
    (hG : 0 < α + T) (ht : 0 ≤ t) :
    Real.exp (logMaxNum r a b α x tx T t - logMaxDen r a b α x tx T) ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (sub_nonpos.mpr ?_)⟩
  rw [logMaxNum_def, logMaxDen_def]
  refine max_le_max_left _ ?_
  rw [logTermFt_def, logTermG_def]
  simp only [horizonOffset_apply, observationOffset_apply]
  have hlog : Real.log (α + T) ≤ Real.log (α + T + t) :=
    Real.log_le_log hG (by linarith)
  linarith [mul_le_mul_of_nonneg_left hlog hrx]

/-- At the sign-corrected remaining inactivity horizon $\tilde{t} = \max(0, M - (T - t_x))$ with
$M \le T - t_x$, the stabilized formula also evaluates exactly to $1$. -/
theorem churnProbStable_inactivityWindow_eq_one {r a b α x tx T M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : 0 < α) (hbx1 : 0 < b + x - 1) (hbx : 0 < b + x) (hrx : 0 < r + x)
    (hE : 0 < α + tx) (hG : 0 < α + T) (hM : M ≤ T - tx) :
    churnProbStable r a b α x tx T (inactivityWindow M tx T) = 1 := by
  have ht0 : inactivityWindow M tx T = 0 := inactivityWindow_eq_zero_of_le hM
  rw [ht0, ← churnProbOrig_eq_churnProbStable ha hb hr hα hbx1 hbx hrx hE hG (by linarith),
    ← ht0]
  exact churnProbOrig_inactivityWindow_eq_one ha hb hr hα hbx1 hbx hrx hE hG hM

end Papers.arxiv_2502_12912
