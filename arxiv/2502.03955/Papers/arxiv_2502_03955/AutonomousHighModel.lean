module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2502_03955.StripBanach
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# High-Multiplicity Parabolic Reduction and Taylor Elimination Model

Analytic model constructions for autonomous rational difference equations at a finite parabolic
fixed point $\gamma \in \mathbb{C}$ of multiplicity $m \ge 2$, under standard Lean axioms:

- Left-half-plane fractional powers and $m$-th roots of unity (`rootsM`).
- Desingularized rational quotient `ratQuotShift`, scaling root `parabolicScale`, scaled
  quotient `branchQ`, and holomorphic remainder `branchH`.
- Recursive triangular Taylor elimination (`parabolicBeta`, `parabolicBetaLog`) and asymptotic
  model polynomial `parabolicModelPoly` together with the holomorphic jet residual
  `branchHolError`.
-/

public section

namespace Papers.arxiv_2502_03955

open Asymptotics Complex Filter Metric Set TauCeti.RiemannSurface Topology ValueDistribution

section LeftPowAndRoots

private lemma leftPow_nat_mul (z s : ℂ) (n : ℕ) : leftPow z ((n : ℂ) * s) = leftPow z s ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, leftPow_add, ih, pow_succ]

/-- Taking the $m$-th power of `leftPow z (-1 / m)` recovers `z⁻¹` for `z ≠ 0` and `m ≠ 0`. -/
lemma leftPow_neg_inv_nat_pow {z : ℂ} (hz : z ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    leftPow z (-(1 : ℂ) / m) ^ m = z⁻¹ := by
  rw [← leftPow_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm), leftPow_def, neg_one_mul,
    Complex.exp_neg, exp_leftLog hz]

/-- Factorization of `leftPow z ((m - j) / m)` into `z * leftPow z (-1 / m) ^ j`. -/
lemma leftPow_frac_sub {z : ℂ} (hz : z ≠ 0) {m j : ℕ} (hm : m ≠ 0) (hj : j ≤ m) :
    leftPow z (((m - j : ℕ) : ℂ) / m) = z * leftPow z (-(1 : ℂ) / m) ^ j := by
  rw [show (((m - j : ℕ) : ℂ) / m) = 1 + (j : ℂ) * (-(1 : ℂ) / m) by
    rw [Nat.cast_sub hj]; field_simp [Nat.cast_ne_zero.mpr hm]; ring,
    leftPow_add, leftPow_one hz, leftPow_nat_mul]

/-- Multiplicative splitting of `leftLog (z * η)` when `z.re < 0` and `0 < η.re`. -/
lemma leftLog_mul_of_re_neg_re_pos {z η : ℂ} (hz : z.re < 0) (hη : 0 < η.re) :
    -(z * η) ∈ Complex.slitPlane ∧ leftLog (z * η) = leftLog z + Complex.log η := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hη0 : η ≠ 0 := fun h ↦ by simp [h] at hη
  have harg1 := abs_lt.mp
    ((Complex.abs_arg_lt_pi_div_two_iff (z := -z)).mpr (Or.inl (by simpa using neg_pos.mpr hz)))
  have harg2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hη))
  let w : ℂ := Complex.log (-z) + Complex.log η
  have hw_im : -Real.pi < w.im ∧ w.im < Real.pi := by
    simp only [w, Complex.add_im, Complex.log_im]; constructor <;> linarith
  have hexp : Complex.exp w = -(z * η) := by
    simp only [w, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hz0),
      Complex.exp_log hη0]; ring
  refine ⟨?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot
    have hlt : (-(z * η)).re < 0 := lt_of_le_of_ne hnot.1 fun hre ↦
      neg_ne_zero.mpr (mul_ne_zero hz0 hη0) (Complex.ext hre hnot.2)
    have him := congrArg Complex.im (hexp ▸ Complex.log_exp hw_im.1 hw_im.2.le)
    rw [Complex.log_im, Complex.arg_eq_pi_iff.mpr ⟨hlt, hnot.2⟩] at him; linarith
  · rw [leftLog_def, leftLog_def, ← hexp, Complex.log_exp hw_im.1 hw_im.2.le]; simp only [w]; ring

/-- Multiplicative splitting of `leftPow (z * η) s` when `z.re < 0` and `0 < η.re`. -/
lemma leftPow_mul_of_re_neg_re_pos {z η : ℂ} (hz : z.re < 0) (hη : 0 < η.re) (s : ℂ) :
    leftPow (z * η) s = leftPow z s * η ^ s := by
  rw [leftPow_def, (leftLog_mul_of_re_neg_re_pos hz hη).2, mul_add, Complex.exp_add,
    ← leftPow_def, Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at hη), mul_comm s]

/-- Unit-shift identity `leftPow (z + 1) s = leftPow z s * (1 + z⁻¹) ^ s` for `z.re < -1`. -/
lemma leftPow_add_one {z : ℂ} (hz : z.re < -1) (s : ℂ) :
    leftPow (z + 1) s = leftPow z s * (1 + z⁻¹) ^ s := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; linarith
  have hnz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  have hre : 0 < (1 + z⁻¹).re := by
    rw [Complex.add_re, Complex.one_re, Complex.inv_re, one_add_div hnz.ne']
    exact div_pos (by rw [Complex.normSq_apply]; nlinarith [sq_nonneg z.im]) hnz
  rw [leftPow_def, show leftLog (z + 1) = leftLog z + Complex.log (1 + z⁻¹) from by
    linear_combination leftLog_add_one_sub hz, mul_add, Complex.exp_add, ← leftPow_def,
    Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at hre), mul_comm s]

/-- Norm of a complex power with a real exponent for a nonzero base. -/
lemma norm_cpow_ofReal_eq {w : ℂ} (hw : w ≠ 0) (r : ℝ) : ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

/-- Lipschitz bound on a closed ball strictly inside an analyticity ball. -/
lemma exists_lipschitz_on_closedBall {f : ℂ → ℂ} {c : ℂ} {R r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball c R)) (hrR : r < R) : ∃ L ≥ (0 : ℝ),
      ∀ z₁ ∈ closedBall c r, ∀ z₂ ∈ closedBall c r, ‖f z₁ - f z₂‖ ≤ L * ‖z₁ - z₂‖ := by
  have hsub := closedBall_subset_ball (x := c) hrR
  obtain ⟨L, hL⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
    fun x hx ↦ (hf x (hsub hx)).deriv.continuousAt.continuousWithinAt
  exact ⟨max 0 L, le_max_left _ _, fun z₁ hz₁ z₂ hz₂ ↦ by
    simpa [norm_sub_rev] using Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun x hx ↦ (hf x (hsub hx)).differentiableAt)
      (fun x hx ↦ (hL x hx).trans (le_max_right _ _)) (convex_closedBall c r) hz₂ hz₁⟩

/-- The finite set of complex $m$-th roots of unity. -/
noncomputable def rootsM (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * k / m)

/-- Every element of `rootsM m` satisfies `ω ^ m = 1` when `0 < m`. -/
lemma mem_rootsM_pow {m : ℕ} (hm : 0 < m) {ω : ℂ} (hω : ω ∈ rootsM m) : ω ^ m = 1 := by
  rw [rootsM, Finset.mem_image] at hω; obtain ⟨k, _, rfl⟩ := hω
  rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * Real.pi * Complex.I * k / m) =
    ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by
      push_cast; field_simp [Nat.cast_ne_zero.mpr hm.ne'], Complex.exp_int_mul_two_pi_mul_I]

/-- Cardinality of `rootsM m` equals `m` for `0 < m`. -/
lemma card_rootsM {m : ℕ} (hm : 0 < m) : (rootsM m).card = m := by
  rw [rootsM, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have h2pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hq := mul_left_cancel₀ h2pi (show (2 * Real.pi * Complex.I) *
    ((k₁ : ℂ) / m - (k₂ : ℂ) / m) = (2 * Real.pi * Complex.I) * j by linear_combination hj)
  have hmulZ : (k₁ : ℤ) - k₂ = j * m := by
    exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr hm.ne')).mp
      (by linear_combination hq : (k₁ - k₂ : ℂ) / m = j)
  have hj0 : j = 0 := by nlinarith
  subst hj0; omega

/-- Membership in `rootsM m` characterizes `m`-th roots of unity for `0 < m`. -/
lemma mem_rootsM_iff {m : ℕ} (hm : 0 < m) {ω : ℂ} : ω ∈ rootsM m ↔ ω ^ m = 1 := by
  refine ⟨mem_rootsM_pow hm, fun hω ↦ ?_⟩
  let P : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C 1
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm 1
  have hsub : rootsM m ⊆ P.roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]; simp [P, mem_rootsM_pow hm hx]
  have hcard : P.roots.toFinset.card ≤ (rootsM m).card := by
    rw [card_rootsM hm]
    exact (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans
      (Polynomial.natDegree_X_pow_sub_C (a := (1 : ℂ))).le)
  rw [Finset.eq_of_subset_of_card_le hsub hcard, Multiset.mem_toFinset,
    Polynomial.mem_roots hP_ne]; simp [P, hω]

end LeftPowAndRoots

section ParabolicShiftReduction

private lemma pow_isBigO_norm_pow {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (fun z : ℂ ↦ z ^ k₂) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ k₁ :=
  IsBigO.of_bound 1 (by
    filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    have hnz : ‖z‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hz
    simpa [norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)] using
      pow_le_pow_of_le_one (norm_nonneg z) hnz.le hk)

private lemma isBigO_pow_of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (fun z : ℂ ↦ ‖z‖ ^ k₂) =O[𝓝 0] fun z : ℂ ↦ ‖z‖ ^ k₁ :=
  (pow_isBigO_norm_pow hk).norm_left.congr_left fun z ↦ norm_pow z k₂

/-- Big-$O$ remainder of an analytic function at $0$ whose derivatives below order $d$ vanish. -/
lemma analyticAt_sub_term_isBigO {f : ℂ → ℂ} {d : ℕ} (hf : AnalyticAt ℂ f 0)
    (ih : ∀ i < d, iteratedDeriv i f 0 = 0) :
    (fun T : ℂ ↦ f T - (iteratedDeriv d f 0 / d.factorial) * T ^ d) =O[𝓝 0]
      fun T ↦ ‖T‖ ^ (d + 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ iteratedDeriv n f 0 / n.factorial
  have hps : ∀ T : ℂ, p.partialSum (d + 1) T = (iteratedDeriv d f 0 / d.factorial) * T ^ d :=
    fun T ↦ by
      change (∑ i ∈ Finset.range (d + 1), p i fun _ ↦ T) = _
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        simp [p, ih i (Finset.mem_range.mp hi)], zero_add,
        FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  exact (hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (d + 1)).congr_left fun T ↦ by
    rw [zero_add, hps T]

/-- Analytic functions whose difference is $O(\|z\|^k)$ at $0$ have matching jets below order
$k$. -/
lemma iteratedDeriv_eq_of_sub_isBigO {f g : ℂ → ℂ} {k : ℕ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hO : (fun z ↦ f z - g z) =O[𝓝 0] fun z ↦ ‖z‖ ^ k) :
    ∀ j < k, iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  let d : ℂ → ℂ := fun z ↦ f z - g z; have hd : AnalyticAt ℂ d 0 := hf.sub hg
  have hd_zero : ∀ j < k, iteratedDeriv j d 0 = 0 := fun j hj ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      obtain ⟨C, hC⟩ := isBigO_iff.mp
        ((((hO.trans (isBigO_pow_of_le hj)).sub (analyticAt_sub_term_isBigO hd
          fun i hij ↦ ih i hij (hij.trans hj))).congr_left fun _ ↦ by ring) :
          (fun z ↦ (iteratedDeriv j d 0 / j.factorial) * z ^ j) =O[𝓝 0] fun z ↦ ‖z‖ ^ (j + 1))
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hC
      have hnorm0 : ‖iteratedDeriv j d 0 / j.factorial‖ = 0 := by
        by_contra hne0
        let a := ‖iteratedDeriv j d 0 / j.factorial‖
        have hpos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne0)
        let t := min (δ₀ / 2) (a / (2 * max C 1))
        have ht_pos : 0 < t := lt_min (half_pos hδ₀) (div_pos hpos (by positivity))
        have ht_bd := hball (y := (t : ℂ)) (by
          rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          Real.norm_of_nonneg (pow_nonneg ht_pos.le _), pow_succ, ← mul_assoc] at ht_bd
        have hle := le_of_mul_le_mul_right (by linarith [ht_bd] : a * t ^ j ≤ (C * t) * t ^ j)
          (pow_pos ht_pos j)
        have hle2 := mul_le_mul (le_max_left C 1) (min_le_right _ _) ht_pos.le (by positivity)
        have hmax_pos : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [show max C 1 * (a / (2 * max C 1)) = a / 2 by field_simp [hmax_pos.ne']]
      exact (div_eq_zero_iff.mp (norm_eq_zero.mp hnorm0)).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  exact fun j hj ↦ sub_eq_zero.mp
    ((iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt).symm.trans (hd_zero j hj))

/-- The desingularized rational quotient $(R(\gamma + u) - \gamma)/u$ around $u = 0$. -/
noncomputable def ratQuotShift (R : RatFunc ℂ) (γ u : ℂ) : ℂ :=
  ((ratShiftPolyNum R γ).divX.eval u) / ((ratShiftPolyDen R γ).eval u)

/-- Definitional formula for `ratQuotShift`. -/
theorem ratQuotShift_apply (R : RatFunc ℂ) (γ u : ℂ) :
    ratQuotShift R γ u =
      ((ratShiftPolyNum R γ).divX.eval u) / ((ratShiftPolyDen R γ).eval u) := by
  rw [ratQuotShift]

/-- Multiplication identity `u * ratQuotShift R γ u = evalRatFunc R (γ + u) - γ`. -/
lemma mul_ratQuotShift_eq_evalRatFunc {R : RatFunc ℂ} {γ u : ℂ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hu : (ratShiftPolyDen R γ).eval u ≠ 0) :
    u * ratQuotShift R γ u = evalRatFunc R (γ + u) - γ := by
  have hdiv := Polynomial.X_mul_divX_add (ratShiftPolyNum R γ)
  rw [show (ratShiftPolyNum R γ).coeff 0 = 0 by
    simpa [Polynomial.coeff_zero_eq_eval_zero] using ratShiftPolyNum_eval_zero R hfix hden,
    map_zero, add_zero] at hdiv
  rcases evalRatFunc_add_sub R γ u with heq | hbad
  · rw [heq, ratQuotShift, mul_div_assoc']
    simpa [Polynomial.eval_mul, Polynomial.eval_X] using
      congrArg (fun p : ℂ ↦ p / (ratShiftPolyDen R γ).eval u) (congrArg (Polynomial.eval u) hdiv)
  · exact absurd hbad hu

/-- Analyticity of `ratQuotShift R γ` at `0`. -/
lemma analyticAt_ratQuotShift {R : RatFunc ℂ} {γ : ℂ} (hden : R.denom.eval γ ≠ 0) :
    AnalyticAt ℂ (ratQuotShift R γ) 0 :=
  ((ratShiftPolyNum R γ).divX.differentiable.analyticAt 0).div
    ((ratShiftPolyDen R γ).differentiable.analyticAt 0) (ratShiftPolyDen_eval_zero R hden)

private lemma iteratedDeriv_ratQuotShift_eq {R : RatFunc ℂ} {γ : ℂ} (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ) (k : ℕ) :
    iteratedDeriv k (ratQuotShift R γ) 0 / k.factorial =
      iteratedDeriv (k + 1) (evalRatFunc R) γ / (k + 1).factorial := by
  let Φ := ratQuotShift R γ; let F : ℂ → ℂ := fun u ↦ evalRatFunc R (γ + u) - γ
  have hF_base : AnalyticAt ℂ (fun u ↦ evalRatFunc R (γ + u)) 0 :=
    (analyticAt_evalRatFunc hden).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero γ)
  have hF_an : AnalyticAt ℂ F 0 := hF_base.sub analyticAt_const
  let p_mul := FormalMultilinearSeries.ofScalars ℂ fun n ↦
    if n = 0 then 0 else iteratedDeriv (n - 1) Φ 0 / (n - 1).factorial
  have hp_mul : HasFPowerSeriesAt (fun u ↦ u * Φ u) p_mul 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [hasFPowerSeriesAt_iff.mp (analyticAt_ratQuotShift hden).hasFPowerSeriesAt]
      with z hz
    rw [zero_add, ← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [p_mul, FormalMultilinearSeries.coeff_ofScalars, ↓reduceIte, smul_zero, sub_zero]
    rw [zero_add] at hz
    exact (hz.mul_left z).congr_fun fun n ↦ by
      simp [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, pow_succ]; ring
  have hev : (fun u ↦ u * Φ u) =ᶠ[𝓝 0] F :=
    (((ratShiftPolyDen R γ).continuous.continuousAt).eventually_ne
      (ratShiftPolyDen_eval_zero R hden)).mono fun u hu ↦
        mul_ratQuotShift_eq_evalRatFunc hden hfix hu
  have hcoeff := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p (k + 1) (fun _ ↦ 1))
    (hp_mul.eq_formalMultilinearSeries_of_eventually hF_an.hasFPowerSeriesAt hev)
  simp only [p_mul, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcoeff
  have hF_deriv : iteratedDeriv (k + 1) F 0 = iteratedDeriv (k + 1) (evalRatFunc R) γ := by
    rw [iteratedDeriv_fun_sub hF_base.contDiffAt (analyticAt_const (v := γ)).contDiffAt,
      congrFun (iteratedDeriv_comp_const_add (k + 1) (evalRatFunc R) γ) 0, add_zero]
    simp [iteratedDeriv_const]
  rwa [hF_deriv] at hcoeff

/-- Canonical non-zero $m$-th root constant $c_1$ satisfying
$c_1^m = -\frac{(m+1)!}{m R^{(m+1)}(\gamma)}$. -/
noncomputable def parabolicScale (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) : ℂ :=
  Complex.exp (Complex.log (-((Nat.factorial (m + 1) : ℂ) /
    ((m : ℂ) * iteratedDeriv (m + 1) (evalRatFunc R) γ))) / m)

/-- Nonvanishing of the scaling constant `parabolicScale`. -/
lemma parabolicScale_ne_zero (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) :
    parabolicScale R γ m ≠ 0 := Complex.exp_ne_zero _

/-- Defining power relation for `parabolicScale` when `0 < m` and $R^{(m+1)}(\gamma) \neq 0$. -/
lemma parabolicScale_pow {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 0 < m)
    (hne : iteratedDeriv (m + 1) (evalRatFunc R) γ ≠ 0) :
    parabolicScale R γ m ^ m =
      -((Nat.factorial (m + 1) : ℂ) / ((m : ℂ) * iteratedDeriv (m + 1) (evalRatFunc R) γ)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [parabolicScale, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hmC, Complex.exp_log
    (neg_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero hmC hne)))]

/-- The scaled quotient rational function $Q_\omega(s) := \Phi(\omega c_1 s)$. -/
noncomputable def branchQ (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω s : ℂ) : ℂ :=
  ratQuotShift R γ (ω * parabolicScale R γ m * s)

/-- Definitional formula for `branchQ`. -/
theorem branchQ_apply (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω s : ℂ) :
    branchQ R γ m ω s = ratQuotShift R γ (ω * parabolicScale R γ m * s) := by
  rw [branchQ]

/-- Remainder holomorphic function $H_\omega(s)$ such that
$Q_\omega(s)^{-m} = 1 + s^m + s^{m+1} H_\omega(s)$. -/
noncomputable def branchH (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) : ℂ → ℂ :=
  (Function.swap dslope 0)^[m + 1] fun s ↦ (branchQ R γ m ω s ^ m)⁻¹ - (1 + s ^ m)

/-- Value `branchQ R γ m ω 0 = 1` at a simple fixed point. -/
lemma branchQ_eval_zero {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ) (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ) :
    branchQ R γ m ω 0 = 1 := by
  have h0 := iteratedDeriv_ratQuotShift_eq hden hfix 0
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add,
    iteratedDeriv_one, Nat.factorial_one, hderiv] at h0
  simpa [branchQ, mul_zero] using h0

private lemma branchQ_isBigO {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1)
    (hzero : ∀ j ∈ Finset.Icc 2 m, iteratedDeriv j (evalRatFunc R) γ = 0)
    (hne : iteratedDeriv (m + 1) (evalRatFunc R) γ ≠ 0) {ω : ℂ} (hω : ω ^ m = 1) :
    (fun s : ℂ ↦ branchQ R γ m ω s - (1 - (1 / (m : ℂ)) * s ^ m)) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ (m + 1) := by
  have hm0 : 0 < m := by omega
  let c := ω * parabolicScale R γ m
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦
    c ^ k * (iteratedDeriv (k + 1) (evalRatFunc R) γ / (k + 1).factorial)
  have hpQ : HasFPowerSeriesAt (branchQ R γ m ω) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hpΦ : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n ↦ z ^ n *
        (iteratedDeriv n (ratQuotShift R γ) 0 / n.factorial)) (ratQuotShift R γ z) :=
      (hasFPowerSeriesAt_iff.mp (analyticAt_ratQuotShift hden).hasFPowerSeriesAt).mono
        fun z hz ↦ by simpa [FormalMultilinearSeries.coeff_ofScalars] using hz
    filter_upwards [(continuous_const_mul c).continuousAt.eventually
      (by simpa only [mul_zero] using hpΦ)] with s hs
    rw [zero_add]; exact HasSum.congr_fun hs fun n ↦ by
      simp only [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul,
        iteratedDeriv_ratQuotShift_eq hden hfix n, mul_pow]; ring
  have hps : ∀ s : ℂ, p.partialSum (m + 1) s = 1 - (1 / (m : ℂ)) * s ^ m := fun s ↦ by
    change (∑ k ∈ Finset.range (m + 1), p k fun _ ↦ s) = _
    rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hm0, Finset.sum_range_one,
      show p 0 (fun _ ↦ s) = 1 by
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_one] using hderiv,
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        simp [p, hzero (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)], add_zero]
    simp only [p, c, FormalMultilinearSeries.ofScalars_apply_eq, mul_pow, hω, one_mul,
      parabolicScale_pow hm0 hne, smul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hm0.ne', hne,
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)) : ((m + 1).factorial : ℂ) ≠ 0)]
    ring
  exact (hpQ.isBigO_sub_partialSum_pow (m + 1)).congr_left fun s ↦ by rw [zero_add, hps s]

private lemma branchQ_inv_pow_isBigO {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1)
    (hzero : ∀ j ∈ Finset.Icc 2 m, iteratedDeriv j (evalRatFunc R) γ = 0)
    (hne : iteratedDeriv (m + 1) (evalRatFunc R) γ ≠ 0) {ω : ℂ} (hω : ω ^ m = 1) :
    (fun s : ℂ ↦ (branchQ R γ m ω s ^ m)⁻¹ - (1 + s ^ m)) =O[𝓝 0] fun s ↦ ‖s‖ ^ (m + 1) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_an : AnalyticAt ℂ (branchQ R γ m ω) 0 :=
    (analyticAt_ratQuotShift hden).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have hQ0 : branchQ R γ m ω 0 = 1 := branchQ_eval_zero hden hfix hderiv ω
  let B : ℂ → ℂ := fun s ↦ 1 - (1 / (m : ℂ)) * s ^ m
  have hQ_pow_sub : (fun s ↦ branchQ R γ m ω s ^ m - B s ^ m) =O[𝓝 0] fun s ↦ ‖s‖ ^ (m + 1) := by
    rw [funext fun s ↦ (geom_sum₂_mul (branchQ R γ m ω s) (B s) m).symm.trans (mul_comm _ _)]
    have hsum_bd : (fun s ↦ ∑ i ∈ Finset.range m,
        branchQ R γ m ω s ^ i * B s ^ (m - 1 - i)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (((Finset.range m).analyticAt_fun_sum fun i _ ↦ (hQ_an.pow i).mul
        ((analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow m))).pow _)).continuousAt)
          |>.isBigO_one ℝ
    exact ((branchQ_isBigO hm hden hfix hderiv hzero hne hω).mul hsum_bd).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have hpow_B : (fun s : ℂ ↦ B s ^ m - (1 - s ^ m)) =O[𝓝 0] fun s ↦ ‖s‖ ^ (m + 1) := by
    have hbin_eq : ∀ s : ℂ, B s ^ m - (1 - s ^ m) = ∑ k ∈ Finset.Icc 2 m,
        (m.choose k : ℂ) * (-(1 / (m : ℂ))) ^ k * s ^ (m * k) := fun s ↦ by
      have hbin := add_pow (-(1 / (m : ℂ)) * s ^ m) (1 : ℂ) m
      rw [show -(1 / (m : ℂ)) * s ^ m + 1 = B s by dsimp [B]; ring,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ m + 1), Finset.sum_range_succ,
        Finset.sum_range_one] at hbin
      have htail : ∑ k ∈ Finset.Ico 2 (m + 1),
          (-(1 / (m : ℂ)) * s ^ m) ^ k * (1 : ℂ) ^ (m - k) * (m.choose k : ℂ) =
          ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℂ) * (-(1 / (m : ℂ))) ^ k * s ^ (m * k) :=
        Finset.sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
          fun k _ ↦ by rw [one_pow, mul_one, mul_pow, ← pow_mul]; ring
      rw [htail] at hbin
      have h01 : ((1 : ℂ) ^ (m - 0) * (m.choose 0 : ℂ) * (-(1 / (m : ℂ)) * s ^ m) ^ 0 +
          (-(1 / (m : ℂ)) * s ^ m) ^ 1 * (1 : ℂ) ^ (m - 1) * (m.choose 1 : ℂ)) = 1 - s ^ m := by
        simp only [pow_zero, mul_one, one_pow, Nat.choose_zero_right, Nat.cast_one, pow_one,
          Nat.choose_one_right]; field_simp [hmC]; ring
      linear_combination hbin + h01
    rw [funext hbin_eq]; simpa only [Finset.sum_fn] using IsBigO.sum fun k hk ↦
      IsBigO.const_mul_left (pow_isBigO_norm_pow (by have := (Finset.mem_Icc.mp hk).1; nlinarith))
        _
  have hQ_pow_m : (fun s ↦ branchQ R γ m ω s ^ m - (1 - s ^ m)) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ (m + 1) := (hQ_pow_sub.add hpow_B).congr_left fun s ↦ by ring
  have h1m_bd : (fun s : ℂ ↦ -(1 + s ^ m)) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((continuous_const (y := (1 : ℂ)).add (continuous_pow m)).neg.continuousAt.isBigO_one ℝ)
  have hprod : (fun s ↦ 1 - (1 + s ^ m) * branchQ R γ m ω s ^ m) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ (m + 1) :=
    ((h1m_bd.mul hQ_pow_m).congr_right fun _ ↦ one_mul _).add
      (pow_isBigO_norm_pow (by omega : m + 1 ≤ m * 2)) |>.congr_left fun s ↦ by
        rw [pow_mul]; ring
  have hinv_bd : (fun s : ℂ ↦ (branchQ R γ m ω s ^ m)⁻¹) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    ((hQ_an.continuousAt.pow m).inv₀ (by simp [hQ0])).isBigO_one ℝ
  have hfin := (hinv_bd.mul hprod).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)
  refine hfin.congr' ?_ EventuallyEq.rfl
  filter_upwards [hQ_an.continuousAt.eventually_ne (by simp [hQ0] : branchQ R γ m ω 0 ≠ 0)]
    with s hs
  field_simp [pow_ne_zero m hs]

/-- Existence of a radius around `0` where `branchQ` and `branchH` are analytic and nonzero. -/
lemma exists_radius_branchQ_branchH {R : RatFunc ℂ} {γ : ℂ} {m : ℕ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ) :
    ∃ rQ > (0 : ℝ), (∀ s ∈ ball (0 : ℂ) rQ,
      (ratShiftPolyDen R γ).eval (ω * parabolicScale R γ m * s) ≠ 0 ∧
      branchQ R γ m ω s ≠ 0 ∧ R.denom.eval (γ + ω * parabolicScale R γ m * s) ≠ 0) ∧
      AnalyticOnNhd ℂ (branchQ R γ m ω) (ball 0 rQ) ∧
      AnalyticOnNhd ℂ (branchH R γ m ω) (ball 0 rQ) := by
  have hQ_an0 : AnalyticAt ℂ (branchQ R γ m ω) 0 :=
    (analyticAt_ratQuotShift hden).comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  obtain ⟨rQ, hrQ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((((ratShiftPolyDen R γ).continuous.comp (continuous_const_mul _)).continuousAt.eventually_ne
      (by simpa [mul_zero] using ratShiftPolyDen_eval_zero R hden)).and
      ((hQ_an0.continuousAt.eventually_ne
        (by simp [branchQ_eval_zero hden hfix hderiv ω] : branchQ R γ m ω 0 ≠ 0)).and
        ((R.denom.continuous.comp
          (continuous_const.add (continuous_const_mul _))).continuousAt.eventually_ne
          (by simpa [mul_zero, add_zero] using hden))))
  have hmem : ∀ s ∈ ball (0 : ℂ) rQ,
      (ratShiftPolyDen R γ).eval (ω * parabolicScale R γ m * s) ≠ 0 ∧
      branchQ R γ m ω s ≠ 0 ∧ R.denom.eval (γ + ω * parabolicScale R γ m * s) ≠ 0 :=
    fun s hs ↦ hball (by simpa [dist_eq_norm] using mem_ball.mp hs)
  have hQ_an : AnalyticOnNhd ℂ (branchQ R γ m ω) (ball 0 rQ) := fun s hs ↦
    (((ratShiftPolyNum R γ).divX.differentiable.analyticAt _).comp_of_eq
      (analyticAt_const.mul analyticAt_id) rfl).div
      (((ratShiftPolyDen R γ).differentiable.analyticAt _).comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl) (hmem s hs).1
  have hiter : ∀ k : ℕ, AnalyticOnNhd ℂ
      ((Function.swap dslope 0)^[k] fun s ↦ (branchQ R γ m ω s ^ m)⁻¹ - (1 + s ^ m))
      (ball 0 rQ) := fun k ↦ by
    induction k with
    | zero => exact fun s hs ↦ ((hQ_an s hs).pow m |>.inv
        (pow_ne_zero m (hmem s hs).2.1)).sub (analyticAt_const.add (analyticAt_id.pow m))
    | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.dslope 0
  exact ⟨rQ, hrQ, hmem, hQ_an, hiter (m + 1)⟩

/-- Exact factorization
`(branchQ R γ m ω s ^ m)⁻¹ = 1 + s ^ m + s ^ (m + 1) * branchH R γ m ω s`. -/
lemma branchQ_inv_pow_eq_add_mul_branchH {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1)
    (hzero : ∀ j ∈ Finset.Icc 2 m, iteratedDeriv j (evalRatFunc R) γ = 0)
    (hne : iteratedDeriv (m + 1) (evalRatFunc R) γ ≠ 0) {ω : ℂ} (hω : ω ^ m = 1) (s : ℂ) :
    (branchQ R γ m ω s ^ m)⁻¹ = 1 + s ^ m + s ^ (m + 1) * branchH R γ m ω s := by
  let G : ℂ → ℂ := fun u ↦ (branchQ R γ m ω u ^ m)⁻¹ - (1 + u ^ m)
  obtain ⟨rQ, hrQ, hmem, hQ_an, _⟩ := exists_radius_branchQ_branchH (m := m) hden hfix hderiv ω
  have hG_an : AnalyticAt ℂ G 0 := ((hQ_an 0 (mem_ball_self hrQ)).pow m |>.inv
    (pow_ne_zero m (hmem 0 (mem_ball_self hrQ)).2.1)).sub
    (analyticAt_const.add (analyticAt_id.pow m))
  have h0 := iteratedDeriv_eq_of_sub_isBigO (g := fun _ ↦ 0) hG_an analyticAt_const
    (by simpa only [G, sub_zero] using branchQ_inv_pow_isBigO hm hden hfix hderiv hzero hne hω)
  have hdslope0 : ∀ k < m + 1, (Function.swap dslope 0)^[k] G 0 = 0 := fun k hk ↦ by
    have ⟨p, hp⟩ := hG_an
    rw [← (hp.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1,
      show (FormalMultilinearSeries.fslope^[k] p 0) 1 =
        (FormalMultilinearSeries.fslope^[k] p).coeff 0 from rfl,
      FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
      hp.eq_formalMultilinearSeries hG_an.hasFPowerSeriesAt,
      FormalMultilinearSeries.coeff_ofScalars]
    have hj_eq := h0 k hk; rw [iteratedDeriv_fun_const_zero] at hj_eq; simp [hj_eq]
  have hfac := pow_sub_smul_iterate_dslope_of_zero (m + 1) hdslope0 s
  simp only [sub_zero, smul_eq_mul] at hfac
  have hH_eq : branchH R γ m ω s = (Function.swap dslope 0)^[m + 1] G s := by rw [branchH]
  rw [← hH_eq] at hfac
  dsimp [G] at hfac; linear_combination hfac.symm

end ParabolicShiftReduction

section TaylorElimination

/-- Desingularized slope $\psi_q(x)$ satisfying $(1 + x)^q - 1 = x \psi_q(x)$ and
$\psi_q(0) = q$. -/
noncomputable def powShiftSlope (q x : ℂ) : ℂ := dslope (fun u : ℂ ↦ (1 + u) ^ q) 0 x

/-- Fundamental multiplication identity for `powShiftSlope`. -/
lemma powShiftSlope_eq (q x : ℂ) : (1 + x) ^ q - 1 = x * powShiftSlope q x := by
  have h := sub_smul_dslope (fun u : ℂ ↦ (1 + u) ^ q) 0 x
  rw [sub_zero, smul_eq_mul, add_zero, Complex.one_cpow] at h; rw [powShiftSlope, ← h]

private lemma powShiftSlope_zero (q : ℂ) : powShiftSlope q 0 = q := by
  rw [powShiftSlope, dslope_same]
  have hadd : HasDerivAt (fun u : ℂ ↦ 1 + u) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add (hasDerivAt_id (0 : ℂ))
  simpa using (by simpa [add_zero] using
    hadd.cpow_const (by simp : (1 + (0 : ℂ)) ∈ Complex.slitPlane) :
      HasDerivAt (fun u : ℂ ↦ (1 + u) ^ q) (q * 1 ^ (q - 1) * 1) 0).deriv

/-- Analyticity of `powShiftSlope q` on the open unit ball around `0`. -/
lemma analyticOnNhd_powShiftSlope (q : ℂ) :
    AnalyticOnNhd ℂ (powShiftSlope q) (ball 0 1) := by
  refine AnalyticOnNhd.dslope (fun u hu ↦ ?_) 0
  have hre : 0 < (1 + u).re := by
    have h1 := (Complex.abs_re_le_norm u).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hu)
    rw [Complex.add_re, Complex.one_re]; linarith [(abs_lt.mp h1).1]
  exact (analyticAt_const.add analyticAt_id).cpow analyticAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl hre))

/-- Analyticity of $w \mapsto w^{-1/m}$ on `ball 1 (3 / 4)`. -/
lemma analyticOnNhd_cpow_neg_inv (m : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ w ^ (-(1 : ℂ) / m)) (ball 1 (3 / 4)) := fun w hw ↦ by
  have habs := (Complex.abs_re_le_norm (w - 1)).trans_lt
    (by simpa [dist_eq_norm] using mem_ball.mp hw)
  rw [Complex.sub_re, Complex.one_re] at habs
  exact analyticAt_id.cpow analyticAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl (by dsimp; linarith [(abs_lt.mp habs).1])))

private lemma powShiftSlope_pow_isBigO {m : ℕ} (hm : 2 ≤ m) (r : ℕ) (q : ℂ) :
    (fun T : ℂ ↦ T ^ (r + 1) * powShiftSlope q (T ^ m) - q * T ^ (r + 1)) =O[𝓝 0]
      fun T ↦ ‖T‖ ^ (m + 1) := by
  have h_an := analyticOnNhd_powShiftSlope q 0 (mem_ball_self zero_lt_one)
  have hdslope : (fun x : ℂ ↦ powShiftSlope q x - q) =O[𝓝 0] fun x ↦ ‖x‖ := by
    rw [show (fun x : ℂ ↦ powShiftSlope q x - q) = fun x ↦ x * dslope (powShiftSlope q) 0 x from
      funext fun x ↦ by
        have hs := sub_smul_dslope (powShiftSlope q) 0 x
        rw [sub_zero, smul_eq_mul, powShiftSlope_zero] at hs; exact hs.symm]
    simpa using (isBigO_refl (fun x : ℂ ↦ x) (𝓝 0)).norm_right.mul
      ((h_an.dslope 0).continuousAt.isBigO_one ℝ)
  have hTm : (fun T : ℂ ↦ powShiftSlope q (T ^ m) - q) =O[𝓝 0] fun T ↦ ‖T‖ ^ m :=
    (hdslope.comp_tendsto (by simpa [zero_pow (by omega : m ≠ 0)] using
      (continuous_pow m).tendsto (0 : ℂ))).congr' EventuallyEq.rfl
      (Eventually.of_forall fun T ↦ norm_pow T m)
  exact (((pow_isBigO_norm_pow (k₁ := r + 1) le_rfl).mul hTm).congr'
    (Eventually.of_forall fun T ↦ by ring) (Eventually.of_forall fun T ↦
      (pow_add ‖T‖ (r + 1) m).symm)).trans (isBigO_pow_of_le (by omega))

private noncomputable def betaStep (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) (b : ℕ → ℂ) (r : ℕ) :
    ℂ :=
  let F : ℂ → ℂ := fun T ↦
    let s := T * (1 + ∑ j ∈ Finset.range r, b j * T ^ (j + 1)) ^ (-(1 : ℂ) / m)
    s * branchH R γ m ω s
  ((m : ℂ) / (m - ((r + 1 : ℕ) : ℂ))) * (iteratedDeriv (r + 1) F 0 / ((r + 1).factorial : ℂ))

private noncomputable def betaPrefix (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) : ℕ → (ℕ → ℂ)
  | 0 => fun _ ↦ 0
  | k + 1 => fun j ↦
      if j = k then betaStep R γ m ω (betaPrefix R γ m ω k) k else betaPrefix R γ m ω k j

private lemma betaPrefix_of_lt {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} {ω : ℂ} {j k₁ k₂ : ℕ}
    (hjk : j < k₁) (hk : k₁ ≤ k₂) : betaPrefix R γ m ω k₂ j = betaPrefix R γ m ω k₁ j := by
  induction k₂ with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hjn : j ≠ n := by omega
      change (if j = n then betaStep R γ m ω (betaPrefix R γ m ω n) n
        else betaPrefix R γ m ω n j) = betaPrefix R γ m ω k₁ j
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn), ih (Nat.lt_succ_iff.mp hlt)]
    · rfl

/-- Recursive fractional-power coefficients $\beta_r(\omega)$ ($r = 0, \dots, m - 2$) for the
$z^{(m - (r + 1))/m}$ terms of the asymptotic model polynomial. -/
noncomputable def parabolicBeta (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) (r : Fin (m - 1)) : ℂ :=
  betaPrefix R γ m ω (m - 1) r.1

/-- Logarithmic-term coefficient $\beta_{\log}(\omega)$ cancelling the $z^{-1}$ residual. -/
noncomputable def parabolicBetaLog (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) : ℂ :=
  let F : ℂ → ℂ := fun T ↦
    let s := T * (1 + ∑ r : Fin (m - 1), parabolicBeta R γ m ω r * T ^ (r.1 + 1)) ^ (-(1 : ℂ) / m)
    s * branchH R γ m ω s
  iteratedDeriv m F 0 / (m.factorial : ℂ)

/-- Asymptotic model function
$P(z) = z + \alpha + \sum_{r=0}^{m-2} \beta_r z_{\mathrm{left}}^{(m-(r+1))/m}
  + \beta_{\log} \log_{\mathrm{left}} z$ on $\{z \in \mathbb{C} \mid \mathrm{Re}(z) < 0\}$. -/
noncomputable def parabolicModelPoly (m : ℕ) (α : ℂ) (β : Fin (m - 1) → ℂ) (β_log z : ℂ) : ℂ :=
  z + α + (∑ r : Fin (m - 1), β r * leftPow z (((m - (r.1 + 1) : ℕ) : ℂ) / m)) + β_log * leftLog z

/-- Evaluation of `parabolicModelPoly`. -/
@[simp]
theorem parabolicModelPoly_apply (m : ℕ) (α : ℂ) (β : Fin (m - 1) → ℂ) (β_log z : ℂ) :
    parabolicModelPoly m α β β_log z =
      z + α + (∑ r : Fin (m - 1), β r * leftPow z (((m - (r.1 + 1) : ℕ) : ℂ) / m)) +
        β_log * leftLog z := by rw [parabolicModelPoly]

/-- Holomorphic change-of-variables map $T \mapsto s(T)$ in the asymptotic model. -/
noncomputable def holModelSub (m : ℕ) (β : Fin (m - 1) → ℂ) (T : ℂ) : ℂ :=
  T * (1 + ∑ r : Fin (m - 1), β r * T ^ (r.1 + 1)) ^ (-(1 : ℂ) / m)

/-- Definitional formula for `holModelSub`. -/
theorem holModelSub_apply (m : ℕ) (β : Fin (m - 1) → ℂ) (T : ℂ) :
    holModelSub m β T = T * (1 + ∑ r : Fin (m - 1), β r * T ^ (r.1 + 1)) ^ (-(1 : ℂ) / m) := by
  rw [holModelSub]

/-- Holomorphic composition $T \mapsto s(T) H_\omega(s(T))$ in the model equation. -/
noncomputable def holModelPhi (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ)
    (β : Fin (m - 1) → ℂ) (T : ℂ) : ℂ :=
  holModelSub m β T * branchH R γ m ω (holModelSub m β T)

/-- Definitional formula for `holModelPhi`. -/
theorem holModelPhi_apply (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ)
    (β : Fin (m - 1) → ℂ) (T : ℂ) :
    holModelPhi R γ m ω β T = holModelSub m β T * branchH R γ m ω (holModelSub m β T) := by
  rw [holModelPhi]

/-- Definitional formula for `parabolicBetaLog` in terms of `holModelPhi`. -/
theorem parabolicBetaLog_def (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) :
    parabolicBetaLog R γ m ω =
      iteratedDeriv m (holModelPhi R γ m ω (parabolicBeta R γ m ω)) 0 / (m.factorial : ℂ) := by
  rw [parabolicBetaLog]
  have hfn : (fun T ↦ T * (1 + ∑ r : Fin (m - 1), parabolicBeta R γ m ω r * T ^ (r.1 + 1)) ^
      (-(1 : ℂ) / m) * branchH R γ m ω (T * (1 + ∑ r : Fin (m - 1),
      parabolicBeta R γ m ω r * T ^ (r.1 + 1)) ^ (-(1 : ℂ) / m))) =
      holModelPhi R γ m ω (parabolicBeta R γ m ω) := funext fun T ↦ by
    rw [holModelPhi_apply, holModelSub_apply]
  congr 2

private lemma analyticAt_holModelSub (m : ℕ) (β : Fin (m - 1) → ℂ) :
    AnalyticAt ℂ (holModelSub m β) 0 :=
  analyticAt_id.mul ((analyticAt_const.add
    ((Finset.univ : Finset (Fin (m - 1))).analyticAt_fun_sum fun r _ ↦
      analyticAt_const.mul (analyticAt_id.pow (r.1 + 1)))).cpow analyticAt_const (by simp))

/-- Analyticity of `holModelPhi R γ m ω β` at `0`. -/
lemma analyticAt_holModelPhi {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hden : R.denom.eval γ ≠ 0)
    (hfix : R.eval (RingHom.id ℂ) γ = γ) (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ)
    (β : Fin (m - 1) → ℂ) : AnalyticAt ℂ (holModelPhi R γ m ω β) 0 := by
  obtain ⟨rQ, hrQ, _, _, hH_an⟩ := exists_radius_branchQ_branchH (m := m) hden hfix hderiv ω
  have hs_an := analyticAt_holModelSub m β
  exact hs_an.mul ((hH_an 0 (mem_ball_self hrQ)).comp_of_eq hs_an (by simp [holModelSub]))

/-- Triangular dependence: agreeing coefficients up to `k` force `holModelPhi` to agree to order
`k + 2` at `0`. -/
lemma holModelPhi_sub_isBigO {R : RatFunc ℂ} {γ : ℂ} {m : ℕ}
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ)
    {β₁ β₂ : Fin (m - 1) → ℂ} {k : ℕ} (hk : ∀ r : Fin (m - 1), r.1 < k → β₁ r = β₂ r) :
    (fun T : ℂ ↦ holModelPhi R γ m ω β₁ T - holModelPhi R γ m ω β₂ T) =O[𝓝 0]
      fun T ↦ ‖T‖ ^ (k + 2) := by
  obtain ⟨rQ, hrQ, _, _, hH_an⟩ := exists_radius_branchQ_branchH (m := m) hden hfix hderiv ω
  obtain ⟨L_φ, hLφ_nn, hLip_φ⟩ := exists_lipschitz_on_closedBall
    (fun s hs ↦ analyticAt_id.mul (hH_an s hs)) (half_lt_self hrQ)
  obtain ⟨L_pow, hLpow_nn, hLip_pow⟩ := exists_lipschitz_on_closedBall
    (analyticOnNhd_cpow_neg_inv m) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  let B : (Fin (m - 1) → ℂ) → ℂ → ℂ := fun β T ↦ 1 + ∑ r : Fin (m - 1), β r * T ^ (r.1 + 1)
  have hB_ev : ∀ β, ∀ᶠ T in 𝓝 (0 : ℂ), B β T ∈ closedBall 1 (1 / 2) := fun β ↦
    ((analyticAt_const (𝕜 := ℂ)).add ((Finset.univ : Finset (Fin (m - 1))).analyticAt_fun_sum
      fun r _ ↦ analyticAt_const.mul (analyticAt_id.pow (r.1 + 1)))).continuousAt.tendsto
      (by simpa [B] using closedBall_mem_nhds (1 : ℂ) (by norm_num))
  have hs_ev : ∀ β, ∀ᶠ T in 𝓝 (0 : ℂ), holModelSub m β T ∈ closedBall 0 (rQ / 2) :=
    fun β ↦ (analyticAt_holModelSub m β).continuousAt.tendsto (by
      rw [show holModelSub m β 0 = 0 by simp [holModelSub]]
      exact closedBall_mem_nhds 0 (half_pos hrQ))
  have hB_diff : (fun T : ℂ ↦ B β₁ T - B β₂ T) =O[𝓝 0] fun T ↦ ‖T‖ ^ (k + 1) := by
    rw [show (fun T : ℂ ↦ B β₁ T - B β₂ T) = fun T ↦ ∑ r : Fin (m - 1),
        (if r.1 < k then 0 else β₁ r - β₂ r) * T ^ (r.1 + 1) from funext fun T ↦ by
      dsimp only [B]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by split_ifs with hr <;> [simp [hk r hr]; ring]]
    simpa only [Finset.sum_fn] using IsBigO.sum fun r _ ↦ by
      split_ifs with hr
      · simp [isBigO_zero]
      · exact IsBigO.const_mul_left (pow_isBigO_norm_pow (by omega : k + 1 ≤ r.1 + 1)) _
  obtain ⟨C, hC⟩ := isBigO_iff.mp hB_diff
  refine IsBigO.of_bound (L_φ * (L_pow * max C 0)) ?_
  filter_upwards [hC, hB_ev β₁, hB_ev β₂, hs_ev β₁, hs_ev β₂] with T hT hb1 hb2 hs1 hs2
  have hB_le : ‖B β₁ T - B β₂ T‖ ≤ max C 0 * ‖T‖ ^ (k + 1) :=
    (by simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg T) _)] using hT : _ ≤ C * _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg T) _))
  have hs_le : ‖holModelSub m β₁ T - holModelSub m β₂ T‖ ≤ (L_pow * max C 0) * ‖T‖ ^ (k + 2) := by
    rw [show ‖holModelSub m β₁ T - holModelSub m β₂ T‖ =
      ‖T‖ * ‖B β₁ T ^ (-(1 : ℂ) / m) - B β₂ T ^ (-(1 : ℂ) / m)‖ by
      simp only [holModelSub, B]; rw [← mul_sub, norm_mul], pow_succ']
    nlinarith [(hLip_pow _ hb1 _ hb2).trans (mul_le_mul_of_nonneg_left hB_le hLpow_nn),
      norm_nonneg T]
  simpa [holModelPhi, Real.norm_of_nonneg (pow_nonneg (norm_nonneg T) _), mul_assoc] using
    (hLip_φ _ hs1 _ hs2).trans (mul_le_mul_of_nonneg_left hs_le hLφ_nn)

/-- Recursive elimination identity relating `parabolicBeta` to the Taylor coefficients of
`holModelPhi`. -/
lemma parabolicBeta_eq_holModelPhi_deriv {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ) (r : Fin (m - 1)) :
    (((m - (r.1 + 1) : ℕ) : ℂ) / m) * parabolicBeta R γ m ω r =
      iteratedDeriv (r.1 + 1) (holModelPhi R γ m ω (parabolicBeta R γ m ω)) 0 /
        ((r.1 + 1).factorial : ℂ) := by
  let β := parabolicBeta R γ m ω
  let β_trunc : Fin (m - 1) → ℂ := fun j ↦ if j.1 < r.1 then β j else 0
  have hderiv_eq := iteratedDeriv_eq_of_sub_isBigO
    (analyticAt_holModelPhi (m := m) hden hfix hderiv ω β)
    (analyticAt_holModelPhi (m := m) hden hfix hderiv ω β_trunc)
    (holModelPhi_sub_isBigO hden hfix hderiv ω fun j hj ↦ by
      dsimp only [β_trunc]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]) (r.1 + 1) (by omega)
  have hF_eq : holModelPhi R γ m ω β_trunc = fun T ↦
      let s := T * (1 + ∑ j ∈ Finset.range r.1,
        betaPrefix R γ m ω r.1 j * T ^ (j + 1)) ^ (-(1 : ℂ) / m)
      s * branchH R γ m ω s := funext fun T ↦ by
    let g : ℕ → ℂ := fun j ↦ if j < r.1 then betaPrefix R γ m ω r.1 j * T ^ (j + 1) else 0
    have hsum : (∑ j : Fin (m - 1), β_trunc j * T ^ (j.1 + 1)) =
        ∑ j ∈ Finset.range r.1, betaPrefix R γ m ω r.1 j * T ^ (j + 1) := by
      have h1 : (∑ j : Fin (m - 1), β_trunc j * T ^ (j.1 + 1)) = ∑ j : Fin (m - 1), g j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [β_trunc, g]; split_ifs with hjr
          · dsimp only [β, parabolicBeta]
            rw [betaPrefix_of_lt hjr (by have := r.2; omega : r.1 ≤ m - 1)]
          · ring
      rw [h1, Fin.sum_univ_eq_sum_range g (m - 1)]; dsimp only [g]; rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]; have := r.2; omega
    simp only [holModelPhi, holModelSub, hsum]
  have hstep : parabolicBeta R γ m ω r = betaStep R γ m ω (betaPrefix R γ m ω r.1) r.1 := by
    rw [parabolicBeta, betaPrefix_of_lt (by omega : r.1 < r.1 + 1)
      (by have := r.2; omega : r.1 + 1 ≤ m - 1)]; simp [betaPrefix]
  have hnum : ((m - (r.1 + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := r.2; omega)
  have hsub_cast : (m : ℂ) - ((r.1 + 1 : ℕ) : ℂ) = ((m - (r.1 + 1) : ℕ) : ℂ) :=
    (Nat.cast_sub (by have := r.2; omega : r.1 + 1 ≤ m)).symm
  rw [hderiv_eq, hF_eq, hstep, betaStep, hsub_cast, ← mul_assoc, div_mul_div_comm,
    mul_comm (((m - (r.1 + 1) : ℕ) : ℂ)),
    div_self (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hnum), one_mul]

/-- Parametrized holomorphic residual in $T$ for arbitrary coefficients `β` and `β_log`. -/
noncomputable def holModelErr (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ)
    (β : Fin (m - 1) → ℂ) (β_log T : ℂ) : ℂ :=
  holModelPhi R γ m ω β T - (∑ r : Fin (m - 1), β r * T ^ (r.1 + 1) *
    powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m)) - β_log * Complex.log (1 + T ^ m)

/-- Definitional formula for `holModelErr`. -/
theorem holModelErr_apply (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ)
    (β : Fin (m - 1) → ℂ) (β_log T : ℂ) :
    holModelErr R γ m ω β β_log T = holModelPhi R γ m ω β T - (∑ r : Fin (m - 1),
      β r * T ^ (r.1 + 1) * powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m)) -
      β_log * Complex.log (1 + T ^ m) := by
  rw [holModelErr]

/-- Holomorphic residual function in $T = z_{\mathrm{left}}^{-1/m}$ after subtracting the
fractional-power and logarithmic asymptotic terms. -/
noncomputable def branchHolError (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω : ℂ) (T : ℂ) : ℂ :=
  holModelErr R γ m ω (parabolicBeta R γ m ω) (parabolicBetaLog R γ m ω) T

/-- Definitional formula for `branchHolError`. -/
theorem branchHolError_apply (R : RatFunc ℂ) (γ : ℂ) (m : ℕ) (ω T : ℂ) :
    branchHolError R γ m ω T =
      holModelErr R γ m ω (parabolicBeta R γ m ω) (parabolicBetaLog R γ m ω) T := by
  rw [branchHolError]

/-- Higher-order $O(\|T\|^{m+1})$ bound for the tail difference between `powShiftSlope`/`log`
terms and their linear parts. -/
lemma holModelErr_tail_isBigO {m : ℕ} (hm : 2 ≤ m) (β : Fin (m - 1) → ℂ) (β_log : ℂ) :
    (fun T : ℂ ↦ (∑ r : Fin (m - 1), β r * (T ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m) -
        (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1))) +
      β_log * (Complex.log (1 + T ^ m) - T ^ m)) =O[𝓝 0] fun T ↦ ‖T‖ ^ (m + 1) := by
  have h2 : (fun T : ℂ ↦ ∑ r : Fin (m - 1), β r * (T ^ (r.1 + 1) *
      powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m) -
      (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1))) =O[𝓝 0] fun T ↦ ‖T‖ ^ (m + 1) := by
    simpa only [Finset.sum_fn] using IsBigO.sum fun r _ ↦
      (powShiftSlope_pow_isBigO hm r.1 _).const_mul_left (β r)
  have htend : Tendsto (fun T : ℂ ↦ T ^ m) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using (continuous_pow m).tendsto (0 : ℂ)
  have hlog : (fun T : ℂ ↦ Complex.log (1 + T ^ m) - T ^ m) =O[𝓝 0] fun T ↦ ‖T‖ ^ (m + 1) :=
    ((Complex.log_sub_self_isBigO.comp_tendsto htend).congr'
      EventuallyEq.rfl EventuallyEq.rfl).trans
      ((pow_isBigO_norm_pow (by omega : m + 1 ≤ m * 2)).congr_left fun T ↦ by
        simp [← pow_mul])
  exact h2.add (IsBigO.const_mul_left hlog _)

/-- Exact cancellation showing `branchHolError R γ m ω =O[𝓝 0] fun T ↦ ‖T‖ ^ (m + 1)`. -/
lemma branchHolError_isBigO {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1) (ω : ℂ) :
    branchHolError R γ m ω =O[𝓝 0] fun T ↦ ‖T‖ ^ (m + 1) := by
  let β := parabolicBeta R γ m ω; let β_log := parabolicBetaLog R γ m ω
  let Φ := holModelPhi R γ m ω β
  have hp := (analyticAt_holModelPhi (m := m) hden hfix hderiv ω β).hasFPowerSeriesAt
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ iteratedDeriv n Φ 0 / n.factorial
  have hps : ∀ T : ℂ, p.partialSum (m + 1) T = (∑ r : Fin (m - 1),
      β r * (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1)) + β_log * T ^ m := fun T ↦ by
    change (∑ k ∈ Finset.range (m + 1), p k fun _ ↦ T) = _
    have h0 : p 0 (fun _ ↦ T) = 0 := by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_zero]
      simp [show Φ 0 = 0 by simp [Φ, holModelPhi, holModelSub]]
    rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ m),
      Finset.sum_range_one, h0, zero_add,
      show p m (fun _ ↦ T) = β_log * T ^ m from by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; rfl,
      Finset.sum_Ico_eq_sum_range (fun k ↦ p k fun _ ↦ T) 1 m,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ p (1 + r) fun _ ↦ T) (m - 1)]
    refine congrArg (· + β_log * T ^ m) (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [Nat.add_comm 1 r.1, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← parabolicBeta_eq_holModelPhi_deriv hm hden hfix hderiv ω r]; ring
  have h1 := (hp.isBigO_sub_partialSum_pow (m + 1)).congr_left fun T ↦ by rw [zero_add, hps T]
  refine (h1.sub (holModelErr_tail_isBigO hm β β_log)).congr_left fun T ↦ ?_
  have hcomb : (∑ r : Fin (m - 1), β r * (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1)) +
      (∑ r : Fin (m - 1), β r * (T ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m) -
        (((m - (r.1 + 1) : ℕ) : ℂ) / m) * T ^ (r.1 + 1))) =
      ∑ r : Fin (m - 1), β r * T ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (T ^ m) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp [branchHolError, holModelErr, Φ, β, β_log]; linear_combination -hcomb

end TaylorElimination

section ModelReductionHelpers

/-- Norm of `leftPow z (-1 / m)` for nonzero `z`. -/
lemma norm_leftPow_neg_inv_nat {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    ‖leftPow z (-(1 : ℂ) / m)‖ = ‖z‖ ^ (-(1 / (m : ℝ))) := by
  rw [show (-(1 : ℂ) / m) = ((-(1 / (m : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    norm_leftPow_ofReal hz]

/-- Threshold radius `R ≥ 4` beyond which `C * x ^ (-p) ≤ ε` for `0 < p` and `0 < ε`. -/
lemma exists_ge_rpow_neg_le {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) (C : ℝ) :
    ∃ R ≥ (4 : ℝ), ∀ x ≥ R, C * x ^ (-p) ≤ ε := by
  let M := max 1 ((max C 0 + 1) / ε)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 4 (M ^ (1 / p)), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith [le_max_left (4 : ℝ) (M ^ (1 / p))]
  have hxM : M ≤ x ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _)
      (le_trans (le_max_right _ _) hx) hp.le
    rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  have hCM : max C 0 * M⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
    linarith [(div_le_iff₀ hε).mp (le_max_right 1 ((max C 0 + 1) / ε) : _ ≤ M)]
  exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hx_pos.le _)).trans
    ((mul_le_mul_of_nonneg_left (by rw [Real.rpow_neg hx_pos.le]; exact inv_anti₀ hM_pos hxM)
      (le_max_right C 0)).trans hCM)

/-- Forward shift identity for `parabolicModelPoly` on `{z : ℂ | z.re < -1}`. -/
lemma parabolicModelPoly_shift {m : ℕ} (hm : m ≠ 0) (α : ℂ)
    (β : Fin (m - 1) → ℂ) (β_log : ℂ) {z : ℂ} (hz : z.re < -1) :
    parabolicModelPoly m α β β_log (z + 1) - parabolicModelPoly m α β β_log z - 1 =
      (∑ r : Fin (m - 1), β r * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (leftPow z (-(1 : ℂ) / m) ^ m)) +
      β_log * Complex.log (1 + leftPow z (-(1 : ℂ) / m) ^ m) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; linarith
  have hTm : leftPow z (-(1 : ℂ) / m) ^ m = z⁻¹ := leftPow_neg_inv_nat_pow hz0 hm
  have hsum : (∑ r : Fin (m - 1), β r * leftPow (z + 1) (((m - (r.1 + 1) : ℕ) : ℂ) / m)) -
      (∑ r : Fin (m - 1), β r * leftPow z (((m - (r.1 + 1) : ℕ) : ℂ) / m)) =
      ∑ r : Fin (m - 1), β r * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1) *
        powShiftSlope (((m - (r.1 + 1) : ℕ) : ℂ) / m) (leftPow z (-(1 : ℂ) / m) ^ m) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    let q : ℂ := (((m - (r.1 + 1) : ℕ) : ℂ) / m)
    rw [show β r * leftPow (z + 1) q - β r * leftPow z q =
      β r * (leftPow z q * ((1 + z⁻¹) ^ q - 1)) by rw [leftPow_add_one hz q]; ring,
      powShiftSlope_eq q z⁻¹, leftPow_frac_sub hz0 hm (by have := r.2; omega), hTm,
      show β r * (z * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1) * (z⁻¹ * powShiftSlope q z⁻¹)) =
        β r * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1) * (z * z⁻¹) * powShiftSlope q z⁻¹ by ring,
      mul_inv_cancel₀ hz0, mul_one]
  rw [parabolicModelPoly_apply, parabolicModelPoly_apply]
  linear_combination hsum + (by rw [← mul_sub, leftLog_add_one_sub hz, hTm] :
    β_log * leftLog (z + 1) - β_log * leftLog z =
      β_log * Complex.log (1 + leftPow z (-(1 : ℂ) / m) ^ m))

/-- Normalized ratio `(parabolicModelPoly m α β β_log z + w) / z`. -/
noncomputable def modelRatio (m : ℕ) (α : ℂ) (β : Fin (m - 1) → ℂ) (β_log z w : ℂ) : ℂ :=
  1 + (∑ r : Fin (m - 1), β r * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1)) +
    z⁻¹ * (α + β_log * leftLog z + w)

/-- Definitional formula for `modelRatio`. -/
theorem modelRatio_apply (m : ℕ) (α : ℂ) (β : Fin (m - 1) → ℂ) (β_log z w : ℂ) :
    modelRatio m α β β_log z w =
      1 + (∑ r : Fin (m - 1), β r * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1)) +
        z⁻¹ * (α + β_log * leftLog z + w) := by rw [modelRatio]

/-- Multiplicative identity
`z * modelRatio m α β β_log z w = parabolicModelPoly m α β β_log z + w`. -/
lemma mul_modelRatio_eq {m : ℕ} (hm : m ≠ 0) (α : ℂ) (β : Fin (m - 1) → ℂ)
    (β_log : ℂ) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    z * modelRatio m α β β_log z w = parabolicModelPoly m α β β_log z + w := by
  have hsum : z * (∑ r : Fin (m - 1), β r * leftPow z (-(1 : ℂ) / m) ^ (r.1 + 1)) =
      ∑ r : Fin (m - 1), β r * leftPow z (((m - (r.1 + 1) : ℕ) : ℂ) / m) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [leftPow_frac_sub hz hm (by have := r.2; omega)]; ring
  rw [parabolicModelPoly_apply, modelRatio_apply]
  linear_combination hsum + (by rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul] :
    z * (z⁻¹ * (α + β_log * leftLog z + w)) = α + β_log * leftLog z + w)

/-- Uniform domain, nonvanishing, model-approximation, and Lipschitz bounds for `s(z, w)`. -/
lemma exists_modelRatio_bounds {R : RatFunc ℂ} {γ : ℂ} {m : ℕ} (hm : 2 ≤ m)
    (hden : R.denom.eval γ ≠ 0) (hfix : R.eval (RingHom.id ℂ) γ = γ)
    (hderiv : deriv (evalRatFunc R) γ = 1) (α : ℂ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδm : δ < 1 / (m : ℝ)) (ω : ℂ) (β : Fin (m - 1) → ℂ) (β_log : ℂ) :
    let E₀ : ℝ := 1 + 1 / (m : ℝ) - δ / 2; let P := parabolicModelPoly m α β β_log
    let s_fn : ℂ → ℂ → ℂ := fun z w ↦ leftPow (P z + w) (-(1 : ℂ) / m)
    ∃ ρ₁ ≥ (4 : ℝ), ∃ C_η ≥ (0 : ℝ), ∃ C_diff ≥ (0 : ℝ), ∃ L_lip ≥ (0 : ℝ),
      ∀ {z : ℂ}, z.re < -ρ₁ →
        (∀ {w : ℂ}, ‖w‖ ≤ 2 →
          ‖modelRatio m α β β_log z w - 1‖ ≤ C_η * ‖z‖ ^ (-(1 / (m : ℝ))) ∧
          0 < (modelRatio m α β β_log z w).re ∧ -(P z + w) ∈ Complex.slitPlane ∧ P z + w ≠ 0 ∧
          s_fn z w = leftPow z (-(1 : ℂ) / m) * (modelRatio m α β β_log z w) ^ (-(1 : ℂ) / m) ∧
          (ratShiftPolyDen R γ).eval (ω * parabolicScale R γ m * s_fn z w) ≠ 0 ∧
          branchQ R γ m ω (s_fn z w) ≠ 0 ∧
          R.denom.eval (γ + ω * parabolicScale R γ m * s_fn z w) ≠ 0 ∧
          AnalyticAt ℂ (branchH R γ m ω) (s_fn z w) ∧
          ‖s_fn z w * branchH R γ m ω (s_fn z w) -
            holModelPhi R γ m ω β (leftPow z (-(1 : ℂ) / m))‖ ≤ C_diff * ‖z‖ ^ (-E₀)) ∧
        (∀ {w₁ w₂ : ℂ}, ‖w₁‖ ≤ 2 → ‖w₂‖ ≤ 2 →
          ‖s_fn z w₁ * branchH R γ m ω (s_fn z w₁) -
            s_fn z w₂ * branchH R γ m ω (s_fn z w₂)‖ ≤ L_lip * ‖z‖ ^ (-E₀) * ‖w₁ - w₂‖) := by
  intro E₀ P s_fn
  have hm0 : m ≠ 0 := by omega
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1m_pos : (0 : ℝ) < 1 / m := by positivity
  have h1m_le1 : 1 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
  obtain ⟨rQ, hrQ, hmemQ, _, hH_an⟩ := exists_radius_branchQ_branchH (m := m) hden hfix hderiv ω
  obtain ⟨L_φ, hLφ_nn, hLip_φ⟩ := exists_lipschitz_on_closedBall
    (fun s hs ↦ analyticAt_id.mul (hH_an s hs)) (half_lt_self hrQ)
  obtain ⟨L_pow, hLpow_nn, hLip_pow⟩ := exists_lipschitz_on_closedBall
    (analyticOnNhd_cpow_neg_inv m) (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  let C_β : ℝ := ∑ r : Fin (m - 1), ‖β r‖
  let C_tail : ℝ := ‖α‖ + 2 + ‖β_log‖ * (2 / δ + 3 * Real.pi / 2)
  obtain ⟨R₁, hR₁, hb₁⟩ :=
    exists_ge_rpow_neg_le h1m_pos (by norm_num : (0 : ℝ) < 1 / 2) (C_β + C_tail)
  obtain ⟨R₂, _, hb₂⟩ := exists_ge_rpow_neg_le h1m_pos (half_pos hrQ) 2
  refine ⟨max R₁ R₂, le_trans hR₁ (le_max_left _ _), C_β + C_tail, by positivity,
    L_φ * L_pow * C_tail, by positivity, L_φ * L_pow, by positivity, fun {z} hz_re ↦ ?_⟩
  have hρ₁_ge4 : (4 : ℝ) ≤ max R₁ R₂ := le_trans hR₁ (le_max_left _ _)
  have hz_neg : z.re < 0 := by linarith
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_neg
  have hz_gt := norm_gt_of_mem_negHalfPlane (by positivity) (mem_negHalfPlane_iff.mpr hz_re)
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by positivity
  let T := leftPow z (-(1 : ℂ) / m)
  have hT_norm : ‖T‖ = ‖z‖ ^ (-(1 / (m : ℝ))) := norm_leftPow_neg_inv_nat hz0 m
  have hT_le1 : ‖T‖ ≤ 1 :=
    hT_norm ▸ Real.rpow_le_one_of_one_le_of_nonpos hz1 (neg_nonpos.mpr h1m_pos.le)
  let Bz : ℂ := 1 + ∑ r : Fin (m - 1), β r * T ^ (r.1 + 1)
  have hBz_sub : ‖Bz - 1‖ ≤ C_β * ‖z‖ ^ (-(1 / (m : ℝ))) := by
    rw [show Bz - 1 = ∑ r : Fin (m - 1), β r * T ^ (r.1 + 1) by dsimp [Bz]; ring, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (by
      simpa [hT_norm] using pow_le_pow_of_le_one (norm_nonneg T) hT_le1 (by omega : 1 ≤ r.1 + 1))
      (norm_nonneg _)
  have hBz_ball : Bz ∈ closedBall 1 (1 / 2) := mem_closedBall.mpr (by
    rw [dist_eq_norm]; exact hBz_sub.trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by dsimp [C_tail]; positivity)) (by positivity)).trans
      (hb₁ ‖z‖ (le_trans (le_max_left _ _) hz_gt.le))))
  have htail_bd : ∀ {w : ℂ}, ‖w‖ ≤ 2 →
      ‖z⁻¹ * (α + β_log * leftLog z + w)‖ ≤ C_tail * ‖z‖ ^ (-1 + δ / 2) := fun {w} hw ↦ by
    have hlog1 := norm_leftLog_le hz_neg hz1
    have hlog2 : Real.log ‖z‖ ≤ (2 / δ) * ‖z‖ ^ (δ / 2) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (δ / 2))
      rw [Real.log_rpow hz_pos] at h
      exact ((le_div_iff₀ (half_pos hδ0)).mpr (by linarith : Real.log ‖z‖ * (δ / 2) ≤
        ‖z‖ ^ (δ / 2))).trans_eq (by ring)
    have h1_le : 1 ≤ ‖z‖ ^ (δ / 2) := Real.one_le_rpow hz1 (half_pos hδ0).le
    have hnum : ‖α + β_log * leftLog z + w‖ ≤ C_tail * ‖z‖ ^ (δ / 2) := by
      have ha := norm_add_le (α + β_log * leftLog z) w
      have hb := norm_add_le α (β_log * leftLog z); rw [norm_mul] at hb
      have ht2 : ‖β_log‖ * ‖leftLog z‖ ≤ ‖β_log‖ * ((2 / δ + 3 * Real.pi / 2) * ‖z‖ ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_pos]) (norm_nonneg _)
      dsimp [C_tail]; nlinarith [norm_nonneg α, norm_nonneg β_log]
    rw [norm_mul, norm_inv, ← Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm (‖z‖ ^ (-1 : ℝ)), mul_assoc, ← Real.rpow_add hz_pos])
  have hcpow_le2 : ∀ {u : ℂ}, u ∈ closedBall 1 (1 / 2) →
      ‖u ^ (-(1 : ℂ) / m)‖ ≤ 2 := fun {u} hu ↦ by
    have hu_norm : ‖u - 1‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using mem_closedBall.mp hu
    have hu_ge : 1 / 2 ≤ ‖u‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) u; rw [norm_one, norm_sub_rev] at h1; linarith
    rw [show (-(1 : ℂ) / m) = ((-(1 / (m : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_ofReal_eq (norm_pos_iff.mp (by linarith))]
    have hle1 := Real.rpow_le_rpow_of_nonpos (by norm_num) hu_ge (neg_nonpos.mpr h1m_pos.le)
    have hle2 : (1 / 2 : ℝ) ^ (-(1 / (m : ℝ))) = (2 : ℝ) ^ (1 / (m : ℝ)) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    have hle3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1m_le1
    rw [Real.rpow_one] at hle3; linarith
  have hs0_ball : holModelSub m β T ∈ closedBall 0 (rQ / 2) := by
    rw [mem_closedBall, dist_zero_right, holModelSub_apply, norm_mul, hT_norm]
    exact (by nlinarith [hcpow_le2 hBz_ball, Real.rpow_nonneg hz_pos.le (-(1 / (m : ℝ)))] :
      _ ≤ 2 * ‖z‖ ^ (-(1 / (m : ℝ)))).trans (hb₂ ‖z‖ (le_trans (le_max_right _ _) hz_gt.le))
  have hη_props : ∀ {w : ℂ}, ‖w‖ ≤ 2 →
      ‖modelRatio m α β β_log z w - 1‖ ≤ (C_β + C_tail) * ‖z‖ ^ (-(1 / (m : ℝ))) ∧
      modelRatio m α β β_log z w ∈ closedBall 1 (1 / 2) ∧ 0 < (modelRatio m α β β_log z w).re ∧
      s_fn z w = T * (modelRatio m α β β_log z w) ^ (-(1 : ℂ) / m) ∧
      s_fn z w ∈ closedBall 0 (rQ / 2) := fun {w} hw ↦ by
    let η := modelRatio m α β β_log z w
    have hη_bd : ‖η - 1‖ ≤ (C_β + C_tail) * ‖z‖ ^ (-(1 / (m : ℝ))) := by
      have h1 : (1 / (m : ℝ) : ℝ) ≤ 1 / 2 := (one_div_le_one_div hm_pos (by norm_num)).mpr hm_ge2
      have ht := (htail_bd hw).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith : -1 + δ / 2 ≤ -(1 / (m : ℝ))))
        (by dsimp [C_tail]; positivity))
      rw [show η - 1 = (Bz - 1) + z⁻¹ * (α + β_log * leftLog z + w) by
        dsimp [η, Bz]; rw [modelRatio_apply]; ring]
      linarith [norm_add_le (Bz - 1) (z⁻¹ * (α + β_log * leftLog z + w)), hBz_sub, ht]
    have hη_sub := hη_bd.trans (hb₁ ‖z‖ (le_trans (le_max_left _ _) hz_gt.le))
    have hη_ball : η ∈ closedBall 1 (1 / 2) :=
      mem_closedBall.mpr (by simpa [dist_eq_norm] using hη_sub)
    have hη_re : 0 < η.re := by
      have habs := (Complex.abs_re_le_norm (η - 1)).trans hη_sub
      rw [Complex.sub_re, Complex.one_re] at habs; linarith [(abs_le.mp habs).1]
    have hs_eq : s_fn z w = T * η ^ (-(1 : ℂ) / m) := by
      dsimp [s_fn, T]
      rw [← mul_modelRatio_eq hm0 α β β_log hz0 w, leftPow_mul_of_re_neg_re_pos hz_neg hη_re]
    refine ⟨hη_bd, hη_ball, hη_re, hs_eq, ?_⟩
    rw [mem_closedBall, dist_zero_right, hs_eq, norm_mul, hT_norm]
    exact (by nlinarith [hcpow_le2 hη_ball, Real.rpow_nonneg hz_pos.le (-(1 / (m : ℝ)))] :
      _ ≤ 2 * ‖z‖ ^ (-(1 / (m : ℝ)))).trans (hb₂ ‖z‖ (le_trans (le_max_right _ _) hz_gt.le))
  refine ⟨fun {w} hw ↦ ?_, fun {w₁ w₂} hw₁ hw₂ ↦ ?_⟩
  · obtain ⟨hη_bd, hη_ball, hη_re, hs_eq, hs_ball⟩ := hη_props hw
    have hslit : -(P z + w) ∈ Complex.slitPlane :=
      mul_modelRatio_eq hm0 α β β_log hz0 w ▸ (leftLog_mul_of_re_neg_re_pos hz_neg hη_re).1
    have hs_memQ := closedBall_subset_ball (half_lt_self hrQ) hs_ball
    refine ⟨hη_bd, hη_re, hslit, fun h ↦ by simp [h] at hslit, hs_eq, (hmemQ _ hs_memQ).1,
      (hmemQ _ hs_memQ).2.1, (hmemQ _ hs_memQ).2.2, hH_an _ hs_memQ, ?_⟩
    have hs_diff : ‖s_fn z w - holModelSub m β T‖ ≤ L_pow * C_tail * ‖z‖ ^ (-E₀) := by
      rw [hs_eq, holModelSub_apply, ← mul_sub, norm_mul, hT_norm]
      have hlip := hLip_pow _ hη_ball _ hBz_ball
      rw [show modelRatio m α β β_log z w - Bz = z⁻¹ * (α + β_log * leftLog z + w) by
        dsimp [Bz]; rw [modelRatio_apply]; ring] at hlip
      exact (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left (htail_bd hw)
        hLpow_nn)) (Real.rpow_nonneg hz_pos.le (-(1 / (m : ℝ))))).trans_eq (by
        rw [show ‖z‖ ^ (-(1 / (m : ℝ))) * (L_pow * (C_tail * ‖z‖ ^ (-1 + δ / 2))) =
          L_pow * C_tail * (‖z‖ ^ (-(1 / (m : ℝ))) * ‖z‖ ^ (-1 + δ / 2)) by ring,
          ← Real.rpow_add hz_pos]; congr 2; dsimp [E₀]; ring)
    exact (by simpa [holModelPhi_apply] using hLip_φ _ hs_ball _ hs0_ball :
      ‖s_fn z w * branchH R γ m ω (s_fn z w) - holModelPhi R γ m ω β T‖ ≤ _).trans
      (by have := mul_le_mul_of_nonneg_left hs_diff hLφ_nn; linarith)
  · obtain ⟨_, hη₁_ball, _, hs₁_eq, hs₁_ball⟩ := hη_props hw₁
    obtain ⟨_, hη₂_ball, _, hs₂_eq, hs₂_ball⟩ := hη_props hw₂
    have hs_diff : ‖s_fn z w₁ - s_fn z w₂‖ ≤ L_pow * ‖z‖ ^ (-E₀) * ‖w₁ - w₂‖ := by
      rw [hs₁_eq, hs₂_eq, ← mul_sub, norm_mul, hT_norm]
      have hlip := hLip_pow _ hη₁_ball _ hη₂_ball
      rw [show modelRatio m α β β_log z w₁ - modelRatio m α β β_log z w₂ = z⁻¹ * (w₁ - w₂) by
        rw [modelRatio_apply, modelRatio_apply]; ring, norm_mul, norm_inv,
        ← Real.rpow_neg_one] at hlip
      have hm1 := mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg hz_pos.le (-(1 / (m : ℝ))))
      rw [show ‖z‖ ^ (-(1 / (m : ℝ))) * (L_pow * (‖z‖ ^ (-1 : ℝ) * ‖w₁ - w₂‖)) =
        L_pow * (‖z‖ ^ (-(1 / (m : ℝ))) * ‖z‖ ^ (-1 : ℝ)) * ‖w₁ - w₂‖ by ring,
        ← Real.rpow_add hz_pos] at hm1
      have hle_exp : -(1 / (m : ℝ)) + -1 ≤ -E₀ := by dsimp [E₀]; linarith
      exact hm1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hz1 hle_exp) hLpow_nn) (norm_nonneg _))
    exact (hLip_φ _ hs₁_ball _ hs₂_ball).trans
      (by have := mul_le_mul_of_nonneg_left hs_diff hLφ_nn; linarith)

end ModelReductionHelpers

end Papers.arxiv_2502_03955
