module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.StepProductAsymptotics
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Stochastic Approximation Core Machinery and Subcritical Rate Engine

Formalizes the quadratic Taylor remainder bound on compact intervals, Duflo's weighted Cesàro
limit lemma (Lemma 2.2.13), stopped second-moment recurrence bounds, and the subcritical
almost-sure convergence rate (`0 < τ < 1/2`) for non-autonomous 1D stochastic approximations.

## Main declarations

* `Papers.arxiv_2507_14626.quadratic_taylor_remainder_Icc`: second-order Taylor remainder bound
  on a closed interval around a fixed point.
* `Papers.arxiv_2507_14626.duflo_lem_2_2_13`: weighted Cesàro / Toeplitz mean convergence for
  divergent nonnegative weights.
* `Papers.arxiv_2507_14626.stepNoise`, `Papers.arxiv_2507_14626.driftRem`: martingale
  difference noise and drift remainder decomposition along `S_n / n`.
* `Papers.arxiv_2507_14626.stoppedSqIntegral_closed_bound`: stopped second-moment estimate on
  good tail prefixes.
* `Papers.arxiv_2507_14626.sa_rate_ae_of_lt_half`: almost-sure convergence of
  `n^τ (S_n / n - y*)` when `0 < τ < 1/2`.

## Source correspondence

* `Revision_first_draft.tex`:
  - Taylor remainder for `\hat{h}` and `h` near fixed point: `quadratic_taylor_remainder_Icc`.
  - Duflo Lemma 2.2.13: `duflo_lem_2_2_13`.
  - Iterated SA decomposition, stopped second-moment bound, and `0 < τ < 1/2` convergence:
    `walkPosition_div_sub_iterated_eq`, `stoppedSqIntegral_closed_bound`, `sa_rate_ae_of_lt_half`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Quadratic Taylor Remainder and Weighted Cesàro Limit -/

private lemma antitone_signed_lin {φ' g'' : ℝ → ℝ} {a b M₂ s : ℝ}
    (hφ'_cont : ContinuousOn φ' (Icc a b))
    (hφ'_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt φ' (g'' x) (Icc a b) x)
    (hM₂ : ∀ x ∈ Icc a b, |g'' x| ≤ M₂) (hs : |s| ≤ 1) :
    AntitoneOn (fun x ↦ s * φ' x - M₂ * x) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ s * g'' x - M₂) (convex_Icc a b)
    ((continuousOn_const.mul hφ'_cont).sub (continuousOn_const.mul continuousOn_id))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hd := ((hφ'_deriv x (interior_subset hx)).mono interior_subset).const_mul s |>.fun_sub
      (((hasDerivAt_id' x).const_mul M₂).hasDerivWithinAt (s := interior (Icc a b)))
    simpa only [mul_one] using hd
  · have h1 := hM₂ x (interior_subset hx)
    have h2 : |s * g'' x| ≤ M₂ := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by rwa [one_mul])
    linarith [(abs_le.mp h2).2]

private lemma antitone_quad_side {φ φ' : ℝ → ℝ} {u v yStar M₂ s sg : ℝ}
    (hsub : Icc u v ⊆ Icc (min u v) (max u v))
    (hcont : ContinuousOn φ (Icc u v))
    (hderiv : ∀ x ∈ Icc u v, HasDerivWithinAt φ (φ' x) (Icc u v) x)
    (hbnd : ∀ x ∈ Icc u v, |φ' x| ≤ M₂ * |x - yStar|) (hs : |s| ≤ 1)
    (hsg : sg = -1 ∨ sg = 1)
    (hsign : ∀ x ∈ interior (Icc u v), sg * (x - yStar) = -|x - yStar|) :
    AntitoneOn (fun x ↦ s * φ x + sg * (M₂ / 2) * (x - yStar) ^ 2) (Icc u v) := by
  let _ := hsub; let _ := hsg
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x ↦ s * φ' x + sg * M₂ * (x - yStar)) (convex_Icc u v)
    ((continuousOn_const.mul hcont).add
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hdsub : HasDerivAt (fun y ↦ y - yStar) 1 x := (hasDerivAt_id' x).sub_const yStar
    have hd2 : HasDerivWithinAt (fun y : ℝ ↦ (y - yStar) ^ 2)
        (2 * (x - yStar)) (interior (Icc u v)) x := by
      have hsq : (fun y : ℝ ↦ (y - yStar) ^ 2) = fun y ↦ (y - yStar) * (y - yStar) := by
        ext y; ring
      rw [hsq]
      convert (hdsub.fun_mul hdsub).hasDerivWithinAt (s := interior (Icc u v)) using 1
      ring
    have hd := (((hderiv x (interior_subset hx)).mono interior_subset).const_mul s).fun_add
      (hd2.const_mul (sg * (M₂ / 2)))
    convert hd using 1
    ring
  · have h1 := hbnd x (interior_subset hx)
    have h2 : |s * φ' x| ≤ M₂ * |x - yStar| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by rwa [one_mul])
    have h3 := (abs_le.mp h2).2
    have h4 : |x - yStar| = -(sg * (x - yStar)) := by rw [hsign x hx, neg_neg]
    rw [h4] at h3
    linarith

/-- Second-order Taylor remainder bound on a closed interval around a fixed point: if `g` has
derivative `g'` and second derivative `g''` on `[a, b]` with `|g''| ≤ M₂`, `g yStar = yStar`, and
`g' yStar = 1 - τ`, then `|g y - y + τ * (y - yStar)| ≤ (M₂ / 2) * (y - yStar)^2` on `[a, b]`. -/
theorem quadratic_taylor_remainder_Icc {g g' g'' : ℝ → ℝ} {a b yStar τ M₂ : ℝ}
    (hyStar : yStar ∈ Icc a b) (hgyStar : g yStar = yStar) (hg'yStar : g' yStar = 1 - τ)
    (hderiv1 : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hderiv2 : ∀ x ∈ Icc a b, HasDerivWithinAt g' (g'' x) (Icc a b) x)
    (hM₂ : ∀ x ∈ Icc a b, |g'' x| ≤ M₂) :
    ∀ y ∈ Icc a b, |g y - y + τ * (y - yStar)| ≤ (M₂ / 2) * (y - yStar) ^ 2 := by
  let φ : ℝ → ℝ := fun x ↦ g x - x + τ * (x - yStar)
  let φ' : ℝ → ℝ := fun x ↦ g' x - 1 + τ
  have hφ_at : φ yStar = 0 := by dsimp [φ]; rw [hgyStar]; ring
  have hφ'_at : φ' yStar = 0 := by dsimp [φ']; rw [hg'yStar]; ring
  have hφ_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt φ (φ' x) (Icc a b) x := fun x hx ↦ by
    have h1 := ((hderiv1 x hx).fun_sub ((hasDerivAt_id' x).hasDerivWithinAt (s := Icc a b))).fun_add
      ((((hasDerivAt_id' x).sub_const yStar).const_mul τ).hasDerivWithinAt (s := Icc a b))
    simpa only [φ, φ', mul_one] using h1
  have hφ'_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt φ' (g'' x) (Icc a b) x := fun x hx ↦
    ((hderiv2 x hx).sub_const 1).add_const τ
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun x hx ↦ (hφ'_deriv x hx).continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun x hx ↦ (hφ_deriv x hx).continuousWithinAt
  have hanti_hi := antitone_signed_lin hφ'_cont hφ'_deriv hM₂ (by norm_num : |(1 : ℝ)| ≤ 1)
  have hanti_lo := antitone_signed_lin hφ'_cont hφ'_deriv hM₂ (by norm_num : |(-1 : ℝ)| ≤ 1)
  have hφ'_bnd : ∀ x ∈ Icc a b, |φ' x| ≤ M₂ * |x - yStar| := fun x hx ↦ by
    rcases le_total yStar x with hyx | hxy
    · have h1 := hanti_hi hyStar hx hyx; have h2 := hanti_lo hyStar hx hyx
      simp only [hφ'_at, one_mul, neg_one_mul] at h1 h2
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h1 := hanti_hi hx hyStar hxy; have h2 := hanti_lo hx hyStar hxy
      simp only [hφ'_at, one_mul, neg_one_mul] at h1 h2
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro y hy
  rcases le_total yStar y with hyy | hyy
  · have hsub : Icc yStar y ⊆ Icc a b := Icc_subset_Icc hyStar.1 hy.2
    have ha (s : ℝ) (hs : |s| ≤ 1) := antitone_quad_side (u := yStar) (v := y) (sg := -1)
      (by intro _ h; exact ⟨min_le_of_left_le h.1, le_max_of_le_right h.2⟩)
      (hφ_cont.mono hsub) (fun x hx ↦ (hφ_deriv x (hsub hx)).mono hsub)
      (fun x hx ↦ hφ'_bnd x (hsub hx)) hs (Or.inl rfl)
      (fun x hx ↦ by rw [abs_of_nonneg (sub_nonneg.mpr (interior_subset hx).1)]; ring)
    have h1 := ha 1 (by norm_num) ⟨le_rfl, hyy⟩ ⟨hyy, le_rfl⟩ hyy
    have h2 := ha (-1) (by norm_num) ⟨le_rfl, hyy⟩ ⟨hyy, le_rfl⟩ hyy
    simp only [hφ_at, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, one_mul, neg_mul] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hsub : Icc y yStar ⊆ Icc a b := Icc_subset_Icc hy.1 hyStar.2
    have ha (s : ℝ) (hs : |s| ≤ 1) := antitone_quad_side (u := y) (v := yStar) (sg := 1)
      (by intro _ h; exact ⟨min_le_of_left_le h.1, le_max_of_le_right h.2⟩)
      (hφ_cont.mono hsub) (fun x hx ↦ (hφ_deriv x (hsub hx)).mono hsub)
      (fun x hx ↦ hφ'_bnd x (hsub hx)) hs (Or.inr rfl)
      (fun x hx ↦ by rw [abs_of_nonpos (sub_nonpos.mpr (interior_subset hx).2)]; ring)
    have h1 := ha 1 (by norm_num) ⟨le_rfl, hyy⟩ ⟨hyy, le_rfl⟩ hyy
    have h2 := ha (-1) (by norm_num) ⟨le_rfl, hyy⟩ ⟨hyy, le_rfl⟩ hyy
    simp only [hφ_at, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, one_mul, neg_one_mul] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Weighted Cesàro / Toeplitz mean convergence: if `w i ≥ 0` for `i ≥ n₀` with divergent partial
sums `∑_{i=n₀}^n w_i → +∞` and `a_i → L`, then `(∑_{i=n₀}^n w_i a_i) / ∑_{i=n₀}^n w_i → L`. -/
theorem duflo_lem_2_2_13 {n₀ : ℕ} {w a : ℕ → ℝ} {L : ℝ} (hw_nn : ∀ i ≥ n₀, 0 ≤ w i)
    (hw_top : Tendsto (fun n ↦ ∑ i ∈ Finset.Icc n₀ n, w i) atTop atTop)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n ↦ (∑ i ∈ Finset.Icc n₀ n, w i * a i) / ∑ i ∈ Finset.Icc n₀ n, w i)
      atTop (𝓝 L) := by
  let W : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.Icc n₀ n, w i
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (ha.eventually (Metric.ball_mem_nhds L (half_pos hε)))
  let K := max n₀ K₀
  let C := ∑ i ∈ Finset.Ico n₀ K, w i * |a i - L|
  have hWn_pos_ev : ∀ᶠ n in atTop, 0 < W n := hw_top.eventually (eventually_gt_atTop 0)
  have hC_lim : Tendsto (fun n ↦ C / W n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hw_top
  filter_upwards [eventually_ge_atTop K, hWn_pos_ev,
    hC_lim.eventually (gt_mem_nhds (half_pos hε))] with n hn hWn hCW
  rw [Real.dist_eq]
  have hsum_eq : ∑ i ∈ Finset.Icc n₀ n, w i * (a i - L) =
      (∑ i ∈ Finset.Icc n₀ n, w i * a i) - L * W n := by
    dsimp [W]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ L]
  have hdiff : (∑ i ∈ Finset.Icc n₀ n, w i * a i) / W n - L =
      (∑ i ∈ Finset.Icc n₀ n, w i * (a i - L)) / W n := by
    rw [hsum_eq, sub_div, mul_div_cancel_right₀ _ hWn.ne']
  rw [hdiff, abs_div, abs_of_pos hWn, div_lt_iff₀ hWn]
  have hunion : Finset.Icc n₀ n = Finset.Ico n₀ K ∪ Finset.Icc K n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico n₀ K) (Finset.Icc K n) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hi1 hi2; omega
  have hsplit : ∑ i ∈ Finset.Icc n₀ n, w i * |a i - L| =
      C + ∑ i ∈ Finset.Icc K n, w i * |a i - L| := by
    rw [hunion, Finset.sum_union hdisj]
  have htail : ∑ i ∈ Finset.Icc K n, w i * |a i - L| ≤ W n * (ε / 2) := by
    calc ∑ i ∈ Finset.Icc K n, w i * |a i - L|
        ≤ ∑ i ∈ Finset.Icc K n, w i * (ε / 2) := Finset.sum_le_sum fun i hi ↦ by
          have hiK : K₀ ≤ i := (le_max_right n₀ K₀).trans (Finset.mem_Icc.mp hi).1
          have hin : n₀ ≤ i := (le_max_left n₀ K₀).trans (Finset.mem_Icc.mp hi).1
          exact mul_le_mul_of_nonneg_left (Real.dist_eq (a i) L ▸ (hK₀ i hiK).le) (hw_nn i hin)
      _ = (∑ i ∈ Finset.Icc K n, w i) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ W n * (ε / 2) := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (le_max_left n₀ K₀))
            fun i hi _ ↦ hw_nn i (Finset.mem_Icc.mp hi).1) (half_pos hε).le
  have hnum : |∑ i ∈ Finset.Icc n₀ n, w i * (a i - L)| ≤ C + W n * (ε / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [abs_mul, abs_of_nonneg (hw_nn i (Finset.mem_Icc.mp hi).1)], hsplit]
      linarith
  have hCW' : C < (ε / 2) * W n := by rwa [div_lt_iff₀ hWn] at hCW
  linarith

/-! ### Power-Sum and Contraction-Product Helpers -/

section PowerAndProductHelpers

private lemma rpow_mvt_step {a b p : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ξ ∈ Ioo a b, b ^ p - a ^ p = p * ξ ^ (p - 1) * (b - a) := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun u : ℝ ↦ u ^ p) (p * x ^ (p - 1)) x := fun x hx ↦ by
    simpa using Real.hasDerivAt_rpow_const (p := p) (x := x) (Or.inl (by linarith [hx.1]))
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Icc a b) := fun x hx ↦
    (Real.continuousAt_rpow_const x p (Or.inl (by linarith [hx.1]))).continuousWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ p)
    (fun x ↦ p * x ^ (p - 1)) hab hcont hd
  exact ⟨ξ, hξ, (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hmv.symm⟩

/-- Summability of `((i : ℝ) + 1) ^ α` whenever `α < -1`. -/
theorem summable_one_add_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ α) := by
  have hneg : 0 < -(α + 1) := by linarith
  have hstep : ∀ t : ℕ, (((t + 1 : ℕ) : ℝ) + 1) ^ α ≤
      (-(α + 1))⁻¹ * (((t : ℝ) + 1) ^ (α + 1) - (((t + 1 : ℕ) : ℝ) + 1) ^ (α + 1)) := fun t ↦ by
    obtain ⟨ξ, hξ, hsl⟩ := rpow_mvt_step (p := α + 1) (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      (by linarith : (t : ℝ) + 1 < (t : ℝ) + 2)
    have hpow : ((t : ℝ) + 2) ^ α ≤ ξ ^ α :=
      Real.rpow_le_rpow_of_nonpos (lt_trans (by positivity) hξ.1) hξ.2.le (by linarith)
    rw [show ((t : ℝ) + 2) - ((t : ℝ) + 1) = 1 by ring, mul_one, show α + 1 - 1 = α by ring]
      at hsl
    rw [show (((t + 1 : ℕ) : ℝ) + 1) = (t : ℝ) + 2 by push_cast; ring]
    calc ((t : ℝ) + 2) ^ α ≤ ξ ^ α := hpow
      _ = (-(α + 1))⁻¹ * (-(α + 1) * ξ ^ α) := (inv_mul_cancel_left₀ hneg.ne' _).symm
      _ = (-(α + 1))⁻¹ * (((t : ℝ) + 1) ^ (α + 1) - ((t : ℝ) + 2) ^ (α + 1)) := by
          rw [show -(α + 1) * ξ ^ α = -((α + 1) * ξ ^ α) by ring, ← hsl]; ring
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := (-(α + 1))⁻¹)
    (fun t ↦ Real.rpow_nonneg (by positivity) _) fun N ↦ ?_
  have htel : ∑ t ∈ Finset.range N, (((t + 1 : ℕ) : ℝ) + 1) ^ α ≤
      (-(α + 1))⁻¹ * ((1 : ℝ) - (((N : ℝ) + 1) ^ (α + 1))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hcast : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 := by push_cast; ring
      linarith [ih, hstep N, hcast]
  have hnonneg : 0 ≤ (-(α + 1))⁻¹ * ((N : ℝ) + 1) ^ (α + 1) :=
    mul_nonneg (inv_nonneg.mpr hneg.le) (Real.rpow_nonneg (by positivity) _)
  linarith

/-- Upper bound for partial sums `∑_{t=n₀}^m (t + 1)^α` when `α > -1`. -/
theorem sum_Icc_rpow_le_of_gt (n₀ m : ℕ) {α : ℝ} (hα : -1 < α) :
    ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1) ^ α ≤ 1 + (α + 1)⁻¹ * ((m : ℝ) + 2) ^ (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  by_cases hα0 : 0 ≤ α
  · have hstep : ∀ t : ℕ, ((t : ℝ) + 1) ^ α ≤
        (α + 1)⁻¹ * (((t + 1 : ℕ) : ℝ) + 1) ^ (α + 1) -
        (α + 1)⁻¹ * ((t : ℝ) + 1) ^ (α + 1) := fun t ↦ by
      obtain ⟨ξ, hξ, hsl⟩ := rpow_mvt_step (p := α + 1) (by positivity : (0 : ℝ) < (t : ℝ) + 1)
        (by linarith : (t : ℝ) + 1 < (t : ℝ) + 2)
      rw [show (t : ℝ) + 2 - ((t : ℝ) + 1) = 1 by ring, mul_one, show α + 1 - 1 = α by ring]
        at hsl
      have hsl' : (((t + 1 : ℕ) : ℝ) + 1) ^ (α + 1) - ((t : ℝ) + 1) ^ (α + 1) =
          (α + 1) * ξ ^ α := by
        push_cast; rw [show (t : ℝ) + 1 + 1 = (t : ℝ) + 2 by ring]; exact hsl
      calc ((t : ℝ) + 1) ^ α ≤ ξ ^ α := Real.rpow_le_rpow (by positivity) hξ.1.le hα0
        _ = (α + 1)⁻¹ * ((α + 1) * ξ ^ α) := (inv_mul_cancel_left₀ hα1.ne' _).symm
        _ = _ := by rw [← hsl']; ring
    have htel : ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), ((t : ℝ) + 1) ^ α ≤
        (α + 1)⁻¹ * (((k + 1 : ℕ) : ℝ) + 1) ^ (α + 1) - (α + 1)⁻¹ := fun k ↦ by
      induction k with
      | zero => simpa using hstep 0
      | succ k ih => rw [Finset.sum_range_succ]; linarith [ih, hstep (k + 1)]
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp ht).2) :
        Finset.Icc n₀ m ⊆ Finset.range (m + 1))
      fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _).trans (htel m)
    rw [show (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 by push_cast; ring] at hle
    linarith [inv_nonneg.mpr hα1.le]
  · push Not at hα0
    have hstep1 : ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) ^ α ≤
        (α + 1)⁻¹ * ((t : ℝ) + 1) ^ (α + 1) - (α + 1)⁻¹ * (t : ℝ) ^ (α + 1) := fun t ht ↦ by
      have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨ξ, hξ, hsl⟩ := rpow_mvt_step (p := α + 1) ht0 (by linarith : (t : ℝ) < (t : ℝ) + 1)
      rw [show (t : ℝ) + 1 - (t : ℝ) = 1 by ring, mul_one, show α + 1 - 1 = α by ring] at hsl
      calc ((t : ℝ) + 1) ^ α ≤ ξ ^ α :=
            Real.rpow_le_rpow_of_nonpos (lt_trans ht0 hξ.1) hξ.2.le hα0.le
        _ = (α + 1)⁻¹ * ((α + 1) * ξ ^ α) := (inv_mul_cancel_left₀ hα1.ne' _).symm
        _ = _ := by rw [← hsl]; ring
    have htel : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, ((t : ℝ) + 1) ^ α ≤
        (α + 1)⁻¹ * ((k : ℝ) + 1) ^ (α + 1) := fun k ↦ by
      induction k with
      | zero => simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]; positivity
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        have hs := hstep1 (k + 1) (by omega); push_cast at hs ⊢; linarith
    have hsub : Finset.Icc n₀ m ⊆ insert 0 (Finset.Icc 1 m) := fun t ht ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert] at ht ⊢; omega
    have hsplit : ∑ t ∈ Finset.Icc n₀ m, ((t : ℝ) + 1) ^ α ≤
        1 + ∑ t ∈ Finset.Icc 1 m, ((t : ℝ) + 1) ^ α :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _)
        |>.trans_eq (by rw [Finset.sum_insert (by simp)]; simp)
    have hpow_le := Real.rpow_le_rpow (by positivity) (by linarith : (m : ℝ) + 1 ≤ (m : ℝ) + 2)
      hα1.le
    nlinarith [htel m, mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hα1.le)]

/-- Decay `((n : ℝ) + 1) ^ (-γ) → 0` for `0 < γ`. -/
theorem tendsto_one_add_rpow_neg_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-γ)) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop hγ).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).congr fun _ ↦ rfl

/-- Decay `((n : ℝ) + 1) ^ β * ∑_{i=n₀}^n (i + 1)^α → 0` whenever `β < 0` and `β + α + 1 < 0`. -/
theorem tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt {n₀ : ℕ} {β α : ℝ} (hβ : β < 0)
    (hβα : β + α + 1 < 0) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ α)
      atTop (𝓝 0) := by
  let α' := max α (-1 + (-β) / 2)
  have hα'1 : -1 < α' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsum_exp : β + α' + 1 < 0 := by
    dsimp [α']; rcases le_total α (-1 + (-β) / 2) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; exact hβα
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ β) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_one_add_rpow_neg_zero (by linarith : 0 < -β)
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (β + α' + 1)) atTop (𝓝 0) := by
    simpa [neg_neg] using tendsto_one_add_rpow_neg_zero (by linarith : 0 < -(β + α' + 1))
  let C := (α' + 1)⁻¹ * (2 : ℝ) ^ (α' + 1)
  refine squeeze_zero
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
    (fun n ↦ ?_) (by simpa using h1.add (h2.const_mul C))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle_sum : ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ α ≤
      1 + (α' + 1)⁻¹ * ((n : ℝ) + 2) ^ (α' + 1) :=
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (le_max_left α _)).trans
      (sum_Icc_rpow_le_of_gt n₀ n hα'1)
  have h2n : ((n : ℝ) + 2) ^ (α' + 1) ≤ (2 : ℝ) ^ (α' + 1) * ((n : ℝ) + 1) ^ (α' + 1) :=
    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans_eq
      (Real.mul_rpow (by norm_num) hn1.le)
  have hpos : 0 ≤ (α' + 1)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ((n : ℝ) + 1) ^ β * ∑ i ∈ Finset.Icc n₀ n, ((i : ℝ) + 1) ^ α
      ≤ ((n : ℝ) + 1) ^ β * (1 + C * ((n : ℝ) + 1) ^ (α' + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hle_sum, mul_le_mul_of_nonneg_left h2n hpos])
          (Real.rpow_nonneg hn1.le _)
    _ = ((n : ℝ) + 1) ^ β + C * (((n : ℝ) + 1) ^ β * ((n : ℝ) + 1) ^ (α' + 1)) := by ring
    _ = ((n : ℝ) + 1) ^ β + C * ((n : ℝ) + 1) ^ (β + α' + 1) := by
        rw [← Real.rpow_add hn1, show β + (α' + 1) = β + α' + 1 by ring]

/-- Two-sided polynomial envelope
`c_lo * (m + 1)^(-τ) ≤ stepContractionProd N₁ τ m ≤ c_hi * (m + 1)^(-τ)`. -/
theorem stepContractionProd_two_sided_bound {N₁ : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hN₁ : 2 * τ < (N₁ : ℝ) + 1) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ ∀ m : ℕ,
      c_lo * ((m : ℝ) + 1) ^ (-τ) ≤ stepContractionProd N₁ τ m ∧
      stepContractionProd N₁ τ m ≤ c_hi * ((m : ℝ) + 1) ^ (-τ) := by
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow hτ hN₁
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hc_lim.eventually (Icc_mem_nhds (by linarith : c / 2 < c) (by linarith : c < 2 * c)))
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ m
  let S := Finset.range (K + 1)
  have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  let c_lo := min (c / 2) (S.inf' hSne f)
  let c_hi := max (2 * c) (S.sup' hSne f)
  have hlo_pos : 0 < c_lo := lt_min (half_pos hc_pos) ((Finset.lt_inf'_iff hSne).mpr fun m _ ↦
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (stepContractionProd_pos hN₁ m))
  refine ⟨c_lo, c_hi, hlo_pos,
    (min_le_left _ _).trans ((by linarith : c / 2 ≤ 2 * c).trans (le_max_left _ _)), fun m ↦ ?_⟩
  have hf_bnd : c_lo ≤ f m ∧ f m ≤ c_hi := by
    by_cases hmK : m < K + 1
    · exact ⟨(min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_range.mpr hmK)),
        (Finset.le_sup' f (Finset.mem_range.mpr hmK)).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_left _ _).trans (hK m (by omega)).1,
        (hK m (by omega)).2.trans (le_max_left _ _)⟩
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmul : ((m : ℝ) + 1) ^ (-τ) * f m = stepContractionProd N₁ τ m := by
    dsimp [f]; rw [← mul_assoc, ← Real.rpow_add hm1, neg_add_cancel, Real.rpow_zero, one_mul]
  have hneg_nn : 0 ≤ ((m : ℝ) + 1) ^ (-τ) := Real.rpow_nonneg hm1.le _
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hf_bnd.1 hneg_nn, hmul],
    by linarith [mul_le_mul_of_nonneg_left hf_bnd.2 hneg_nn, hmul]⟩

/-- One-step product recurrence `β_k = β_{k - 1} * (1 - τ / (k + 1))` for `k ≥ N₁ ≥ 1`. -/
theorem stepContractionProd_pred_mul {N₁ k : ℕ} (hk : N₁ ≤ k) (hN₁ : 1 ≤ N₁) (τ : ℝ) :
    stepContractionProd N₁ τ k =
      stepContractionProd N₁ τ (k - 1) * (1 - τ / ((k : ℝ) + 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [stepContractionProd_def, Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ N₁ - 1)]
  · have hsucc : k - 1 + 1 = k := by omega
    have h := stepContractionProd_succ (N₁ := N₁) (by omega : N₁ ≤ k - 1) τ
    rw [hsucc] at h; convert h using 3

end PowerAndProductHelpers

/-! ### Step Noise Martingale Difference and Iterated SA Decomposition -/

section SADecomposition

/-- Centered martingale-difference noise increment `X_{i+1} - E[X_{i+1} | ℱ_i]`. -/
def stepNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  X (i + 1) ω - P[X (i + 1) | ℱ i] ω

theorem stepNoise_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (i : ℕ) :
    stepNoise P ℱ X i = fun ω ↦ X (i + 1) ω - P[X (i + 1) | ℱ i] ω := by
  unfold stepNoise; rfl

theorem stepNoise_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    stepNoise P ℱ X i ω = X (i + 1) ω - P[X (i + 1) | ℱ i] ω := by
  rw [stepNoise_def]

/-- Total drift-approximation and linearization remainder at step `i`. -/
def driftRem {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (G : ℕ → ℝ → ℝ) (G_inf : ℝ → ℝ)
    (yStar τ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (P[X (i + 1) | ℱ i] ω - G i (walkPosition X i ω / i)) +
  (G i (walkPosition X i ω / i) - G_inf (walkPosition X i ω / i)) +
  (G_inf (walkPosition X i ω / i) - walkPosition X i ω / i +
    τ * (walkPosition X i ω / i - yStar))

theorem driftRem_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (G : ℕ → ℝ → ℝ) (G_inf : ℝ → ℝ)
    (yStar τ : ℝ) (i : ℕ) :
    driftRem P ℱ X G G_inf yStar τ i = fun ω ↦
      (P[X (i + 1) | ℱ i] ω - G i (walkPosition X i ω / i)) +
      (G i (walkPosition X i ω / i) - G_inf (walkPosition X i ω / i)) +
      (G_inf (walkPosition X i ω / i) - walkPosition X i ω / i +
        τ * (walkPosition X i ω / i - yStar)) := by
  unfold driftRem; rfl

theorem driftRem_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (G : ℕ → ℝ → ℝ) (G_inf : ℝ → ℝ)
    (yStar τ : ℝ) (i : ℕ) (ω : Ω) :
    driftRem P ℱ X G G_inf yStar τ i ω =
      (P[X (i + 1) | ℱ i] ω - G i (walkPosition X i ω / i)) +
      (G i (walkPosition X i ω / i) - G_inf (walkPosition X i ω / i)) +
      (G_inf (walkPosition X i ω / i) - walkPosition X i ω / i +
        τ * (walkPosition X i ω / i - yStar)) := by
  rw [driftRem_def]

/-- Empirical mean `S_n / n` is strongly adapted to `ℱ`. -/
theorem walkPosition_div_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X) :
    StronglyAdapted ℱ (fun n ω ↦ walkPosition X n ω / n) := fun n ↦ by
  have hsum : StronglyMeasurable[ℱ n] (walkPosition X n) := by
    rw [show walkPosition X n = fun ω ↦ ∑ i ∈ Finset.Icc 1 n, X i ω from
      funext (walkPosition_def X n)]
    exact Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      StronglyMeasurable.mono (hX_adapt i) (ℱ.mono (Finset.mem_Icc.mp hi).2)
  exact (continuous_id.div_const (n : ℝ)).comp_stronglyMeasurable hsum

private lemma sm_sub_const {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (c : ℝ) : StronglyMeasurable[m] (fun ω ↦ f ω - c) :=
  StronglyMeasurable.sub hf stronglyMeasurable_const

/-- Uniform bound `|S_m / m - y*| ≤ 2` for `y* ∈ (-1, 1)` and `±1`-steps. -/
theorem walkPosition_div_sub_abs_le_two {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) {yStar : ℝ}
    (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (m : ℕ) (ω : Ω) :
    |walkPosition X m ω / (m : ℝ) - yStar| ≤ 2 := by
  by_cases hm : m = 0
  · subst hm; simp only [walkPosition_zero, CharP.cast_eq_zero, zero_div, zero_sub, abs_neg]
    exact (abs_lt.mpr hyStar).le.trans (by norm_num)
  · have hmem := walkPosition_div_mem_Icc hX_pm1 (Nat.pos_of_ne_zero hm) ω
    exact abs_le.mpr ⟨by linarith [hmem.1, hyStar.2], by linarith [hmem.2, hyStar.1]⟩

/-- Integrability of `E.indicator (fun ω ↦ (S_m / m - y*)^2)` on measurable events `E`. -/
theorem indicator_sub_yStar_sq_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1)
    (hX_adapt : StronglyAdapted ℱ X) {yStar : ℝ} (hyStar : yStar ∈ Ioo (-1 : ℝ) 1)
    {E : Set Ω} (hE : MeasurableSet E) (m : ℕ) :
    Integrable (fun ω ↦ E.indicator (fun ω' ↦ (walkPosition X m ω' / (m : ℝ) - yStar) ^ 2) ω)
      P := by
  classical
  have hsm := StronglyMeasurable.indicator (StronglyMeasurable.pow
    (sm_sub_const (StronglyMeasurable.mono (walkPosition_div_stronglyAdapted hX_adapt m) (ℱ.le m))
      yStar) 2) hE
  refine Integrable.of_bound hsm.aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _),
    Set.indicator_apply]
  split_ifs
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (walkPosition_div_sub_abs_le_two hX_pm1 hyStar m ω) 2)
      |>.trans_eq (by norm_num)
  · norm_num

/-- Countable a.s. intersection collapsing conditional expectation identities for all `i ≥ n₀`. -/
theorem ae_condExp_eq_G {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ} {n₀ : ℕ}
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n)) :
    ∀ᵐ ω ∂P, ∀ i, n₀ ≤ i → P[X (i + 1) | ℱ i] ω = G i (walkPosition X i ω / i) :=
  ae_all_iff.mpr fun i ↦ by
    by_cases hi : n₀ ≤ i
    · exact (hcond i hi).mono fun ω h _ ↦ h
    · exact ae_of_all _ fun _ h ↦ absurd h hi

/-- Martingale difference, `L²`, boundedness, and conditional second-moment identity for
`stepNoise`. -/
theorem stepNoise_isMartingaleDifference {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1)
    (hX_adapt : StronglyAdapted ℱ X) :
    IsMartingaleDifference (stepNoise P ℱ X) ℱ P ∧
    (∀ i, MemLp (stepNoise P ℱ X i) 2 P) ∧
    (∀ i, ∀ᵐ ω ∂P, |stepNoise P ℱ X i ω| ≤ 2) ∧
    (∀ i, P[fun ω' ↦ stepNoise P ℱ X i ω' ^ 2 | ℱ i] =ᵐ[P]
      fun ω ↦ 1 - P[X (i + 1) | ℱ i] ω ^ 2) := by
  have hX_abs : ∀ i ω, |X (i + 1) ω| ≤ 1 := fun i ω ↦ by rcases hX_pm1 i ω with h | h <;> simp [h]
  have hX_sq : ∀ i ω, X (i + 1) ω ^ 2 = 1 := fun i ω ↦ by rcases hX_pm1 i ω with h | h <;> simp [h]
  have hX_mem : ∀ i, MemLp (X (i + 1)) 2 P := fun i ↦
    MemLp.of_bound (StronglyMeasurable.mono (hX_adapt (i + 1)) (ℱ.le (i + 1))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hX_abs i ω)
  have hm_bdd : ∀ i, ∀ᵐ ω ∂P, |P[X (i + 1) | ℱ i] ω| ≤ 1 := fun i ↦
    ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ (hX_abs i))
  have hd_sm : ∀ i, StronglyMeasurable[ℱ (i + 1)] (stepNoise P ℱ X i) := fun i ↦
    StronglyMeasurable.sub (hX_adapt (i + 1))
      (StronglyMeasurable.mono stronglyMeasurable_condExp (ℱ.mono (Nat.le_succ i)))
  have hd_bdd : ∀ i, ∀ᵐ ω ∂P, |stepNoise P ℱ X i ω| ≤ 2 := fun i ↦
    (hm_bdd i).mono fun ω hω ↦ (abs_sub _ _).trans
      ((add_le_add (hX_abs i ω) hω).trans_eq (by norm_num))
  have hd_mem : ∀ i, MemLp (stepNoise P ℱ X i) 2 P := fun i ↦
    MemLp.of_bound (StronglyMeasurable.mono (hd_sm i) (ℱ.le (i + 1))).aestronglyMeasurable 2
      ((hd_bdd i).mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hd_mda : IsMartingaleDifference (stepNoise P ℱ X) ℱ P :=
    isMartingaleDifference_iff.mpr ⟨hd_sm, fun i ↦ (hd_mem i).integrable one_le_two, fun i ↦ by
      rw [stepNoise_def]
      refine (condExp_sub ((hX_mem i).integrable one_le_two) integrable_condExp (ℱ i)).trans ?_
      filter_upwards [condExp_condExp_of_le (μ := P) (f := X (i + 1)) le_rfl (ℱ.le i)] with ω hω
      simp [Pi.sub_apply, hω]⟩
  refine ⟨hd_mda, hd_mem, hd_bdd, fun i ↦ ?_⟩
  let m := P[X (i + 1) | ℱ i]
  have hm_mem : MemLp m 2 P := (hX_mem i).condExp one_le_two
  have hprod : Integrable (fun ω ↦ m ω * X (i + 1) ω) P := hm_mem.integrable_mul (hX_mem i)
  have hmsq : Integrable (fun ω ↦ m ω ^ 2) P := hm_mem.integrable_sq
  have hpull : P[fun ω ↦ m ω * X (i + 1) ω | ℱ i] =ᵐ[P] fun ω ↦ m ω ^ 2 :=
    (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
      ((hX_mem i).integrable one_le_two)).trans (.of_forall fun ω ↦ by simp [m, sq])
  have hself : P[fun ω ↦ m ω ^ 2 | ℱ i] = fun ω ↦ m ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le i) (StronglyMeasurable.pow stronglyMeasurable_condExp 2)
      hmsq
  have hdeq : (fun ω ↦ stepNoise P ℱ X i ω ^ 2) =
      ((fun _ ↦ (1 : ℝ)) - (2 : ℝ) • fun ω ↦ m ω * X (i + 1) ω) + fun ω ↦ m ω ^ 2 := by
    ext ω; simp only [stepNoise_apply, m, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_sq, hX_sq i ω]; ring
  rw [hdeq]
  filter_upwards [condExp_add ((integrable_const (1 : ℝ)).sub (hprod.smul (2 : ℝ))) hmsq (ℱ i),
    condExp_sub (integrable_const (1 : ℝ)) (hprod.smul (2 : ℝ)) (ℱ i),
    condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ m ω * X (i + 1) ω) (ℱ i), hpull]
    with ω ha hs hsm hp
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs hsm hp
  rw [ha, hs, hsm, hp, hself, condExp_const (ℱ.le i) (1 : ℝ)]; ring

/-- Exact iterated stochastic-approximation expansion `\eqref{iterated_recurrence}` for
`S_n / n - y*` in terms of `stepContractionProd`, `stepNoise`, and `driftRem`. -/
theorem walkPosition_div_sub_iterated_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (G : ℕ → ℝ → ℝ) (G_inf : ℝ → ℝ)
    (yStar τ : ℝ) {N₁ n : ℕ} (hN₁ : 1 ≤ N₁) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (hN₁n : N₁ ≤ n)
    (ω : Ω) :
    walkPosition X n ω / (n : ℝ) - yStar =
      stepContractionProd N₁ τ (n - 1) * (walkPosition X N₁ ω / (N₁ : ℝ) - yStar) +
      stepContractionProd N₁ τ (n - 1) * ∑ i ∈ Finset.Ico N₁ n,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) * stepNoise P ℱ X i ω +
      stepContractionProd N₁ τ (n - 1) * ∑ i ∈ Finset.Ico N₁ n,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          driftRem P ℱ X G G_inf yStar τ i ω := by
  induction n, hN₁n using Nat.le_induction with
  | base => simp [stepContractionProd_def, Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ N₁ - 1)]
  | succ k hk ih =>
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hstep : walkPosition X (k + 1) ω / ((k + 1 : ℕ) : ℝ) - yStar =
        (1 - τ / ((k : ℝ) + 1)) * (walkPosition X k ω / (k : ℝ) - yStar) +
          ((k : ℝ) + 1)⁻¹ * stepNoise P ℱ X k ω +
          ((k : ℝ) + 1)⁻¹ * driftRem P ℱ X G G_inf yStar τ k ω := by
      rw [walkPosition_succ, Nat.cast_succ, stepNoise_apply, driftRem_apply]
      field_simp [hk0, hk1]; ring
    have hprod := stepContractionProd_pred_mul hk hN₁ τ
    have hβpos : stepContractionProd N₁ τ k ≠ 0 := (stepContractionProd_pos hN₁τ k).ne'
    rw [hstep, ih, show k + 1 - 1 = k by omega, Finset.sum_Ico_succ_top hk,
      Finset.sum_Ico_succ_top hk]
    simp only [mul_add]
    rw [← mul_assoc (stepContractionProd N₁ τ k) _ (stepNoise P ℱ X k ω), mul_div_cancel₀ _ hβpos,
      ← mul_assoc (stepContractionProd N₁ τ k) _ (driftRem P ℱ X G G_inf yStar τ k ω),
      mul_div_cancel₀ _ hβpos, hprod]
    ring

end SADecomposition

/-! ### Stopped Quadratic Recurrence and Closed Second-Moment Bound -/

section StoppedRecurrence

/-- Event that the empirical mean remains within `ε` of `y*` on `[j, m]`. -/
def goodPrefixEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (yStar ε : ℝ) (j m : ℕ) : Set Ω :=
  {ω | ∀ t, j ≤ t → t ≤ m → |walkPosition X t ω / (t : ℝ) - yStar| ≤ ε}

theorem goodPrefixEvent_def {Ω : Type*} (X : ℕ → Ω → ℝ) (yStar ε : ℝ) (j m : ℕ) :
    goodPrefixEvent X yStar ε j m =
      {ω | ∀ t, j ≤ t → t ≤ m → |walkPosition X t ω / (t : ℝ) - yStar| ≤ ε} := by
  unfold goodPrefixEvent; rfl

/-- Stopped second-moment integral `E[(S_m / m - y*)^2 1_{goodPrefixEvent j m}]`. -/
def stoppedSqIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (yStar ε : ℝ) (j m : ℕ) : ℝ :=
  ∫ ω, (goodPrefixEvent X yStar ε j m).indicator
    (fun ω' ↦ (walkPosition X m ω' / (m : ℝ) - yStar) ^ 2) ω ∂P

theorem stoppedSqIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (yStar ε : ℝ) (j m : ℕ) :
    stoppedSqIntegral P X yStar ε j m =
      ∫ ω, (goodPrefixEvent X yStar ε j m).indicator
        (fun ω' ↦ (walkPosition X m ω' / (m : ℝ) - yStar) ^ 2) ω ∂P := by
  unfold stoppedSqIntegral; rfl

/-- Measurability of `goodPrefixEvent X yStar ε j m` with respect to `ℱ m`. -/
theorem goodPrefixEvent_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X)
    (yStar ε : ℝ) (j m : ℕ) :
    MeasurableSet[ℱ m] (goodPrefixEvent X yStar ε j m) := by
  have heq : goodPrefixEvent X yStar ε j m =
      ⋂ t ∈ Finset.Icc j m, {ω | |walkPosition X t ω / (t : ℝ) - yStar| ≤ ε} := by
    ext ω; simp [goodPrefixEvent_def, Finset.mem_Icc]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun t ht ↦ ?_
  exact (continuous_abs.comp_stronglyMeasurable (StronglyMeasurable.mono
    (sm_sub_const (walkPosition_div_stronglyAdapted hX_adapt t) yStar)
    (ℱ.mono (Finset.mem_Icc.mp ht).2))).measurable measurableSet_Iic

private lemma stoppedSqIntegral_succ_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ}
    {G_inf : ℝ → ℝ} {b : ℕ → ℝ} {n₀ j m : ℕ} (hn₀ : 1 ≤ n₀) (hn₀j : n₀ ≤ j) (hjm : j ≤ m)
    {yStar τ M κ : ℝ} (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (hM : 0 ≤ M) (_hκ : 0 < κ) (hκτ : κ < τ)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_nn : ∀ n ≥ n₀, 0 ≤ b n)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2) :
    stoppedSqIntegral P X yStar ((τ - κ) / (M + 1)) j (m + 1) ≤
      (1 - 2 * κ / ((m : ℝ) + 1)) * stoppedSqIntegral P X yStar ((τ - κ) / (M + 1)) j m +
        4 / ((m : ℝ) + 1) ^ 2 + 4 * b m / ((m : ℝ) + 1) := by
  classical
  let ε := (τ - κ) / (M + 1)
  have hm1 : 1 ≤ m := hn₀.trans (hn₀j.trans hjm)
  have hm_n0 : n₀ ≤ m := hn₀j.trans hjm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_succ : (m : ℝ) + 1 ≠ 0 := by positivity
  let γ : ℝ := ((m : ℝ) + 1)⁻¹
  obtain ⟨hd_mda, hd_mem, _, _⟩ := stepNoise_isMartingaleDifference (P := P) hX_pm1 hX_adapt
  let E := goodPrefixEvent X yStar ε j m
  have hE_sm : MeasurableSet[ℱ m] E := goodPrefixEvent_measurable hX_adapt yStar ε j m
  let W : Ω → ℝ := E.indicator (fun ω ↦ walkPosition X m ω / (m : ℝ) - yStar)
  have hW_sm : StronglyMeasurable[ℱ m] W :=
    StronglyMeasurable.indicator (sm_sub_const (walkPosition_div_stronglyAdapted hX_adapt m) yStar)
      hE_sm
  have hW_L2 : MemLp W 2 P :=
    MemLp.of_bound (StronglyMeasurable.mono hW_sm (ℱ.le m)).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs, W, Set.indicator_apply]; split_ifs
        · exact walkPosition_div_sub_abs_le_two hX_pm1 hyStar m ω
        · norm_num)
  have hmart_zero : ∫ ω, (2 * γ) * (W ω * stepNoise P ℱ X m ω) ∂P = 0 := by
    have hinner := hd_mda.integral_inner_left_eq_zero hW_sm hW_L2 (hd_mem m)
    simp only [Real.inner_apply] at hinner
    rw [integral_const_mul, hinner, mul_zero]
  have hint_m := indicator_sub_yStar_sq_integrable (P := P) hX_pm1 hX_adapt hyStar
    (ℱ.le m _ hE_sm) m
  have hint_m1 := indicator_sub_yStar_sq_integrable (P := P) hX_pm1 hX_adapt hyStar
    (ℱ.le m _ hE_sm) (m + 1)
  have hint_mart : Integrable (fun ω ↦ (2 * γ) * (W ω * stepNoise P ℱ X m ω)) P :=
    ((hd_mda.integrable_inner_left hW_L2 (hd_mem m)).const_mul (2 * γ)).congr
      (ae_of_all _ fun ω ↦ by simp only [Real.inner_apply])
  have hle_ind : stoppedSqIntegral P X yStar ε j (m + 1) ≤
      ∫ ω, E.indicator
        (fun ω' ↦ (walkPosition X (m + 1) ω' / ((m + 1 : ℕ) : ℝ) - yStar) ^ 2) ω ∂P := by
    rw [stoppedSqIntegral_def]
    exact integral_mono (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar
      (ℱ.le (m + 1) _ (goodPrefixEvent_measurable hX_adapt yStar ε j (m + 1))) (m + 1)) hint_m1
      (Set.indicator_le_indicator_of_subset
        (fun _ hω t hjt htm ↦ hω t hjt (Nat.le_succ_of_le htm))
        fun _ ↦ sq_nonneg _)
  have hpt_ae : ∀ᵐ ω ∂P, E.indicator
      (fun ω' ↦ (walkPosition X (m + 1) ω' / ((m + 1 : ℕ) : ℝ) - yStar) ^ 2) ω ≤
      (1 - 2 * κ * γ) * E.indicator
        (fun ω' ↦ (walkPosition X m ω' / (m : ℝ) - yStar) ^ 2) ω +
      (2 * γ) * (W ω * stepNoise P ℱ X m ω) + (4 * γ ^ 2 + 4 * γ * b m) := by
    filter_upwards [hcond m hm_n0] with ω hcondω
    have hb_m : 0 ≤ b m := hb_nn m hm_n0
    by_cases hωE : ω ∈ E
    · have hstep_eq : walkPosition X (m + 1) ω / ((m + 1 : ℕ) : ℝ) - yStar =
          (walkPosition X m ω / (m : ℝ) - yStar) + γ * (X (m + 1) ω - walkPosition X m ω / m) := by
        rw [walkPosition_succ, Nat.cast_succ]; dsimp [γ]; field_simp [hm0, hm_succ]; ring
      have hsq_eq : (walkPosition X (m + 1) ω / ((m + 1 : ℕ) : ℝ) - yStar) ^ 2 =
          (walkPosition X m ω / (m : ℝ) - yStar) ^ 2 + 2 * γ * (walkPosition X m ω / (m : ℝ) -
            yStar) * (X (m + 1) ω - walkPosition X m ω / m) +
          γ ^ 2 * (X (m + 1) ω - walkPosition X m ω / m) ^ 2 := by rw [hstep_eq]; ring
      have hdiff_split : X (m + 1) ω - walkPosition X m ω / m =
          stepNoise P ℱ X m ω + (G m (walkPosition X m ω / m) - G_inf (walkPosition X m ω / m)) +
          (G_inf (walkPosition X m ω / m) - walkPosition X m ω / m +
            τ * (walkPosition X m ω / m - yStar)) - τ * (walkPosition X m ω / m - yStar) := by
        rw [stepNoise_apply, hcondω]; ring
      have hX_abs : |X (m + 1) ω| ≤ 1 := by rcases hX_pm1 m ω with h | h <;> simp [h]
      have hY_mem := walkPosition_div_mem_Icc hX_pm1 hm1 ω
      have hXY_abs : |X (m + 1) ω - walkPosition X m ω / m| ≤ 2 :=
        (abs_sub _ _).trans ((add_le_add hX_abs (abs_le.mpr ⟨hY_mem.1, hY_mem.2⟩)).trans_eq
          (by norm_num : (1 : ℝ) + 1 = 2))
      have hXY_sq : (X (m + 1) ω - walkPosition X m ω / m) ^ 2 ≤ 4 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hXY_abs 2).trans_eq (by norm_num : (2 : ℝ) ^ 2 = 4)
      have h1_bnd : (walkPosition X m ω / (m : ℝ) - yStar) *
          (G m (walkPosition X m ω / m) - G_inf (walkPosition X m ω / m)) ≤ 2 * b m :=
        calc (walkPosition X m ω / (m : ℝ) - yStar) *
              (G m (walkPosition X m ω / m) - G_inf (walkPosition X m ω / m))
            ≤ |(walkPosition X m ω / (m : ℝ) - yStar) *
                (G m (walkPosition X m ω / m) - G_inf (walkPosition X m ω / m))| :=
              le_abs_self _
          _ = |walkPosition X m ω / (m : ℝ) - yStar| *
                |G m (walkPosition X m ω / m) - G_inf (walkPosition X m ω / m)| := abs_mul _ _
          _ ≤ 2 * b m :=
              mul_le_mul (walkPosition_div_sub_abs_le_two hX_pm1 hyStar m ω)
                (hG_diff m hm_n0 ω) (abs_nonneg _) (by norm_num)
      have hMeps : M * |walkPosition X m ω / (m : ℝ) - yStar| ≤ τ - κ := by
        have hM1 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc M * |walkPosition X m ω / (m : ℝ) - yStar|
            ≤ M * ε := mul_le_mul_of_nonneg_left (hωE m hjm le_rfl) hM
          _ = (M / (M + 1)) * (τ - κ) := by dsimp [ε]; ring
          _ ≤ 1 * (τ - κ) := mul_le_mul_of_nonneg_right hM1 (by linarith)
          _ = τ - κ := one_mul _
      have h2_bnd : (walkPosition X m ω / (m : ℝ) - yStar) *
          (G_inf (walkPosition X m ω / m) - walkPosition X m ω / m +
            τ * (walkPosition X m ω / m - yStar)) ≤
          (τ - κ) * (walkPosition X m ω / (m : ℝ) - yStar) ^ 2 := by
        have h3 : (walkPosition X m ω / (m : ℝ) - yStar) *
            (G_inf (walkPosition X m ω / m) - walkPosition X m ω / m +
              τ * (walkPosition X m ω / m - yStar)) ≤
            (M * |walkPosition X m ω / (m : ℝ) - yStar|) *
              (walkPosition X m ω / (m : ℝ) - yStar) ^ 2 := by
          have hq := mul_le_mul_of_nonneg_left (hGinf_quad _ hY_mem)
            (abs_nonneg (walkPosition X m ω / (m : ℝ) - yStar))
          calc _ ≤ |walkPosition X m ω / (m : ℝ) - yStar| *
                |G_inf (walkPosition X m ω / m) - walkPosition X m ω / m +
                  τ * (walkPosition X m ω / m - yStar)| := by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ |walkPosition X m ω / (m : ℝ) - yStar| *
                (M * (walkPosition X m ω / (m : ℝ) - yStar) ^ 2) := hq
            _ = _ := by ring
        exact h3.trans (mul_le_mul_of_nonneg_right hMeps (sq_nonneg _))
      have hmid_eq : (walkPosition X m ω / (m : ℝ) - yStar) *
          (X (m + 1) ω - walkPosition X m ω / m) =
          (walkPosition X m ω / (m : ℝ) - yStar) * stepNoise P ℱ X m ω +
          (walkPosition X m ω / (m : ℝ) - yStar) *
            (G m (walkPosition X m ω / m) - G_inf (walkPosition X m ω / m)) +
          (walkPosition X m ω / (m : ℝ) - yStar) *
            (G_inf (walkPosition X m ω / m) - walkPosition X m ω / m +
              τ * (walkPosition X m ω / m - yStar)) -
          τ * (walkPosition X m ω / (m : ℝ) - yStar) ^ 2 := by
        rw [hdiff_split]; ring
      have hγ_nn : 0 ≤ γ := by positivity
      dsimp only [W]
      rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωE, Set.indicator_of_mem hωE, hsq_eq,
        mul_assoc (2 * γ), hmid_eq]
      nlinarith [mul_le_mul_of_nonneg_left h1_bnd (by positivity : 0 ≤ 2 * γ),
        mul_le_mul_of_nonneg_left h2_bnd (by positivity : 0 ≤ 2 * γ),
        mul_le_mul_of_nonneg_left hXY_sq (sq_nonneg γ)]
    · simp only [Set.indicator_of_notMem hωE, W, mul_zero, zero_mul, add_zero, zero_add]
      positivity
  have hint_rhs1 : Integrable (fun ω ↦ (1 - 2 * κ * γ) *
      E.indicator (fun ω' ↦ (walkPosition X m ω' / (m : ℝ) - yStar) ^ 2) ω +
      (2 * γ) * (W ω * stepNoise P ℱ X m ω)) P := (hint_m.const_mul _).add hint_mart
  have hint_rhs : Integrable (fun ω ↦ ((1 - 2 * κ * γ) *
      E.indicator (fun ω' ↦ (walkPosition X m ω' / (m : ℝ) - yStar) ^ 2) ω +
      (2 * γ) * (W ω * stepNoise P ℱ X m ω)) + (4 * γ ^ 2 + 4 * γ * b m)) P :=
    hint_rhs1.add (integrable_const _)
  have hint_le := integral_mono_ae hint_m1 hint_rhs hpt_ae
  rw [integral_add hint_rhs1 (integrable_const _),
    integral_add (hint_m.const_mul _) hint_mart, integral_const_mul, hmart_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← stoppedSqIntegral_def] at hint_le
  have h1' := hle_ind.trans hint_le
  have hγ1 : 2 * κ * γ = 2 * κ / ((m : ℝ) + 1) := by dsimp [γ]; ring
  have hγ2 : 4 * γ ^ 2 + 4 * γ * b m =
      4 / ((m : ℝ) + 1) ^ 2 + 4 * b m / ((m : ℝ) + 1) := by
    dsimp [γ]; rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hγ1, hγ2] at h1'; dsimp only [ε] at h1'; linarith

/-- Closed upper bound `\eqref{u_{n}_final_recurrence}` on `stoppedSqIntegral` along
good prefixes. -/
theorem stoppedSqIntegral_closed_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ}
    {G_inf : ℝ → ℝ} {b : ℕ → ℝ} {n₀ j : ℕ} (hn₀ : 1 ≤ n₀) (hn₀j : n₀ ≤ j)
    {yStar τ M κ : ℝ} (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (hM : 0 ≤ M) (hκ : 0 < κ) (hκτ : κ < τ)
    (h4κ : 4 * κ < (j : ℝ) + 1)
    (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1) (hX_adapt : StronglyAdapted ℱ X)
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (hb_nn : ∀ n ≥ n₀, 0 ≤ b n)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ i ≥ j,
      stoppedSqIntegral P X yStar ((τ - κ) / (M + 1)) j i ≤
        C_u * ((i : ℝ) + 1) ^ (-2 * κ) +
        C_u * ((i : ℝ) + 1) ^ (-2 * κ) *
          ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
        C_u * ((i : ℝ) + 1) ^ (-2 * κ) *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t := by
  let ε := (τ - κ) / (M + 1)
  let u := fun i ↦ stoppedSqIntegral P X yStar ε j i
  let w := stepContractionProd j (2 * κ)
  have hw_pos : ∀ m, 0 < w m := stepContractionProd_pos (by linarith : 2 * (2 * κ) < (j : ℝ) + 1)
  obtain ⟨c_lo, c_hi, hlo_pos, hlo_le_hi, hw_bnd⟩ :=
    stepContractionProd_two_sided_bound (by linarith : 0 < 2 * κ)
      (by linarith : 2 * (2 * κ) < (j : ℝ) + 1)
  have hhi_pos : 0 < c_hi := hlo_pos.trans_le hlo_le_hi
  have hiter : ∀ i ≥ j, u i / w (i - 1) ≤ u j + ∑ t ∈ Finset.Ico j i,
      (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t := fun i hi ↦ by
    induction i, hi using Nat.le_induction with
    | base => simp [w, stepContractionProd_def, Finset.Icc_eq_empty (by omega : ¬ j ≤ j - 1)]
    | succ m hm ih =>
      have hrec := stoppedSqIntegral_succ_le hn₀ hn₀j hm hyStar hM hκ hκτ hX_pm1 hX_adapt hcond
        hG_diff hb_nn hGinf_quad
      have hprod : w m = w (m - 1) * (1 - 2 * κ / ((m : ℝ) + 1)) :=
        stepContractionProd_pred_mul hm (hn₀.trans hn₀j) (2 * κ)
      have hwm1_ne : w (m - 1) ≠ 0 := (hw_pos (m - 1)).ne'
      have hdiv : u (m + 1) / w m ≤ u m / w (m - 1) +
          (4 / ((m : ℝ) + 1) ^ 2 + 4 * b m / ((m : ℝ) + 1)) / w m := by
        rw [div_le_iff₀ (hw_pos m)]
        change u (m + 1) ≤ (1 - 2 * κ / ((m : ℝ) + 1)) * u m + 4 / ((m : ℝ) + 1) ^ 2 +
          4 * b m / ((m : ℝ) + 1) at hrec
        have hw_mul : (u m / w (m - 1)) * w m = (1 - 2 * κ / ((m : ℝ) + 1)) * u m := by
          rw [hprod, ← mul_assoc, div_mul_cancel₀ _ hwm1_ne]; ring
        have hstep_eq : (1 - 2 * κ / ((m : ℝ) + 1)) * u m + 4 / ((m : ℝ) + 1) ^ 2 +
              4 * b m / ((m : ℝ) + 1) =
            (u m / w (m - 1) + (4 / ((m : ℝ) + 1) ^ 2 + 4 * b m / ((m : ℝ) + 1)) / w m) *
              w m := by
          rw [add_mul, hw_mul, div_mul_cancel₀ _ (hw_pos m).ne']; ring
        exact hrec.trans_eq hstep_eq
      rw [Nat.add_sub_cancel, Finset.sum_Ico_succ_top hm]; linarith
  let C_u := 4 * c_hi * (2 : ℝ) ^ (2 * κ) * (1 + c_lo⁻¹)
  refine ⟨C_u, by positivity, fun i hi ↦ ?_⟩
  have hi1 : 1 ≤ i := (hn₀.trans hn₀j).trans hi
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hu_le : u i ≤ w (i - 1) * (u j + ∑ t ∈ Finset.Ico j i,
      (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t) :=
    (div_le_iff₀ (hw_pos (i - 1))).mp (hiter i hi) |>.trans_eq (mul_comm _ _)
  have hwi_bnd : w (i - 1) ≤ c_hi * (2 : ℝ) ^ (2 * κ) * ((i : ℝ) + 1) ^ (-2 * κ) := by
    have h1 := (hw_bnd (i - 1)).2
    have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
    rw [hcast, show -(2 * κ) = -2 * κ by ring] at h1
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith : ((i : ℝ) + 1) / 2 ≤ (i : ℝ)) (by linarith : -2 * κ ≤ 0)
    have hdiv2 : (((i : ℝ) + 1) / 2) ^ (-2 * κ) =
        (2 : ℝ) ^ (2 * κ) * ((i : ℝ) + 1) ^ (-2 * κ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    exact h1.trans ((mul_le_mul_of_nonneg_left (hpow.trans_eq hdiv2) hhi_pos.le).trans_eq (by ring))
  have hsum_bnd : ∑ t ∈ Finset.Ico j i,
      (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t ≤
      4 * c_lo⁻¹ * ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
      4 * c_lo⁻¹ * ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t := by
    rw [show Finset.Ico j i = Finset.Icc j (i - 1) from by
      ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
    have hterm : ∀ t ∈ Finset.Icc j (i - 1),
        (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t ≤
        4 * c_lo⁻¹ * ((t : ℝ) + 1) ^ (2 * κ - 2) +
        4 * c_lo⁻¹ * (((t : ℝ) + 1) ^ (2 * κ - 1) * b t) := fun t ht ↦ by
      have hbt := hb_nn t (hn₀j.trans (Finset.mem_Icc.mp ht).1)
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hwt_inv : (w t)⁻¹ ≤ c_lo⁻¹ * ((t : ℝ) + 1) ^ (2 * κ) :=
        ((inv_le_inv₀ (hw_pos t) (mul_pos hlo_pos (Real.rpow_pos_of_pos ht1 _))).mpr
          (hw_bnd t).1).trans_eq (by rw [mul_inv, ← Real.rpow_neg ht1.le, neg_neg])
      calc (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t
          ≤ (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) *
              (c_lo⁻¹ * ((t : ℝ) + 1) ^ (2 * κ)) :=
            (div_eq_mul_inv _ _).le.trans (mul_le_mul_of_nonneg_left hwt_inv (by positivity))
        _ = 4 * c_lo⁻¹ * (((t : ℝ) + 1) ^ (2 * κ) * ((t : ℝ) + 1) ^ (-2 : ℝ)) +
            4 * c_lo⁻¹ * (((t : ℝ) + 1) ^ (2 * κ) * ((t : ℝ) + 1) ^ (-1 : ℝ) * b t) := by
            rw [Real.rpow_neg_one, show ((t : ℝ) + 1) ^ (-2 : ℝ) = (((t : ℝ) + 1) ^ 2)⁻¹ by
              rw [← Real.rpow_natCast, ← Real.rpow_neg ht1.le]; norm_num]; ring
        _ = _ := by
            rw [← Real.rpow_add ht1, ← Real.rpow_add ht1, show 2 * κ + -2 = 2 * κ - 2 by ring,
              show 2 * κ + -1 = 2 * κ - 1 by ring]
    have hsub_sum : ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t ≤
        ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hn₀j) fun t ht _ ↦
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn t (Finset.mem_Icc.mp ht).1)
    have hsum1 := (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    nlinarith [inv_pos.mpr hlo_pos]
  have huj_le : u j ≤ 4 := by
    classical
    dsimp [u]; rw [stoppedSqIntegral_def]
    refine (integral_mono (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar
      (ℱ.le j _ (goodPrefixEvent_measurable hX_adapt yStar ε j j)) j)
      (integrable_const (4 : ℝ)) fun ω ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
    rw [Set.indicator_apply]; split_ifs
    · rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _)
        (walkPosition_div_sub_abs_le_two hX_pm1 hyStar j ω) 2).trans_eq (by norm_num)
    · norm_num
  have hsum_nn : 0 ≤ u j + ∑ t ∈ Finset.Ico j i,
      (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t :=
    add_nonneg (by
      dsimp [u]; rw [stoppedSqIntegral_def]
      exact integral_nonneg fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun t ht ↦ div_nonneg
        (by have := hb_nn t (hn₀j.trans (Finset.mem_Ico.mp ht).1); positivity) (hw_pos t).le)
  have hpow_nn : 0 ≤ ((i : ℝ) + 1) ^ (-2 * κ) := Real.rpow_nonneg (by positivity) _
  have h2 : 4 * c_hi * (2 : ℝ) ^ (2 * κ) ≤ C_u := by
    dsimp [C_u]; nlinarith [inv_pos.mpr hlo_pos,
      mul_pos hhi_pos (Real.rpow_pos_of_pos zero_lt_two (2 * κ))]
  have h3 : 4 * c_hi * (2 : ℝ) ^ (2 * κ) * c_lo⁻¹ ≤ C_u := by
    dsimp [C_u]; nlinarith [mul_pos hhi_pos (Real.rpow_pos_of_pos zero_lt_two (2 * κ))]
  calc u i ≤ w (i - 1) * (u j + ∑ t ∈ Finset.Ico j i,
        (4 / ((t : ℝ) + 1) ^ 2 + 4 * b t / ((t : ℝ) + 1)) / w t) := hu_le
    _ ≤ (c_hi * (2 : ℝ) ^ (2 * κ) * ((i : ℝ) + 1) ^ (-2 * κ)) *
          (4 + 4 * c_lo⁻¹ * ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
            4 * c_lo⁻¹ * ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) :=
        mul_le_mul hwi_bnd (by linarith) hsum_nn (by positivity)
    _ = (4 * c_hi * (2 : ℝ) ^ (2 * κ)) * ((i : ℝ) + 1) ^ (-2 * κ) +
        (4 * c_hi * (2 : ℝ) ^ (2 * κ) * c_lo⁻¹) * ((i : ℝ) + 1) ^ (-2 * κ) *
          ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) +
        (4 * c_hi * (2 : ℝ) ^ (2 * κ) * c_lo⁻¹) * ((i : ℝ) + 1) ^ (-2 * κ) *
          ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t := by ring
    _ ≤ _ := by
        have hs1 : 0 ≤ ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        have hs2 : 0 ≤ ∑ t ∈ Finset.Icc n₀ (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t :=
          Finset.sum_nonneg fun t ht ↦
            mul_nonneg (Real.rpow_nonneg (by positivity) _) (hb_nn t (Finset.mem_Icc.mp ht).1)
        gcongr

/-- Measurability, monotonicity, full measure union, and vanishing complement probability of the
tail closeness events `A j = {ω | ∀ t ≥ j, |S_t / t - y*| ≤ ε}`. -/
theorem ae_good_tail_event_and_tendsto_compl {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {yStar ε : ℝ} (hε : 0 < ε) (hX_adapt : StronglyAdapted ℱ X)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar)) :
    let A : ℕ → Set Ω := fun j ↦ {ω | ∀ t, j ≤ t → |walkPosition X t ω / (t : ℝ) - yStar| ≤ ε}
    (∀ j, MeasurableSet (A j)) ∧ (∀ j, A j ⊆ A (j + 1)) ∧
    (∀ J₀ : ℕ, ∀ᵐ ω ∂P, ∃ j ≥ J₀, ω ∈ A j) ∧
    Tendsto (fun j ↦ P.real (A j)ᶜ) atTop (𝓝 0) := by
  intro A
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ by
    have heq : A j = ⋂ t : ℕ, if j ≤ t then
        {ω | |walkPosition X t ω / (t : ℝ) - yStar| ≤ ε} else Set.univ := by
      ext ω; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h t ↦ by split_ifs with ht <;> [exact h t ht; trivial],
        fun h t ht ↦ by simpa [ht] using h t⟩
    rw [heq]; refine MeasurableSet.iInter fun t ↦ ?_; split_ifs
    · exact (continuous_abs.comp_stronglyMeasurable (StronglyMeasurable.mono
        (sm_sub_const (walkPosition_div_stronglyAdapted hX_adapt t) yStar)
        (ℱ.le t))).measurable measurableSet_Iic
    · exact MeasurableSet.univ
  have hA_mono : ∀ j, A j ⊆ A (j + 1) := fun j _ hω t ht ↦ hω t (by omega)
  have hA_ae : ∀ J₀ : ℕ, ∀ᵐ ω ∂P, ∃ j ≥ J₀, ω ∈ A j := fun J₀ ↦
    hAS.mono fun ω hω ↦ by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hω.eventually (Metric.closedBall_mem_nhds yStar hε))
      exact ⟨max J₀ K, le_max_left _ _, fun t ht ↦
        Real.dist_eq _ yStar ▸ hK t ((le_max_right J₀ K).trans ht)⟩
  have hinter : P (⋂ j, (A j)ᶜ) = 0 := by
    rw [← Set.compl_iUnion]; refine ae_iff.mp ((hA_ae 0).mono fun ω ⟨j, _, hj⟩ ↦ ?_)
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hanti : Antitone (fun j ↦ (A j)ᶜ) := fun i j hij ω hω hA ↦
    hω (Nat.le_induction (fun h ↦ h) (fun _ _ ih h ↦ hA_mono _ (ih h)) j hij hA)
  have ht_enn : Tendsto (fun j ↦ P (A j)ᶜ) atTop (𝓝 0) :=
    (tendsto_measure_iInter_atTop (s := fun j ↦ (A j)ᶜ)
      (fun j ↦ (hA_meas j).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩).trans
      (by rw [hinter])
  exact ⟨hA_meas, hA_mono, hA_ae, by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht_enn⟩

end StoppedRecurrence

/-! ### Regime 1: Subcritical Rate (`0 < τ < 1/2`) -/

/-- Almost-sure convergence rate in the subcritical regime `0 < τ < 1/2`: `n^τ (S_n / n - y*)`
converges `P`-almost surely to a finite random variable `W`. -/
theorem sa_rate_ae_of_lt_half {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {G : ℕ → ℝ → ℝ}
    {G_inf : ℝ → ℝ} {b : ℕ → ℝ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {yStar τ M : ℝ}
    (hyStar : yStar ∈ Ioo (-1 : ℝ) 1) (hτ : 0 < τ) (hM : 0 ≤ M)
    (_hX_zero : ∀ ω, X 0 ω = 0) (hX_pm1 : ∀ n ω, X (n + 1) ω = 1 ∨ X (n + 1) ω = -1)
    (hX_adapt : StronglyAdapted ℱ X) (_hG_meas : ∀ n ≥ n₀, Measurable (G n))
    (hcond : ∀ n ≥ n₀, P[X (n + 1) | ℱ n] =ᵐ[P] fun ω ↦ G n (walkPosition X n ω / n))
    (hG_diff : ∀ n ≥ n₀, ∀ ω,
      |G n (walkPosition X n ω / n) - G_inf (walkPosition X n ω / n)| ≤ b n)
    (_hb_lim : Tendsto b atTop (𝓝 0)) (hb_decay : DriftBiasDecay n₀ τ b)
    (_hGinf_cont : ContinuousAt G_inf yStar) (_hGinf_fix : G_inf yStar = yStar)
    (hGinf_quad : ∀ y ∈ Icc (-1 : ℝ) 1, |G_inf y - y + τ * (y - yStar)| ≤ M * (y - yStar) ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPosition X n ω / n) atTop (𝓝 yStar))
    (hτ_lt : τ < 1 / 2) :
    ∃ W : Ω → ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - yStar)) atTop (𝓝 (W ω)) := by
  classical
  rw [driftBiasDecay_def] at hb_decay
  obtain ⟨hb_nn, hlt_decay, _, _⟩ := hb_decay
  obtain ⟨hb_sum1, κ, hκ1, hκ2, hb_sum2⟩ := hlt_decay hτ_lt
  let N₁ := max n₀ (Nat.floor (2 * τ) + 1)
  have hN₁ : 1 ≤ N₁ := hn₀.trans (le_max_left _ _)
  have hn₀N₁ : n₀ ≤ N₁ := le_max_left _ _
  have hN₁τ : 2 * τ < (N₁ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * τ)
    have : ((Nat.floor (2 * τ) + 1 : ℕ) : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ := stepContractionProd_two_sided_bound hτ hN₁τ
  obtain ⟨c, _, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow hτ hN₁τ
  obtain ⟨hd_mda, hd_mem, hd_bdd, _⟩ := stepNoise_isMartingaleDifference (P := P) hX_pm1 hX_adapt
  let coeff : ℕ → ℝ := fun i ↦
    if i < N₁ then 0 else ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i
  let w : ℕ → Ω → ℝ := fun i _ ↦ coeff i
  have hcoeff_bnd : ∀ i, |coeff i| ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := fun i ↦ by
    dsimp [coeff]; split_ifs with hi
    · rw [abs_zero]; positivity
    · have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hβ_pos := stepContractionProd_pos hN₁τ i
      have hinv : (stepContractionProd N₁ τ i)⁻¹ ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ τ :=
        ((inv_le_inv₀ hβ_pos (mul_pos hlo_pos (Real.rpow_pos_of_pos hi1 _))).mpr
          (hβ_bnd i).1).trans_eq (by rw [mul_inv, ← Real.rpow_neg hi1.le, neg_neg])
      rw [abs_of_nonneg (div_nonneg (by positivity) hβ_pos.le), div_eq_mul_inv]
      calc ((i : ℝ) + 1)⁻¹ * (stepContractionProd N₁ τ i)⁻¹
          ≤ ((i : ℝ) + 1)⁻¹ * (c_lo⁻¹ * ((i : ℝ) + 1) ^ τ) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = c_lo⁻¹ * (((i : ℝ) + 1) ^ τ * ((i : ℝ) + 1) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; ring
        _ = c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := by
            rw [← Real.rpow_add hi1, ← sub_eq_add_neg]
  have hsum_mart_int : Summable (fun i ↦ ∫ ω, w i ω ^ 2 * ‖stepNoise P ℱ X i ω‖ ^ 2 ∂P) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun i ↦ ?_)
      ((summable_one_add_rpow_of_lt_neg_one (by linarith : 2 * τ - 2 < -1)).mul_left
        (4 * c_lo⁻¹ ^ 2))
    have hpt : ∀ᵐ ω ∂P, w i ω ^ 2 * ‖stepNoise P ℱ X i ω‖ ^ 2 ≤
        4 * c_lo⁻¹ ^ 2 * ((i : ℝ) + 1) ^ (2 * τ - 2) := (hd_bdd i).mono fun ω hω ↦ by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bnd i) 2; rw [sq_abs] at h1
      have h2 : ‖stepNoise P ℱ X i ω‖ ^ 2 ≤ 4 := by
        rw [Real.norm_eq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) hω 2).trans_eq (by norm_num : (2 : ℝ) ^ 2 = 4)
      have hpow : (((i : ℝ) + 1) ^ (τ - 1)) ^ 2 = ((i : ℝ) + 1) ^ (2 * τ - 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
        congr 1; ring
      calc w i ω ^ 2 * ‖stepNoise P ℱ X i ω‖ ^ 2
          ≤ (c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1)) ^ 2 * 4 :=
            mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
        _ = 4 * c_lo⁻¹ ^ 2 * ((i : ℝ) + 1) ^ (2 * τ - 2) := by rw [mul_pow, hpow]; ring
    have hint_lhs : Integrable (fun ω ↦ w i ω ^ 2 * ‖stepNoise P ℱ X i ω‖ ^ 2) P :=
      (show (fun ω ↦ w i ω ^ 2 * ‖stepNoise P ℱ X i ω‖ ^ 2) =
        fun ω ↦ ‖w i ω • stepNoise P ℱ X i ω‖ ^ 2 by
        ext ω; rw [norm_smul, mul_pow, Real.norm_eq_abs (w i ω), sq_abs]) ▸
        ((hd_mem i).const_smul (coeff i)).integrable_norm_pow (by norm_num)
    exact (integral_mono_ae hint_lhs (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  obtain ⟨S_lim, _, _, hS_ae⟩ := hd_mda.exists_memLp_two_and_ae_tendsto_weightedNoiseSum
    (fun _ ↦ stronglyMeasurable_const) (fun i ↦ (hd_mem i).const_smul (coeff i)) hsum_mart_int
  let ε := (τ - κ) / (M + 1)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  let J₀ := max N₁ (Nat.floor (4 * κ) + 1)
  obtain ⟨hA_meas, _, hA_ae, _⟩ := ae_good_tail_event_and_tendsto_compl hε_pos hX_adapt hAS
  let A := fun j ↦ {ω | ∀ t, j ≤ t → |walkPosition X t ω / (t : ℝ) - yStar| ≤ ε}
  have htail_sq_ae : ∀ j ≥ J₀, ∀ᵐ ω ∂P, ω ∈ A j →
      Summable (fun i : ℕ ↦
        ((i : ℝ) + 1) ^ (τ - 1) * (walkPosition X i ω / (i : ℝ) - yStar) ^ 2) :=
    fun j hj ↦ by
      have hn₀j : n₀ ≤ j := hn₀N₁.trans ((le_max_left _ _).trans hj)
      have h4κ : 4 * κ < (j : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one (4 * κ)
        have hjfl : ((Nat.floor (4 * κ) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast (le_max_right N₁ (Nat.floor (4 * κ) + 1)).trans hj
        push_cast at hjfl; linarith
      obtain ⟨C_u, _, hu_bnd⟩ := stoppedSqIntegral_closed_bound hn₀ hn₀j hyStar hM
        (by linarith : 0 < κ) hκ2 h4κ hX_pm1 hX_adapt hcond hG_diff hb_nn hGinf_quad
      let S₂ := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 2)
      have hS₂_sum := summable_one_add_rpow_of_lt_neg_one (by linarith : 2 * κ - 2 < -1)
      have hsum_u : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) *
          stoppedSqIntegral P X yStar ε j i) := by
        rw [← summable_nat_add_iff j]
        refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (by
            rw [stoppedSqIntegral_def]
            exact integral_nonneg fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _))
          (fun m ↦ ?_)
          (((summable_nat_add_iff j).mpr (summable_one_add_rpow_of_lt_neg_one
            (by linarith : τ - 2 * κ - 1 < -1))).mul_left (C_u * (1 + S₂)) |>.add
            (((summable_nat_add_iff j).mpr hb_sum2).mul_left C_u))
        have hi1 : (0 : ℝ) < ((m + j : ℕ) : ℝ) + 1 := by positivity
        have hS₂_le := hS₂_sum.sum_le_tsum (Finset.Icc j (m + j - 1))
          fun _ _ ↦ Real.rpow_nonneg (by positivity) _
        have hpow_comb : (((m + j : ℕ) : ℝ) + 1) ^ (τ - 1) *
            (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) = (((m + j : ℕ) : ℝ) + 1) ^ (τ - 2 * κ - 1) := by
          rw [← Real.rpow_add hi1, show τ - 1 + -2 * κ = τ - 2 * κ - 1 by ring]
        have hcomb_bnd : stoppedSqIntegral P X yStar ε j (m + j) ≤
            C_u * (1 + S₂) * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) +
            C_u * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) *
              ∑ t ∈ Finset.Icc n₀ (m + j - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t := by
          have h1 := hu_bnd (m + j) (Nat.le_add_left j m)
          have h2 : C_u * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) *
                ∑ t ∈ Finset.Icc j (m + j - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
              C_u * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) * S₂ :=
            mul_le_mul_of_nonneg_left hS₂_le (mul_nonneg (by positivity : 0 ≤ C_u)
              (Real.rpow_nonneg hi1.le (-2 * κ)))
          linarith
        calc (((m + j : ℕ) : ℝ) + 1) ^ (τ - 1) * stoppedSqIntegral P X yStar ε j (m + j)
            ≤ (((m + j : ℕ) : ℝ) + 1) ^ (τ - 1) *
                (C_u * (1 + S₂) * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) +
                C_u * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) *
                  ∑ t ∈ Finset.Icc n₀ (m + j - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) :=
              mul_le_mul_of_nonneg_left hcomb_bnd (Real.rpow_nonneg hi1.le _)
          _ = _ := by
              calc (((m + j : ℕ) : ℝ) + 1) ^ (τ - 1) * _
                  = C_u * (1 + S₂) * ((((m + j : ℕ) : ℝ) + 1) ^ (τ - 1) *
                      (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ)) +
                    C_u * (((((m + j : ℕ) : ℝ) + 1) ^ (τ - 1) *
                      (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ)) *
                      ∑ t ∈ Finset.Icc n₀ (m + j - 1), ((t : ℝ) + 1) ^ (2 * κ - 1) * b t) := by
                      ring
                _ = _ := by rw [hpow_comb]
      let g : ℕ → Ω → ℝ := fun i ω ↦ if i < j then 0 else ((i : ℝ) + 1) ^ (τ - 1) *
        (A j).indicator (fun ω' ↦ (walkPosition X i ω' / (i : ℝ) - yStar) ^ 2) ω
      have hg_int : ∀ i, Integrable (g i) P := fun i ↦ by
        dsimp [g]; split_ifs
        · exact integrable_zero _ _ _
        · exact (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar (hA_meas j) i).const_mul _
      have hg_sum : Summable (fun i ↦ ∫ ω, g i ω ∂P) := by
        rw [← summable_nat_add_iff j]
        refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun ω ↦ by
          dsimp [g]; rw [ite_eq_right (by omega : ¬ m + j < j)]
          exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _))
          (fun m ↦ ?_) ((summable_nat_add_iff j).mpr hsum_u)
        simp only [g, ite_eq_right (by omega : ¬ m + j < j), integral_const_mul,
          stoppedSqIntegral_def, goodPrefixEvent_def]
        exact mul_le_mul_of_nonneg_left (integral_mono
          (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar (hA_meas j) (m + j))
          (indicator_sub_yStar_sq_integrable hX_pm1 hX_adapt hyStar
            (ℱ.le (m + j) _ (goodPrefixEvent_measurable hX_adapt yStar ε j (m + j))) (m + j))
          (Set.indicator_le_indicator_of_subset (fun _ hω t hjt _ ↦ hω t hjt)
            fun _ ↦ sq_nonneg _)) (Real.rpow_nonneg (by positivity) _)
      refine (ae_summable_of_nonneg_of_summable_integral hg_int (fun i ↦ ae_of_all _ fun ω ↦ by
        dsimp [g]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)) hg_sum).mono fun ω hω hωA ↦ ?_
      rw [← summable_nat_add_iff j]
      exact ((summable_nat_add_iff j).mpr hω).congr fun m ↦ by
        dsimp [g]; rw [ite_eq_right (by omega : ¬ m + j < j), Set.indicator_of_mem hωA]
  have hae_conv : ∀ᵐ ω ∂P, ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * (walkPosition X n ω / n - yStar)) atTop (𝓝 L) := by
    have htail_all : ∀ᵐ ω ∂P, ∀ j, J₀ ≤ j → ω ∈ A j →
        Summable (fun i : ℕ ↦
          ((i : ℝ) + 1) ^ (τ - 1) * (walkPosition X i ω / (i : ℝ) - yStar) ^ 2) :=
      ae_all_iff.mpr fun j ↦ by
        by_cases hj : J₀ ≤ j
        · exact (htail_sq_ae j hj).mono fun ω h _ hA ↦ h hA
        · exact ae_of_all _ fun _ h _ ↦ absurd h hj
    filter_upwards [hS_ae, hA_ae J₀, htail_all, ae_condExp_eq_G hcond]
      with ω hSω ⟨j, hjJ, hωA⟩ hts hcondω
    have hsum_sq := hts j hjJ hωA
    have hdom_sum : Summable (fun i : ℕ ↦ if i < N₁ then 0 else
        c_lo⁻¹ * (((i : ℝ) + 1) ^ (τ - 1) * b i) +
          (c_lo⁻¹ * M) * (((i : ℝ) + 1) ^ (τ - 1) * (walkPosition X i ω / (i : ℝ) - yStar) ^ 2)) :=
      (summable_nat_add_iff N₁).mp (((summable_nat_add_iff N₁).mpr
        ((hb_sum1.mul_left c_lo⁻¹).add (hsum_sq.mul_left (c_lo⁻¹ * M)))).congr fun m ↦ by
        rw [ite_eq_right (by omega : ¬ m + N₁ < N₁)])
    have hrem_sum : Summable (fun i ↦ coeff i * driftRem P ℱ X G G_inf yStar τ i ω) := by
      refine Summable.of_norm_bounded hdom_sum fun i ↦ ?_
      dsimp only [coeff]; split_ifs with hi
      · simp
      · have hin0 : n₀ ≤ i := hn₀N₁.trans (Nat.le_of_not_lt hi)
        have hdr : |driftRem P ℱ X G G_inf yStar τ i ω| ≤
            b i + M * (walkPosition X i ω / (i : ℝ) - yStar) ^ 2 := by
          rw [driftRem_apply, hcondω i hin0, sub_self, zero_add]
          exact (abs_add_le _ _).trans (add_le_add (hG_diff i hin0 ω)
            (hGinf_quad _ (walkPosition_div_mem_Icc hX_pm1 (hn₀.trans hin0) ω)))
        have hc_bnd := hcoeff_bnd i
        dsimp only [coeff] at hc_bnd; rw [ite_eq_right hi] at hc_bnd
        rw [Real.norm_eq_abs, abs_mul]
        calc |((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i| * |driftRem P ℱ X G G_inf yStar τ i ω|
            ≤ (c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1)) *
                (b i + M * (walkPosition X i ω / (i : ℝ) - yStar) ^ 2) :=
              mul_le_mul hc_bnd hdr (abs_nonneg _) (by positivity)
          _ = _ := by ring
    let R_lim := ∑' i, coeff i * driftRem P ℱ X G G_inf yStar τ i ω
    have hRω : Tendsto (fun n ↦ ∑ i ∈ Finset.Ico N₁ n, coeff i * driftRem P ℱ X G G_inf yStar τ i ω)
        atTop (𝓝 R_lim) :=
      hrem_sum.hasSum.tendsto_sum_nat.congr' ((eventually_ge_atTop N₁).mono fun n hn ↦ by
        dsimp only
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive
            (f := fun i ↦ coeff i * driftRem P ℱ X G G_inf yStar τ i ω) (Nat.zero_le N₁) hn,
          Nat.Ico_zero_eq_range,
          Finset.sum_eq_zero fun i hi ↦ by simp [coeff, Finset.mem_range.mp hi], zero_add])
    have hSω' : Tendsto (fun n ↦ ∑ i ∈ Finset.Ico N₁ n, coeff i * stepNoise P ℱ X i ω)
        atTop (𝓝 (S_lim ω)) :=
      hSω.congr' ((eventually_ge_atTop N₁).mono fun n hn ↦ by
        simp only [weightedNoiseSum_def, smul_eq_mul]
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (f := fun i ↦ coeff i * stepNoise P ℱ X i ω)
            (Nat.zero_le N₁) hn,
          Nat.Ico_zero_eq_range,
          Finset.sum_eq_zero fun i hi ↦ by simp [coeff, Finset.mem_range.mp hi], zero_add])
    have hβ_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ * stepContractionProd N₁ τ (n - 1))
        atTop (𝓝 c) :=
      (hc_lim.comp (tendsto_sub_atTop_nat 1)).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        simp only [Function.comp_def]
        rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) from by exact_mod_cast Nat.sub_add_cancel hn])
    refine ⟨c * ((walkPosition X N₁ ω / (N₁ : ℝ) - yStar) + S_lim ω + R_lim), ?_⟩
    refine (hβ_lim.mul ((tendsto_const_nhds.add hSω').add hRω)).congr'
      ((eventually_ge_atTop N₁).mono fun n hn ↦ ?_)
    dsimp only
    have hrew1 : ∑ i ∈ Finset.Ico N₁ n, coeff i * stepNoise P ℱ X i ω =
        ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          stepNoise P ℱ X i ω :=
      Finset.sum_congr rfl fun i hi ↦ by simp [coeff, not_lt.mpr (Finset.mem_Ico.mp hi).1]
    have hrew2 : ∑ i ∈ Finset.Ico N₁ n, coeff i * driftRem P ℱ X G G_inf yStar τ i ω =
        ∑ i ∈ Finset.Ico N₁ n, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          driftRem P ℱ X G G_inf yStar τ i ω :=
      Finset.sum_congr rfl fun i hi ↦ by simp [coeff, not_lt.mpr (Finset.mem_Ico.mp hi).1]
    rw [hrew1, hrew2, walkPosition_div_sub_iterated_eq P ℱ X G G_inf yStar τ hN₁ hN₁τ hn ω]; ring
  refine ⟨fun ω ↦ if h : ∃ L : ℝ, Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ τ * (walkPosition X n ω / n - yStar)) atTop (𝓝 L) then h.choose else 0, ?_⟩
  exact hae_conv.mono fun ω hω ↦ by simp only [dite_eq_left hω]; exact hω.choose_spec

end

end Papers.arxiv_2507_14626
