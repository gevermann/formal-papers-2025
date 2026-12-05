module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Bell Pan, Damon L. Woodard,
   "Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution
   Shift", arXiv:2510.07509 (v1), https://arxiv.org/abs/2510.07509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07509.Convergence

import Mathlib.Tactic

/-!
# Iterative Convergence of Multimodal Co-Training (`arXiv:2510.07509v1`)

Formalization of Theorem 3.5 (`\label{theo1}`, compiled lines 253–269 and 582–610) of
Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization via Multimodal Co-Training under
Data Scarcity and Distribution Shift*, `arXiv:2510.07509v1`, together with an unconditional
non-degenerate `Bool × Bool × Bool` retraining domain witness.

## Main declarations

- `Papers.«arxiv-2510.07509».cotraining_round_contraction`,
  `Papers.«arxiv-2510.07509».cotraining_strict_decrease_iff`,
  `Papers.«arxiv-2510.07509».cotraining_geometric_convergence`: algebraic per-round maximum-error
  contraction with factor $\lambda = 1 - \alpha$, strict decrease threshold
  $c_{\min} < (1 - \lambda) M$, and explicit $k$-round geometric convergence bounds.
- `Papers.«arxiv-2510.07509».cotraining_two_view_round_contraction`,
  `Papers.«arxiv-2510.07509».cotraining_two_view_geometric_convergence`: measure-theoretic
  Theorem 3.5 (`\label{theo1}`) round contraction and multi-round geometric convergence derived
  directly from the view-1 and view-2 finite-sample VC excess-risk retraining bounds
  (`cotraining_one_step_expected_error_le` and `cotraining_one_step_expected_error_two_le`).
- `Papers.«arxiv-2510.07509».exists_joint_retraining_domain_witness`: unconditional non-degenerate
  `Bool × Bool × Bool` retraining witness with conditional independence, $\mathrm{VC} = 1$,
  symmetric second-view noise $\eta_2 = 1/4$, non-constant ERM retraining, and strict expected
  improvement.

## Source correspondence

Formalizes Section 3.2, Theorem 3.5 (`\label{theo1}`, compiled lines 253–269 and 582–610) of
Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization via Multimodal Co-Training under
Data Scarcity and Distribution Shift*, `arXiv:2510.07509v1`.

## Source notes

Statement discrepancies in `arXiv:2510.07509v1` (`templateArxiv.tex`,
lines 253–269 and 582–610) resolved in the repaired theorems (see
`Papers/arxiv-2510.07509/README.md` `## Formalization Notes` and
`Papers/arxiv-2510.07509/Errata.lean`):
1. Line 595 simplifies $(1 - \alpha)\epsilon_{\max}^{(k)} + \alpha\epsilon_{\max}^{(k)} + c_{\min}$
   to $\epsilon_{\max}^{(k)} + c_{\min}$ rather than $(1 - \alpha)\epsilon_{\max}^{(k)} + c_{\min}$.
2. Line 266 omits the threshold $c_{\min} < (1 - \lambda)\max_{i=1,2}\epsilon^{(i,k)}$ noted in
   the proof (line 603).
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Algebraic Round Contraction and Geometric Convergence Helpers -/

section AlgebraicConvergence

/-- **One-Round Maximum-Error Contraction**: if $\alpha \in (0, 1)$, $e_1, e_2 \ge 0$, and the
next-round errors satisfy $e_i' \le (1 - \alpha) e_i + c_{\min}$ for $i = 1, 2$, then
$\lambda = 1 - \alpha \in (0, 1)$, each view error satisfies the cross-view convex bound
$e_i' \le (1 - \alpha) e_i + \alpha e_j + c_{\min}$, and
$\max(e_1', e_2') \le \lambda \max(e_1, e_2) + c_{\min}$. -/
theorem cotraining_round_contraction {α cMin e₁ e₂ e₁' e₂' : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h1 : e₁' ≤ (1 - α) * e₁ + cMin) (h2 : e₂' ≤ (1 - α) * e₂ + cMin) :
    0 < 1 - α ∧ 1 - α < 1 ∧
      e₁' ≤ (1 - α) * e₁ + α * e₂ + cMin ∧
      e₂' ≤ (1 - α) * e₂ + α * e₁ + cMin ∧
      max e₁' e₂' ≤ (1 - α) * max e₁ e₂ + cMin := by
  have hlam_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hlam_lt : 1 - α < 1 := sub_lt_self 1 hα₀
  have hαe₂ : 0 ≤ α * e₂ := mul_nonneg hα₀.le he₂
  have hαe₁ : 0 ≤ α * e₁ := mul_nonneg hα₀.le he₁
  have hmax₁ : e₁' ≤ (1 - α) * max e₁ e₂ + cMin :=
    h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left e₁ e₂) hlam_pos.le) cMin)
  have hmax₂ : e₂' ≤ (1 - α) * max e₁ e₂ + cMin :=
    h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_right e₁ e₂) hlam_pos.le) cMin)
  exact ⟨hlam_pos, hlam_lt, by linarith, by linarith, max_le hmax₁ hmax₂⟩

/-- **Strict Decrease Threshold**: the contracted upper bound $\lambda M + c_{\min}$ is strictly
below $M$ if and only if $c_{\min} < (1 - \lambda) M$. -/
theorem cotraining_strict_decrease_iff (lam cMin M : ℝ) :
    lam * M + cMin < M ↔ cMin < (1 - lam) * M := by
  rw [show (1 - lam) * M = M - lam * M by ring, lt_sub_iff_add_lt']

/-- **Iterative Co-Training Geometric Convergence**: if the worst-case view error
$M_k = \max(e_1(k), e_2(k))$ satisfies $M_{k+1} \le \lambda M_k + c_{\min}$ for all $k$ with
$0 \le \lambda < 1$ and $c_{\min} \ge 0$, then for every $k \in \mathbb{N}$,
$$M_k \le \lambda^k M_0 + c_{\min} \frac{1 - \lambda^k}{1 - \lambda} \le
\lambda^k M_0 + \frac{c_{\min}}{1 - \lambda}.$$ -/
theorem cotraining_geometric_convergence (e₁ e₂ : ℕ → ℝ) {lam cMin : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hcMin : 0 ≤ cMin)
    (hstep : ∀ k : ℕ, max (e₁ (k + 1)) (e₂ (k + 1)) ≤ lam * max (e₁ k) (e₂ k) + cMin)
    (k : ℕ) :
    max (e₁ k) (e₂ k) ≤ lam ^ k * max (e₁ 0) (e₂ 0) + cMin * (1 - lam ^ k) / (1 - lam) ∧
      max (e₁ k) (e₂ k) ≤ lam ^ k * max (e₁ 0) (e₂ 0) + cMin / (1 - lam) := by
  have hpos : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hgeom : ∀ n : ℕ, max (e₁ n) (e₂ n) ≤
      lam ^ n * max (e₁ 0) (e₂ 0) + cMin * (1 - lam ^ n) / (1 - lam) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hmul : lam * max (e₁ n) (e₂ n) ≤
          lam * (lam ^ n * max (e₁ 0) (e₂ 0) + cMin * (1 - lam ^ n) / (1 - lam)) :=
        mul_le_mul_of_nonneg_left ih hlam₀
      have hrec := (hstep n).trans (add_le_add_left hmul cMin)
      have hid : lam * (lam ^ n * max (e₁ 0) (e₂ 0) + cMin * (1 - lam ^ n) / (1 - lam)) + cMin =
          lam ^ (n + 1) * max (e₁ 0) (e₂ 0) + cMin * (1 - lam ^ (n + 1)) / (1 - lam) := by
        field_simp [hpos.ne']
        ring
      exact hrec.trans_eq hid
  have hpow_nn : 0 ≤ lam ^ k := pow_nonneg hlam₀ k
  have hnum_le : cMin * (1 - lam ^ k) ≤ cMin :=
    mul_le_of_le_one_right hcMin (sub_le_self 1 hpow_nn)
  have hdiv_le : cMin * (1 - lam ^ k) / (1 - lam) ≤ cMin / (1 - lam) :=
    div_le_div_of_nonneg_right hnum_le hpos.le
  exact ⟨hgeom k, (hgeom k).trans (add_le_add_right hdiv_le _)⟩

end AlgebraicConvergence

/-! ### 2. Measure-Theoretic Two-View Contraction and Geometric Convergence -/

section TwoViewConvergence

private lemma cMin_term_mono {d dMax N : ℕ} {η ηMax α εOpt : ℝ}
    (hd : d ≤ dMax) (hN : 1 ≤ N) (hη₀ : 0 ≤ η) (hη_le : η ≤ ηMax)
    (hηMax_lt : ηMax < 1 / 2) (hα₀ : 0 < α) (hα₁ : α < 1) (hεOpt : 0 ≤ εOpt) :
    (4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * η) ≤
      (4 * √(2 * ((dMax : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * ηMax) := by
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hd_le : (d : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hd
  have hnum_le :
      4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt ≤
        4 * √(2 * ((dMax : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt := by
    have hmul : (d : ℝ) * Real.log ((N : ℝ) + 1) ≤ (dMax : ℝ) * Real.log ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hd_le hlog_nn
    have hadd : (d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2 ≤
        (dMax : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2 :=
      add_le_add_left hmul (Real.log 2)
    have hdiv : 2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ) ≤
        2 * ((dMax : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / (N : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hadd zero_le_two)
        (Nat.cast_nonneg N)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (by positivity)) εOpt
  have hηMax_nn : 0 ≤ ηMax := hη₀.trans hη_le
  have hprod_lt : 2 * α * ηMax < 1 := by
    have h1 : α * ηMax ≤ 1 * ηMax := mul_le_mul_of_nonneg_right hα₁.le hηMax_nn
    linarith
  have hcMax_pos : 0 < 1 - 2 * α * ηMax := sub_pos.mpr hprod_lt
  have hden_le : 1 - 2 * α * ηMax ≤ 1 - 2 * α * η := by
    have hmul : 2 * α * η ≤ 2 * α * ηMax :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    linarith
  have hnum_nn :
      0 ≤ 4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt := by
    positivity
  have hstep1 :
      (4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * η) ≤
        (4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * ηMax) :=
    div_le_div_of_nonneg_left hnum_nn hcMax_pos hden_le
  have hstep2 :
      (4 * √(2 * ((d : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * ηMax) ≤
        (4 * √(2 * ((dMax : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * ηMax) :=
    div_le_div_of_nonneg_right hnum_le hcMax_pos.le
  exact hstep1.trans hstep2

private lemma cMin_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {ℋ₁ : Set (X₁ → Bool)} {ℋ₂ : Set (X₂ → Bool)}
    {εSuff : ℝ} (hSuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ εSuff)
    (d₁ d₂ N : ℕ) {ηMax α εOpt : ℝ} (hηMax_nn : 0 ≤ ηMax) (hηMax_lt : ηMax < 1 / 2)
    (hα₁ : α < 1) (hεOpt : 0 ≤ εOpt) :
    0 ≤ εSuff +
      (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * ηMax) := by
  obtain ⟨hStar, _, _, hRisk⟩ := isViewOneSufficient_iff.mp hSuff.1
  have hεSuff_nn : 0 ≤ εSuff := (viewOneError_nonneg P hStar).trans hRisk
  have hprod_lt : 2 * α * ηMax < 1 := by
    have h1 : α * ηMax ≤ 1 * ηMax := mul_le_mul_of_nonneg_right hα₁.le hηMax_nn
    linarith
  have hcMax_pos : 0 < 1 - 2 * α * ηMax := sub_pos.mpr hprod_lt
  have hnum_nn :
      0 ≤ 4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt := by
    positivity
  exact add_nonneg hεSuff_nn (div_nonneg hnum_nn hcMax_pos.le)

/-- **Measure-Theoretic One-Round Co-Training Contraction** (Theorem 3.5, `\label{theo1}`):
under conditional independence of views, countable measurable hypothesis classes $\mathcal{H}_1,
\mathcal{H}_2$ with VC dimensions at most $d_1, d_2$, multi-view sufficiency with threshold
$\varepsilon_{\mathrm{suff}}$, classifiers $h^{(1)}, h^{(2)}$ with symmetric class-conditional
error rates $\eta_1, \eta_2 \le \eta_{\max} < 1/2$, mixture weight $\alpha \in (0, 1)$, and
approximate ERM retraining rules on $N \ge 1$ i.i.d. draws from `mixtureMeasure P h₂ α` and
`mixtureMeasureOne P h₁ α`, letting
$c_{\min} = \varepsilon_{\mathrm{suff}} +
\frac{4\sqrt{2(\max(d_1, d_2)\ln(N+1) + \ln 2)/N} + \varepsilon_{\mathrm{opt}}}{1 -
2\alpha\eta_{\max}}$,
the expected next-round errors $e_1', e_2'$ satisfy the cross-view convex bounds, worst-case
contraction $\max(e_1', e_2') \le (1 - \alpha)\max(e_1, e_2) + c_{\min}$, strict decrease
equivalence, and $0 \le c_{\min}$. -/
theorem cotraining_two_view_round_contraction {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₁ : Set (X₁ → Bool)} (hcount₁ : ℋ₁.Countable) (hmeas₁ : ∀ h₁' ∈ ℋ₁, Measurable h₁')
    {ℋ₂ : Set (X₂ → Bool)} (hcount₂ : ℋ₂.Countable) (hmeas₂ : ∀ h₂' ∈ ℋ₂, Measurable h₂')
    {d₁ d₂ : ℕ} (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {εSuff : ℝ} (hSuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ εSuff)
    {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) {h₂ : X₂ → Bool} (hh₂ : Measurable h₂)
    {η₁ η₂ ηMax : ℝ}
    (hη₁ : HasSymmetricCondErrorOne P h₁ η₁) (hη₂ : HasSymmetricCondErrorTwo P h₂ η₂)
    (hη₁_le : η₁ ≤ ηMax) (hη₂_le : η₂ ≤ ηMax) (hηMax_lt : ηMax < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {N : ℕ} (hN : 1 ≤ N)
    {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (retrain₁ : (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool))
    (retrain₂ : (Fin N → X₁ × X₂ × Bool) → (X₂ → Bool))
    (hhRetrain₁ : ∀ S, retrain₁ S ∈ ℋ₁) (hhRetrain₂ : ∀ S, retrain₂ S ∈ ℋ₂)
    (hint₁ : Integrable (fun S ↦ viewOneError P (retrain₁ S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α))
    (hint₂ : Integrable (fun S ↦ viewTwoError P (retrain₂ S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α))
    (herm₁ : ∀ S, ∀ h₁' ∈ ℋ₁, empiricalError S (fun u ↦ retrain₁ S u.1) ≤
      empiricalError S (fun u ↦ h₁' u.1) + εOpt)
    (herm₂ : ∀ S, ∀ h₂' ∈ ℋ₂, empiricalError S (fun u ↦ retrain₂ S u.2) ≤
      empiricalError S (fun u ↦ h₂' u.2) + εOpt) :
    let e₁' : ℝ := ∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (retrain₁ S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α)
    let e₂' : ℝ := ∫ S : Fin N → X₁ × X₂ × Bool, viewTwoError P (retrain₂ S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α)
    let cMin : ℝ := εSuff +
      (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * ηMax)
    e₁' ≤ (1 - α) * viewOneError P h₁ + α * viewTwoError P h₂ + cMin ∧
      e₂' ≤ (1 - α) * viewTwoError P h₂ + α * viewOneError P h₁ + cMin ∧
      max e₁' e₂' ≤ (1 - α) * max (viewOneError P h₁) (viewTwoError P h₂) + cMin ∧
      ((1 - α) * max (viewOneError P h₁) (viewTwoError P h₂) + cMin <
          max (viewOneError P h₁) (viewTwoError P h₂) ↔
        cMin < α * max (viewOneError P h₁) (viewTwoError P h₂)) ∧
      0 ≤ cMin := by
  dsimp only
  have h1_base := cotraining_one_step_expected_error_le P hIndep hcount₁ hmeas₁ hvc₁ hSuff.1 hh₂
    hη₂ (hη₂_le.trans_lt hηMax_lt) hα₀ hα₁.le hN hεOpt retrain₁ hhRetrain₁ hint₁ herm₁
  have h2_base := cotraining_one_step_expected_error_two_le P hIndep hcount₂ hmeas₂ hvc₂ hSuff.2
    hh₁ hη₁ (hη₁_le.trans_lt hηMax_lt) hα₀ hα₁.le hN hεOpt retrain₂ hhRetrain₂ hint₂ herm₂
  have hc1 := cMin_term_mono (le_max_left d₁ d₂) hN hη₂.1 hη₂_le hηMax_lt hα₀ hα₁ hεOpt
  have hc2 := cMin_term_mono (le_max_right d₁ d₂) hN hη₁.1 hη₁_le hηMax_lt hα₀ hα₁ hεOpt
  have he1_cMin :
      (∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (retrain₁ S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α)) ≤
        εSuff + (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * ηMax) :=
    h1_base.trans (add_le_add_right (by simpa only [Nat.cast_max] using hc1) εSuff)
  have he2_cMin :
      (∫ S : Fin N → X₁ × X₂ × Bool, viewTwoError P (retrain₂ S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α)) ≤
        εSuff + (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
          (1 - 2 * α * ηMax) :=
    h2_base.trans (add_le_add_right (by simpa only [Nat.cast_max] using hc2) εSuff)
  have hlam_nn : 0 ≤ 1 - α := (sub_pos.mpr hα₁).le
  have hstep₁ :
      (∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (retrain₁ S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α)) ≤
        (1 - α) * viewOneError P h₁ +
          (εSuff + (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) +
            εOpt) / (1 - 2 * α * ηMax)) :=
    he1_cMin.trans (le_add_of_nonneg_left (mul_nonneg hlam_nn (viewOneError_nonneg P h₁)))
  have hstep₂ :
      (∫ S : Fin N → X₁ × X₂ × Bool, viewTwoError P (retrain₂ S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P h₁ α)) ≤
        (1 - α) * viewTwoError P h₂ +
          (εSuff + (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) +
            εOpt) / (1 - 2 * α * ηMax)) :=
    he2_cMin.trans (le_add_of_nonneg_left (mul_nonneg hlam_nn (viewTwoError_nonneg P h₂)))
  have hc := cotraining_round_contraction hα₀ hα₁
    (viewOneError_nonneg P h₁) (viewTwoError_nonneg P h₂) hstep₁ hstep₂
  have hstrict := cotraining_strict_decrease_iff (1 - α)
    (εSuff + (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
      (1 - 2 * α * ηMax))
    (max (viewOneError P h₁) (viewTwoError P h₂))
  rw [show 1 - (1 - α) = α by ring] at hstrict
  have hcMin_nn := cMin_nonneg P hSuff d₁ d₂ N (hη₁.1.trans hη₁_le) hηMax_lt hα₁ hεOpt
  exact ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hstrict, hcMin_nn⟩

/-- **Measure-Theoretic Geometric Co-Training Convergence** (Theorem 3.5, `\label{theo1}`):
for sequences of measurable classifiers $h_1(k), h_2(k)$ with symmetric class-conditional error
rates $\eta_1(k), \eta_2(k) \le \eta_{\max} < 1/2$ and round-by-round
$\varepsilon_{\mathrm{opt}}$-ERM
retraining rules on $N \ge 1$ i.i.d. draws from `mixtureMeasure P (h₂ k) α` and
`mixtureMeasureOne P (h₁ k) α`, the expected round-$k$ error sequences
$E_1(0) = \mathrm{viewOneError}(P, h_1(0))$,
$E_1(k+1) = \mathbb{E}[\mathrm{viewOneError}(P, \mathrm{retrain}_1(k, S))]$ (and symmetrically
$E_2$) satisfy for every $k \in \mathbb{N}$:
$$\max(E_1(k), E_2(k)) \le (1 - \alpha)^k \max(E_1(0), E_2(0)) +
c_{\min} \frac{1 - (1 - \alpha)^k}{\alpha} \le
(1 - \alpha)^k \max(E_1(0), E_2(0)) + \frac{c_{\min}}{\alpha}.$$ -/
theorem cotraining_two_view_geometric_convergence {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] (hIndep : AreViewsCondIndep P)
    {ℋ₁ : Set (X₁ → Bool)} (hcount₁ : ℋ₁.Countable) (hmeas₁ : ∀ h₁' ∈ ℋ₁, Measurable h₁')
    {ℋ₂ : Set (X₂ → Bool)} (hcount₂ : ℋ₂.Countable) (hmeas₂ : ∀ h₂' ∈ ℋ₂, Measurable h₂')
    {d₁ d₂ : ℕ} (hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) d₁)
    (hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) d₂)
    {εSuff : ℝ} (hSuff : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ εSuff)
    (h₁ : ℕ → X₁ → Bool) (hh₁ : ∀ k, Measurable (h₁ k))
    (h₂ : ℕ → X₂ → Bool) (hh₂ : ∀ k, Measurable (h₂ k))
    (η₁ η₂ : ℕ → ℝ) {ηMax : ℝ}
    (hη₁ : ∀ k, HasSymmetricCondErrorOne P (h₁ k) (η₁ k))
    (hη₂ : ∀ k, HasSymmetricCondErrorTwo P (h₂ k) (η₂ k))
    (hη₁_le : ∀ k, η₁ k ≤ ηMax) (hη₂_le : ∀ k, η₂ k ≤ ηMax) (hηMax_lt : ηMax < 1 / 2)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {N : ℕ} (hN : 1 ≤ N)
    {εOpt : ℝ} (hεOpt : 0 ≤ εOpt)
    (retrain₁ : ℕ → (Fin N → X₁ × X₂ × Bool) → (X₁ → Bool))
    (retrain₂ : ℕ → (Fin N → X₁ × X₂ × Bool) → (X₂ → Bool))
    (hhRetrain₁ : ∀ k S, retrain₁ k S ∈ ℋ₁) (hhRetrain₂ : ∀ k S, retrain₂ k S ∈ ℋ₂)
    (hint₁ : ∀ k, Integrable (fun S ↦ viewOneError P (retrain₁ k S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P (h₂ k) α))
    (hint₂ : ∀ k, Integrable (fun S ↦ viewTwoError P (retrain₂ k S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P (h₁ k) α))
    (herm₁ : ∀ k S, ∀ h₁' ∈ ℋ₁, empiricalError S (fun u ↦ retrain₁ k S u.1) ≤
      empiricalError S (fun u ↦ h₁' u.1) + εOpt)
    (herm₂ : ∀ k S, ∀ h₂' ∈ ℋ₂, empiricalError S (fun u ↦ retrain₂ k S u.2) ≤
      empiricalError S (fun u ↦ h₂' u.2) + εOpt)
    (k : ℕ) :
    let E₁ : ℕ → ℝ := fun n ↦ match n with
      | 0 => viewOneError P (h₁ 0)
      | j + 1 => ∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (retrain₁ j S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P (h₂ j) α)
    let E₂ : ℕ → ℝ := fun n ↦ match n with
      | 0 => viewTwoError P (h₂ 0)
      | j + 1 => ∫ S : Fin N → X₁ × X₂ × Bool, viewTwoError P (retrain₂ j S)
          ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P (h₁ j) α)
    let cMin : ℝ := εSuff +
      (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
        (1 - 2 * α * ηMax)
    max (E₁ k) (E₂ k) ≤ (1 - α) ^ k * max (E₁ 0) (E₂ 0) + cMin * (1 - (1 - α) ^ k) / α ∧
      max (E₁ k) (E₂ k) ≤ (1 - α) ^ k * max (E₁ 0) (E₂ 0) + cMin / α := by
  dsimp only
  let E₁ : ℕ → ℝ := fun n ↦ match n with
    | 0 => viewOneError P (h₁ 0)
    | j + 1 => ∫ S : Fin N → X₁ × X₂ × Bool, viewOneError P (retrain₁ j S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P (h₂ j) α)
  let E₂ : ℕ → ℝ := fun n ↦ match n with
    | 0 => viewTwoError P (h₂ 0)
    | j + 1 => ∫ S : Fin N → X₁ × X₂ × Bool, viewTwoError P (retrain₂ j S)
        ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasureOne P (h₁ j) α)
  let cMin : ℝ := εSuff +
    (4 * √(2 * ((max d₁ d₂ : ℝ) * Real.log ((N : ℝ) + 1) + Real.log 2) / N) + εOpt) /
      (1 - 2 * α * ηMax)
  have hE₁_nn : ∀ n : ℕ, 0 ≤ E₁ n := fun n ↦ match n with
    | 0 => viewOneError_nonneg P (h₁ 0)
    | j + 1 => integral_nonneg fun S ↦ viewOneError_nonneg P (retrain₁ j S)
  have hE₂_nn : ∀ n : ℕ, 0 ≤ E₂ n := fun n ↦ match n with
    | 0 => viewTwoError_nonneg P (h₂ 0)
    | j + 1 => integral_nonneg fun S ↦ viewTwoError_nonneg P (retrain₂ j S)
  have hcMin_nn : 0 ≤ cMin :=
    cMin_nonneg P hSuff d₁ d₂ N ((hη₁ 0).1.trans (hη₁_le 0)) hηMax_lt hα₁ hεOpt
  have hstep : ∀ n : ℕ, max (E₁ (n + 1)) (E₂ (n + 1)) ≤ (1 - α) * max (E₁ n) (E₂ n) + cMin := by
    intro n
    have h1_base := cotraining_one_step_expected_error_le P hIndep hcount₁ hmeas₁ hvc₁ hSuff.1
      (hh₂ n) (hη₂ n) ((hη₂_le n).trans_lt hηMax_lt) hα₀ hα₁.le hN hεOpt
      (retrain₁ n) (hhRetrain₁ n) (hint₁ n) (herm₁ n)
    have h2_base := cotraining_one_step_expected_error_two_le P hIndep hcount₂ hmeas₂ hvc₂ hSuff.2
      (hh₁ n) (hη₁ n) ((hη₁_le n).trans_lt hηMax_lt) hα₀ hα₁.le hN hεOpt
      (retrain₂ n) (hhRetrain₂ n) (hint₂ n) (herm₂ n)
    have hc1 := cMin_term_mono (le_max_left d₁ d₂) hN (hη₂ n).1 (hη₂_le n) hηMax_lt hα₀ hα₁ hεOpt
    have hc2 := cMin_term_mono (le_max_right d₁ d₂) hN (hη₁ n).1 (hη₁_le n) hηMax_lt hα₀ hα₁ hεOpt
    have hE1_le : E₁ (n + 1) ≤ cMin :=
      h1_base.trans (add_le_add_right (by simpa only [Nat.cast_max] using hc1) εSuff)
    have hE2_le : E₂ (n + 1) ≤ cMin :=
      h2_base.trans (add_le_add_right (by simpa only [Nat.cast_max] using hc2) εSuff)
    have hlam_nn : 0 ≤ 1 - α := (sub_pos.mpr hα₁).le
    have hmax_nn : 0 ≤ max (E₁ n) (E₂ n) := le_trans (hE₁_nn n) (le_max_left _ _)
    exact (max_le hE1_le hE2_le).trans (le_add_of_nonneg_left (mul_nonneg hlam_nn hmax_nn))
  have hconv := cotraining_geometric_convergence E₁ E₂
    (sub_nonneg.mpr hα₁.le) (sub_lt_self 1 hα₀) hcMin_nn hstep k
  rw [show 1 - (1 - α) = α by ring] at hconv
  exact hconv

end TwoViewConvergence

/-! ### 3. Unconditional Retraining Domain Witness -/

section RetrainingWitness

private lemma dirac_sum_apply {α : Type*} [MeasurableSpace α] [Fintype α]
    (w : α → ℝ≥0∞) {S : Set α} (hs : MeasurableSet S) :
    (∑ a : α, w a • Measure.dirac a) S = ∑ a : α, S.indicator w a := by
  have hsum : ∀ s : Finset α,
      (∑ a ∈ s, w a • Measure.dirac a) S = ∑ a ∈ s, S.indicator w a := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' a hs, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero,
        ih]
  exact hsum Finset.univ

/-- **Unconditional Non-Degenerate Retraining Domain Witness**: on
$\mathcal{X}_1 = \mathcal{X}_2 = \mathrm{Bool}$, there exists a conditionally independent
probability distribution $P$ with $P(Y = \mathrm{true}) = 5/12$, view-1 error $1/8$ for
$\mathrm{id}$, symmetric view-2 error $\eta_2 = 1/4$ for $\mathrm{id}$, hypothesis classes
$\mathcal{H}_1 = \{\mathrm{id}, \mathrm{const}\;\mathrm{false}\}$ ($\mathrm{VC} = 1$) and
$\mathcal{H}_2 = \{\mathrm{id}\}$, initial classifier $h_1 = \mathrm{const}\;\mathrm{false}$
with $0 < \varepsilon_{\mathrm{suff}} = 1/8 \le \eta_2 = 1/4 < \mathrm{viewOneError}(P, h_1) =
5/12 < 1/2$, mixture weight $\alpha = 1/2$, and an explicit non-constant ERM retraining rule
$h_{\mathrm{retrain}}$ achieving strict expected improvement
$\mathbb{E}[\mathrm{viewOneError}(P, h_{\mathrm{retrain}}(N, S))] \le
(1 - \alpha/2)\mathrm{viewOneError}(P, h_1) + (\alpha/2)\eta_2 <
\mathrm{viewOneError}(P, h_1)$ for all sufficiently large $N \ge N_0$. -/
theorem exists_joint_retraining_domain_witness :
    ∃ (P : Measure (Bool × Bool × Bool))
      (ℋ₁ ℋ₂ : Set (Bool → Bool))
      (h₁ h₂ : Bool → Bool)
      (εSuff η₂ α : ℝ)
      (hRetrain : ∀ N : ℕ, (Fin N → Bool × Bool × Bool) → (Bool → Bool)),
      IsProbabilityMeasure P ∧
      AreViewsCondIndep P ∧
      ℋ₁.Countable ∧
      ℋ₂.Countable ∧
      HasVCDimLe (viewOneSubsets ℋ₁) 1 ∧
      HasVCDimLe (viewTwoSubsets ℋ₂) 1 ∧
      IsViewOneSufficient P zeroOneLoss ℋ₁ εSuff ∧
      IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ η₂ ∧
      HasSymmetricCondErrorTwo P h₂ η₂ ∧
      0 < α ∧ α ≤ 1 ∧
      0 < εSuff ∧ εSuff ≤ η₂ ∧ η₂ < viewOneError P h₁ ∧ viewOneError P h₁ < 1 / 2 ∧
      (∃ S₁ S₂ : Fin 1 → Bool × Bool × Bool, hRetrain 1 S₁ ≠ hRetrain 1 S₂) ∧
      (∀ N : ℕ, 1 ≤ N →
        (∀ S, hRetrain N S ∈ ℋ₁) ∧
        Integrable (fun S ↦ viewOneError P (hRetrain N S))
          (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α) ∧
        (∀ S, ∀ h₁' ∈ ℋ₁,
          empiricalError S (fun u ↦ hRetrain N S u.1) ≤
            empiricalError S (fun u ↦ h₁' u.1))) ∧
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (∫ S : Fin N → Bool × Bool × Bool, viewOneError P (hRetrain N S)
            ∂(Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α)) ≤
          (1 - α / 2) * viewOneError P h₁ + (α / 2) * η₂ ∧
        (1 - α / 2) * viewOneError P h₁ + (α / 2) * η₂ < viewOneError P h₁) := by
  let pY : Bool → ℝ≥0 := fun y ↦ if y then (5 / 12 : ℝ≥0) else (7 / 12 : ℝ≥0)
  let p₁ : Bool → Bool → ℝ≥0 := fun y x₁ ↦ if x₁ = y then (7 / 8 : ℝ≥0) else (1 / 8 : ℝ≥0)
  let p₂ : Bool → Bool → ℝ≥0 := fun y x₂ ↦ if x₂ = y then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)
  let w : Bool × Bool × Bool → ℝ≥0 := fun z ↦ pY z.2.2 * p₁ z.2.2 z.1 * p₂ z.2.2 z.2.1
  let P : Measure (Bool × Bool × Bool) :=
    ∑ z : Bool × Bool × Bool, (w z : ℝ≥0∞) • Measure.dirac z
  let ℋ₁ : Set (Bool → Bool) := {id, fun _ ↦ false}
  let ℋ₂ : Set (Bool → Bool) := {id}
  let h₁ : Bool → Bool := fun _ ↦ false
  let h₂ : Bool → Bool := id
  let εSuff : ℝ := 1 / 8
  let η₂ : ℝ := 1 / 4
  let α : ℝ := 1 / 2
  let hRetrain : ∀ N : ℕ, (Fin N → Bool × Bool × Bool) → (Bool → Bool) := fun _ S ↦
    if empiricalError S (fun u ↦ id u.1) ≤ empiricalError S (fun _ ↦ false) then id
    else fun _ ↦ false
  have hp₁_sum : ∀ y : Bool, (∑ x₁ : Bool, p₁ y x₁) = 1 := fun y ↦ by
    cases y <;> simp only [Fintype.sum_bool, p₁] <;> norm_num
  have hp₂_sum : ∀ y : Bool, (∑ x₂ : Bool, p₂ y x₂) = 1 := fun y ↦ by
    cases y <;> simp only [Fintype.sum_bool, p₂] <;> norm_num
  have hP_rect : ∀ (A B : Set Bool) (y : Bool),
      P (A ×ˢ B ×ˢ {y}) =
        ((pY y * (∑ x₁ : Bool, A.indicator (p₁ y) x₁) *
          (∑ x₂ : Bool, B.indicator (p₂ y) x₂) : ℝ≥0) : ℝ≥0∞) := by
    intro A B y
    classical
    rw [dirac_sum_apply _ MeasurableSet.of_discrete]
    have hcoe : (∑ a : Bool × Bool × Bool, (A ×ˢ B ×ˢ ({y} : Set Bool)).indicator
        (fun z ↦ (w z : ℝ≥0∞)) a) =
        ((∑ a : Bool × Bool × Bool, (A ×ˢ B ×ˢ ({y} : Set Bool)).indicator w a : ℝ≥0) :
          ℝ≥0∞) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : a ∈ A ×ˢ B ×ˢ ({y} : Set Bool) <;> simp [ha]
    rw [hcoe]
    congr 1
    simp only [Fintype.sum_prod_type]
    have hsplit : ∀ x₁ x₂ : Bool,
        (∑ y' : Bool, (A ×ˢ B ×ˢ ({y} : Set Bool)).indicator w (x₁, x₂, y')) =
          if x₁ ∈ A ∧ x₂ ∈ B then w (x₁, x₂, y) else 0 := fun x₁ x₂ ↦ by
      rw [Finset.sum_eq_single y]
      · simp [Set.indicator_apply]
      · intro y' _ hy'
        simp [hy']
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    simp_rw [hsplit]
    calc (∑ x₁ : Bool, ∑ x₂ : Bool, if x₁ ∈ A ∧ x₂ ∈ B then w (x₁, x₂, y) else 0)
        = ∑ x₁ : Bool, ∑ x₂ : Bool,
            pY y * A.indicator (p₁ y) x₁ * B.indicator (p₂ y) x₂ := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
          by_cases hx₁ : x₁ ∈ A <;> by_cases hx₂ : x₂ ∈ B <;> simp [w, hx₁, hx₂]
      _ = ∑ x₁ : Bool, (pY y * A.indicator (p₁ y) x₁) *
            (∑ x₂ : Bool, B.indicator (p₂ y) x₂) := by
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = pY y * (∑ x₁ : Bool, A.indicator (p₁ y) x₁) *
            (∑ x₂ : Bool, B.indicator (p₂ y) x₂) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hP_rect_real : ∀ (A B : Set Bool) (y : Bool),
      P.real (A ×ˢ B ×ˢ {y}) =
        (pY y : ℝ) * (∑ x₁ : Bool, A.indicator (fun x ↦ (p₁ y x : ℝ)) x₁) *
          (∑ x₂ : Bool, B.indicator (fun x ↦ (p₂ y x : ℝ)) x₂) := by
    intro A B y
    rw [Measure.real, hP_rect, ENNReal.coe_toReal]
    push_cast
    rfl
  have hprob : IsProbabilityMeasure P := ⟨by
    have huniv : (Set.univ : Set (Bool × Bool × Bool)) =
        ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {true}) ∪
          ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {false}) := by
      ext z
      cases hz : z.2.2 <;> simp [hz]
    have hdisj : Disjoint ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {true})
        ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {false}) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at h1 h2
      exact Bool.noConfusion (h1.symm.trans h2)
    rw [huniv, measure_union hdisj MeasurableSet.of_discrete, hP_rect, hP_rect]
    simp only [Set.indicator_univ, hp₁_sum, hp₂_sum, mul_one, ← ENNReal.coe_add]
    norm_cast
    simp only [pY]
    norm_num⟩
  have hindep : AreViewsCondIndep P := by
    intro A B _ _ y
    rw [hP_rect A B y, hP_rect Set.univ Set.univ y, hP_rect A Set.univ y, hP_rect Set.univ B y]
    simp only [Set.indicator_univ, hp₁_sum, hp₂_sum, mul_one, ← ENNReal.coe_mul]
    congr 1
    ring
  have hcount₁ : ℋ₁.Countable := Set.to_countable ℋ₁
  have hcount₂ : ℋ₂.Countable := Set.to_countable ℋ₂
  have hvc₁ : HasVCDimLe (viewOneSubsets ℋ₁) 1 := by
    rw [hasVCDimLe_iff]
    intro S hcard hshat
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    have hfalse_sub : ({false} : Set Bool) ⊆ (S : Set Bool) := by
      rw [hS_univ, Finset.coe_univ]
      exact Set.subset_univ _
    obtain ⟨C, hC, hSC⟩ := hshat hfalse_sub
    obtain ⟨f, hf, rfl⟩ := mem_viewOneSubsets_iff.mp hC
    have hfalse_mem : f false = true :=
      ((Set.mem_inter_iff false _ _).mp (hSC.symm ▸ Set.mem_singleton false)).2
    rcases hf with rfl | rfl <;> simp at hfalse_mem
  have hvc₂ : HasVCDimLe (viewTwoSubsets ℋ₂) 1 := by
    have hsub : viewTwoSubsets ℋ₂ = ({({x : Bool | x = true})} : Set (Set Bool)) := by
      ext S
      simp [ℋ₂]
    rw [hsub]
    exact hasVCDimLe_singleton _ 1
  have herr_id : viewOneError P id = 1 / 8 := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete]
    have hset : {z : Bool × Bool × Bool | id z.1 ≠ z.2.2} =
        (({false} : Set Bool) ×ˢ Set.univ ×ˢ {true}) ∪
          (({true} : Set Bool) ×ˢ Set.univ ×ˢ {false}) := by
      ext z
      cases hz1 : z.1 <;> cases hz2 : z.2.2 <;> simp [hz1, hz2]
    have hdisj : Disjoint (({false} : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {true})
        (({true} : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {false}) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, true_and] at h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
    rw [hset, measureReal_union hdisj MeasurableSet.of_discrete, hP_rect_real, hP_rect_real]
    simp [pY, p₁, p₂]
    norm_num
  have herr_h1 : viewOneError P h₁ = 5 / 12 := by
    rw [viewOneError_eq_measureReal P Measurable.of_discrete]
    have hset : {z : Bool × Bool × Bool | h₁ z.1 ≠ z.2.2} =
        ((Set.univ : Set Bool) ×ˢ Set.univ ×ˢ {true}) := by
      ext z
      cases hz : z.2.2 <;> simp [h₁, hz]
    rw [hset, hP_rect_real]
    simp [pY, p₁, p₂]
    norm_num
  have herr_h2 : viewTwoError P h₂ = 1 / 4 := by
    rw [viewTwoError_eq_measureReal P Measurable.of_discrete]
    have hset : {z : Bool × Bool × Bool | h₂ z.2.1 ≠ z.2.2} =
        ((Set.univ : Set Bool) ×ˢ ({false} : Set Bool) ×ˢ {true}) ∪
          ((Set.univ : Set Bool) ×ˢ ({true} : Set Bool) ×ˢ {false}) := by
      ext z
      cases hz1 : z.2.1 <;> cases hz2 : z.2.2 <;>
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ,
          Set.mem_singleton_iff, true_and, h₂, hz1, hz2] <;>
        decide
    have hdisj : Disjoint ((Set.univ : Set Bool) ×ˢ ({false} : Set Bool) ×ˢ {true})
        ((Set.univ : Set Bool) ×ˢ ({true} : Set Bool) ×ˢ {false}) := by
      rw [Set.disjoint_left]
      intro z h1 h2
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and] at h1 h2
      exact Bool.noConfusion (h1.2.symm.trans h2.2)
    rw [hset, measureReal_union hdisj MeasurableSet.of_discrete, hP_rect_real, hP_rect_real]
    simp [pY, p₁, p₂]
    norm_num
  have hsym : HasSymmetricCondErrorTwo P h₂ η₂ := by
    refine ⟨by norm_num [η₂], by norm_num [η₂], fun y ↦ ?_⟩
    have h1 : {z : Bool × Bool × Bool | h₂ z.2.1 ≠ z.2.2 ∧ z.2.2 = y} =
        ((Set.univ : Set Bool) ×ˢ ({!y} : Set Bool) ×ˢ {y}) := by
      ext z
      cases y <;> cases hz1 : z.2.1 <;> cases hz2 : z.2.2 <;>
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
          true_and, h₂, hz1, hz2] <;>
        decide
    have h2 : {z : Bool × Bool × Bool | z.2.2 = y} =
        ((Set.univ : Set Bool) ×ˢ (Set.univ : Set Bool) ×ˢ {y}) := by
      ext z
      simp
    rw [h1, h2, hP_rect_real, hP_rect_real]
    cases y <;> simp [pY, p₁, p₂, η₂] <;> norm_num
  have hSuff₁ : IsViewOneSufficient P zeroOneLoss ℋ₁ εSuff :=
    isViewOneSufficient_iff.mpr ⟨id, Set.mem_insert id _, Measurable.of_discrete,
      by simpa [viewOneError_def, εSuff] using herr_id.le⟩
  have hSuff_multi : IsMultiViewSufficient P zeroOneLoss ℋ₁ ℋ₂ η₂ :=
    ⟨hSuff₁.mono Subset.rfl (by norm_num [εSuff, η₂]),
      isViewTwoSufficient_iff.mpr ⟨id, Set.mem_singleton id, Measurable.of_discrete,
        by simpa [viewTwoError_def, η₂] using herr_h2.le⟩⟩
  have hnonconst : ∃ S₁ S₂ : Fin 1 → Bool × Bool × Bool, hRetrain 1 S₁ ≠ hRetrain 1 S₂ := by
    let S₁ : Fin 1 → Bool × Bool × Bool := fun _ ↦ (true, true, true)
    let S₂ : Fin 1 → Bool × Bool × Bool := fun _ ↦ (true, false, false)
    refine ⟨S₁, S₂, fun h ↦ ?_⟩
    have hval1 : hRetrain 1 S₁ = id := by
      have he1 : empiricalError S₁ (fun u ↦ id u.1) = 0 := by
        simp [empiricalError_def, empiricalRisk_def, empiricalExpectation_def, S₁]
      have he2 : empiricalError S₁ (fun _ ↦ false) = 1 := by
        simp [empiricalError_def, empiricalRisk_def, empiricalExpectation_def, S₁]
      exact ite_eq_left_iff.mpr fun hnot ↦
        absurd (by rw [he1, he2]; norm_num) hnot
    have hval2 : hRetrain 1 S₂ = fun _ ↦ false := by
      have he1 : empiricalError S₂ (fun u ↦ id u.1) = 1 := by
        simp [empiricalError_def, empiricalRisk_def, empiricalExpectation_def, S₂]
      have he2 : empiricalError S₂ (fun _ ↦ false) = 0 := by
        simp [empiricalError_def, empiricalRisk_def, empiricalExpectation_def, S₂]
      exact ite_eq_right_iff.mpr fun hle ↦ by
        change empiricalError S₂ (fun u ↦ id u.1) ≤ _ at hle
        rw [he1, he2] at hle
        linarith
    have htf := congrFun h true
    rw [hval1, hval2] at htf
    exact Bool.noConfusion htf
  have hhRetrain : ∀ N : ℕ, 1 ≤ N → ∀ S, hRetrain N S ∈ ℋ₁ := fun N _ S ↦ by
    dsimp only [hRetrain]
    split_ifs
    · exact Set.mem_insert id _
    · exact Set.mem_insert_of_mem id (Set.mem_singleton _)
  have hint : ∀ N : ℕ, 1 ≤ N → Integrable (fun S ↦ viewOneError P (hRetrain N S))
      (Measure.pi fun _ : Fin N ↦ mixtureMeasure P h₂ α) := by
    intro N _
    have : IsProbabilityMeasure (mixtureMeasure P h₂ α) :=
      isProbabilityMeasure_mixtureMeasure P Measurable.of_discrete (by norm_num [α])
        (by norm_num [α])
    have hmeas : Measurable (fun S ↦ viewOneError P (hRetrain N S)) := Measurable.of_discrete
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_of_nonneg (viewOneError_nonneg P (hRetrain N S))]
    exact viewOneError_le_one P Measurable.of_discrete
  have herm : ∀ N : ℕ, 1 ≤ N → ∀ S, ∀ h₁' ∈ ℋ₁,
      empiricalError S (fun u ↦ hRetrain N S u.1) ≤ empiricalError S (fun u ↦ h₁' u.1) := by
    intro N _ S h₁' hh₁'
    dsimp only [hRetrain]
    split_ifs with hle
    · rcases hh₁' with rfl | rfl
      · exact le_rfl
      · exact hle
    · rcases hh₁' with rfl | rfl
      · exact (lt_of_not_ge hle).le
      · exact le_rfl
  have himp := exists_N_cotraining_one_step_expected_improvement P hindep hcount₁
    (fun _ _ ↦ Measurable.of_discrete) hvc₁ hSuff₁ Measurable.of_discrete hsym
    (by norm_num [η₂]) (by norm_num [α]) (by norm_num [α]) (by norm_num [εSuff, η₂])
    (by rw [herr_h1]; norm_num [η₂]) hRetrain hhRetrain hint herm
  refine ⟨P, ℋ₁, ℋ₂, h₁, h₂, εSuff, η₂, α, hRetrain, hprob, hindep, hcount₁, hcount₂, hvc₁, hvc₂,
    hSuff₁, hSuff_multi, hsym, by norm_num [α], by norm_num [α], by norm_num [εSuff],
    by norm_num [εSuff, η₂], by rw [herr_h1]; norm_num [η₂], by rw [herr_h1]; norm_num,
    hnonconst, fun N hN ↦ ⟨hhRetrain N hN, hint N hN, herm N hN⟩, himp⟩

end RetrainingWitness

end Papers.arxiv_2510_07509
