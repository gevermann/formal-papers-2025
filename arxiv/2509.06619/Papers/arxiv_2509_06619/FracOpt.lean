module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Competitive Ratio for Deterministic Monopoly Pricing",
   arXiv:2509.06619, https://arxiv.org/abs/2509.06619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06619.TwoThreePoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Optimization for Fractional-Moment Robust Pricing

Formalizes the analytic optimization of the worst-case competitive ratio for `φ(x) = x ^ q`
(`q > 1`) under standard Lean axioms: convexity/differentiability of `x ↦ x ^ q`, the closed-form
threshold `τ₂`, the unbounded two-point partner `α(p)` on `[0, μ)` and its implicit derivative,
the branch functions `g1a, g1b, g2a, g2b` and piecewise `fracCompRatio`, unimodality and unique
local maxima of `g1b` and `g2a`, the four candidates `p̄_l, p̂_l, p̄_h, p̂_h`, and the global
maximizer characterization on `(0, ∞)`.

## Source correspondence

- `Main.tex` (`arXiv:2509.06619`), Section `sec:frac` (equations
  `pr_q`, `inner_solution`, `functions_g`, Lemma `lemma:ulm`, Theorem `th:optimal_price_q`) and
  Appendix `appendix_powermoments` (`eq:z1`, `alpha_moment`, `eq:alphaprime`, `p_max_2`).

## Formalization Notes

- In Theorem `th:optimal_price_q` item (iii), the source writes `\bar{p}_l` instead of `\bar{p}_h`
  and the equation has no solution in `(0, τ₂]` when `s / μ ≤ β^(q-1) / 2`; `fracBarHigh` sets
  `\bar{p}_h = 0` in that regime so `max {\bar{p}_h, \hat{p}_h} = \hat{p}_h` remains exact.
-/

public section

namespace Papers.arxiv_2509_06619

open Set Filter Topology

/-! ### Convexity, Differentiability of `x ↦ x ^ q`, and Closed-Form `τ₂` -/

/-- Strict convexity of `x ↦ x ^ q` on `[0, β]` for `q > 1`. -/
theorem strictConvexOn_rpow_Icc {q β : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ (Icc 0 β) (fun x : ℝ ↦ x ^ q) :=
  (strictConvexOn_rpow hq).subset Icc_subset_Ici_self (convex_Icc 0 β)
/-- Differentiability of `x ↦ x ^ q` on `[0, β]` for `q > 1`. -/
theorem differentiableOn_rpow_Icc {q β : ℝ} (hq : 1 < q) :
    DifferentiableOn ℝ (fun x : ℝ ↦ x ^ q) (Icc 0 β) := fun _ _ ↦
  (Real.hasDerivAt_rpow_const (p := q) (Or.inr hq.le)).differentiableAt.differentiableWithinAt
/-- Continuity of `x ↦ x ^ q` on `[0, β]` for `q > 1`. -/
theorem continuousOn_rpow_Icc {q β : ℝ} (hq : 1 < q) :
    ContinuousOn (fun x : ℝ ↦ x ^ q) (Icc 0 β) := (differentiableOn_rpow_Icc hq).continuousOn
/-- Closed-form upper threshold `τ₂ = (s / μ) ^ (1 / (q - 1))` for `φ(x) = x ^ q`. -/
noncomputable def fracTau2 (μ s q : ℝ) : ℝ := (s / μ) ^ (1 / (q - 1))
lemma fracTau2_def (μ s q : ℝ) : fracTau2 μ s q = (s / μ) ^ (1 / (q - 1)) := by rfl

private lemma rpow_eq_mul_rpow_sub_one {x r : ℝ} (hx : 0 < x) : x ^ r = x * x ^ (r - 1) := by
  conv_lhs => rw [show r = 1 + (r - 1) by ring]
  rw [Real.rpow_add hx, Real.rpow_one]
private lemma rpow_one_div_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) : (x ^ (1 / r)) ^ r = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hr, Real.rpow_one]
private lemma rpow_rpow_one_div {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) : (x ^ r) ^ (1 / r) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hr, Real.rpow_one]
private theorem rpow_hs_hi {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_hi : s < μ * β ^ (q - 1)) : (s - (0 : ℝ) ^ q) / μ < (β ^ q - (0 : ℝ) ^ q) / β := by
  rw [Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero,
    show β ^ q / β = β ^ (q - 1) by rw [Real.rpow_sub (hμ.trans hμβ), Real.rpow_one]]
  exact (div_lt_iff₀ hμ).mpr (mul_comm μ _ ▸ hs_hi)
private theorem fracTau2_gt_mu {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s) :
    μ < fracTau2 μ s q := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [fracTau2_def]; conv_lhs => rw [← rpow_rpow_one_div hμ.le hq1.ne']
  refine Real.rpow_lt_rpow (Real.rpow_nonneg hμ.le _) ?_ (one_div_pos.mpr hq1)
  rw [Real.rpow_sub hμ, Real.rpow_one]; exact div_lt_div_of_pos_right hs_lo hμ

/-- The closed-form threshold `fracTau2 μ s q` lies strictly in `(μ, β)`. -/
theorem fracTau2_mem_Ioo {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) : fracTau2 μ s q ∈ Ioo μ β := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  refine ⟨fracTau2_gt_mu hq hμ hs_lo, ?_⟩
  rw [fracTau2_def]; conv_rhs => rw [← rpow_rpow_one_div (hμ.trans hμβ).le hq1.ne']
  exact Real.rpow_lt_rpow (div_nonneg ((Real.rpow_pos_of_pos hμ q).trans hs_lo).le hμ.le)
    ((div_lt_iff₀ hμ).mpr (mul_comm μ _ ▸ hs_hi)) (one_div_pos.mpr hq1)

private theorem fracTau2_rpow_sub_one {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s) :
    fracTau2 μ s q ^ (q - 1) = s / μ :=
  rpow_one_div_rpow (div_nonneg ((Real.rpow_pos_of_pos hμ q).trans hs_lo).le hμ.le)
    (sub_pos.mpr hq).ne'
private theorem fracTau2_rpow_q {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s) :
    fracTau2 μ s q ^ q = fracTau2 μ s q * (s / μ) := by
  rw [rpow_eq_mul_rpow_sub_one (hμ.trans (fracTau2_gt_mu hq hμ hs_lo)),
    fracTau2_rpow_sub_one hq hμ hs_lo]

/-- The general upper threshold `tauTwo` specializes to `fracTau2` for `φ(x) = x ^ q`. -/
theorem tauTwo_rpow_eq {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    tauTwo μ s β (fun x ↦ x ^ q) = fracTau2 μ s q := by
  have hmem := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hτ_pos : 0 < fracTau2 μ s q := hμ.trans hmem.1
  exact (tauTwo_unique hμ hμβ (strictConvexOn_rpow_Icc hq) (continuousOn_rpow_Icc hq)
    hs_lo (rpow_hs_hi hq hμ hμβ hs_hi) ⟨hτ_pos, hmem.2.le⟩ (by
      rw [Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero,
        fracTau2_rpow_q hq hμ hs_lo, mul_div_cancel_left₀ _ hτ_pos.ne'])).symm

/-! ### Unbounded Two-Point Partner `fracAlpha` on `[0, μ)` and Calculus -/

/-- Unbounded two-point partner `α(p) > μ` solving `(α ^ q - s) / (α - μ) = (s - p ^ q) / (μ - p)`
for `p ∈ [0, μ)`. -/
noncomputable def fracAlpha (μ s q p : ℝ) : ℝ :=
  Classical.epsilon (fun a ↦ μ < a ∧ (a ^ q - s) / (a - μ) = (s - p ^ q) / (μ - p))
lemma fracAlpha_def (μ s q p : ℝ) :
    fracAlpha μ s q p =
      Classical.epsilon (fun a ↦ μ < a ∧ (a ^ q - s) / (a - μ) = (s - p ^ q) / (μ - p)) := by rfl
/-- Closed-form derivative `Φ_L'(p) / Φ_R'(α(p))` of `fracAlpha μ s q` at `p ∈ (0, μ)`. -/
noncomputable def fracAlphaDeriv (μ s q p : ℝ) : ℝ :=
  ((s - p ^ q - q * p ^ (q - 1) * (μ - p)) / (μ - p) ^ 2) /
    ((q * fracAlpha μ s q p ^ (q - 1) * (fracAlpha μ s q p - μ) -
      (fracAlpha μ s q p ^ q - s)) / (fracAlpha μ s q p - μ) ^ 2)
lemma fracAlphaDeriv_def (μ s q p : ℝ) :
    fracAlphaDeriv μ s q p =
      ((s - p ^ q - q * p ^ (q - 1) * (μ - p)) / (μ - p) ^ 2) /
        ((q * fracAlpha μ s q p ^ (q - 1) * (fracAlpha μ s q p - μ) -
          (fracAlpha μ s q p ^ q - s)) / (fracAlpha μ s q p - μ) ^ 2) := by rfl

private theorem rpow_secant_bounds {q x y : ℝ} (hq : 1 < q) (hx : 0 ≤ x) (hxy : x < y) :
    q * x ^ (q - 1) * (y - x) < y ^ q - x ^ q ∧ y ^ q - x ^ q < q * y ^ (q - 1) * (y - x) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq; have hq0 : 0 < q := by linarith
  rcases exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q) (fun t ↦ q * t ^ (q - 1)) hxy
      (Real.continuous_rpow_const (by linarith)).continuousOn
      (fun _ _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq.le)) with ⟨c, hc, hslope⟩
  have h1 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hc.1 hq1) hq0
  have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (hx.trans hc.1.le) hc.2 hq1) hq0
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hxy)] at h1
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hxy)] at h2; exact ⟨h1, h2⟩
private theorem continuousOn_phiLeft_rpow {μ s q : ℝ} (hq : 1 < q) :
    ContinuousOn (phiLeft μ s (fun x ↦ x ^ q)) (Ico 0 μ) :=
  continuousOn_phiLeft le_rfl (continuousOn_rpow_Icc hq)
private theorem continuousOn_phiRight_rpow {μ s q : ℝ} (hq : 1 < q) :
    ContinuousOn (phiRight μ s (fun x ↦ x ^ q)) (Ioi μ) :=
  (((Real.continuous_rpow_const (by linarith)).continuousOn.sub continuousOn_const).div
    (continuousOn_id.sub continuousOn_const) fun _ ha ↦ (sub_pos.mpr ha).ne').congr
    fun a _ ↦ phiRight_def μ s (fun x ↦ x ^ q) a
private theorem hasDerivAt_phiLeft_rpow {μ s q p : ℝ} (hq : 1 < q) (hpμ : p < μ) :
    HasDerivAt (phiLeft μ s (fun x ↦ x ^ q))
      ((s - p ^ q - q * p ^ (q - 1) * (μ - p)) / (μ - p) ^ 2) p := by
  convert ((hasDerivAt_const p s).sub (Real.hasDerivAt_rpow_const (Or.inr hq.le))).div
    ((hasDerivAt_const p μ).sub (hasDerivAt_id p)) (sub_pos.mpr hpμ).ne' using 1
  · ext x; exact phiLeft_def μ s (fun x ↦ x ^ q) x
  · simp only [Pi.sub_apply, id_eq]; ring
private theorem hasDerivAt_phiRight_rpow {μ s q a : ℝ} (hq : 1 < q) (ha : μ < a) :
    HasDerivAt (phiRight μ s (fun x ↦ x ^ q))
      ((q * a ^ (q - 1) * (a - μ) - (a ^ q - s)) / (a - μ) ^ 2) a := by
  convert ((Real.hasDerivAt_rpow_const (Or.inr hq.le)).sub (hasDerivAt_const a s)).div
    ((hasDerivAt_id a).sub (hasDerivAt_const a μ)) (sub_pos.mpr ha).ne' using 1
  · ext x; exact phiRight_def μ s (fun x ↦ x ^ q) x
  · simp only [Pi.sub_apply, id_eq]; ring

section LowBranchNoBeta
variable {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s)
include hq hμ hs_lo

private theorem strictMonoOn_phiLeft_rpow :
    StrictMonoOn (phiLeft μ s (fun x ↦ x ^ q)) (Ico 0 μ) :=
  strictMonoOn_phiLeft hμ (by linarith : μ < μ + 1) (strictConvexOn_rpow_Icc hq) hs_lo
private theorem strictMonoOn_phiRight_rpow :
    StrictMonoOn (phiRight μ s (fun x ↦ x ^ q)) (Ioi μ) := fun _ ha₁ _ _ ha ↦
  strictMonoOn_phiRight hμ (ha₁.trans ha) (strictConvexOn_rpow_Icc hq) hs_lo
    ⟨ha₁, ha.le⟩ ⟨ha₁.trans ha, le_rfl⟩ ha
private theorem phiRight_fracTau2 : phiRight μ s (fun x ↦ x ^ q) (fracTau2 μ s q) = s / μ := by
  rw [phiRight_def, fracTau2_rpow_q hq hμ hs_lo]
  field_simp [(sub_pos.mpr (fracTau2_gt_mu hq hμ hs_lo)).ne', hμ.ne']
private theorem exists_gt_phiRight_rpow (M : ℝ) :
    ∃ A, fracTau2 μ s q ≤ A ∧ M < phiRight μ s (fun x ↦ x ^ q) A := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hs_pos : 0 < s := (Real.rpow_pos_of_pos hμ q).trans hs_lo
  set C : ℝ := max M 0 + s / μ + 1
  set B : ℝ := max (max (fracTau2 μ s q) (μ + 1)) (C ^ (1 / (q - 1)) + 1)
  have hμB : μ < B := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
  have hB_pos : 0 < B := hμ.trans hμB; have hC_pos : 0 < C := by positivity
  have hBq1 : C < B ^ (q - 1) := by
    rw [← rpow_one_div_rpow hC_pos.le hq1.ne']
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _)
      (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hq1
  have hsB : s / B < s / μ := div_lt_div_of_pos_left hs_pos hμ hμB
  have hBq_sub : s < B ^ q := by
    have h1 : s / B < B ^ (q - 1) := hsB.trans (by linarith [le_max_right M 0])
    rw [rpow_eq_mul_rpow_sub_one hB_pos]; linarith [(div_lt_iff₀ hB_pos).mp h1]
  refine ⟨B, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  rw [phiRight_def]
  have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr hBq_sub.le) (sub_pos.mpr hμB)
    (show B - μ ≤ B by linarith)
  rw [rpow_eq_mul_rpow_sub_one hB_pos] at hdiv ⊢
  rw [sub_div, mul_div_cancel_left₀ _ hB_pos.ne'] at hdiv; linarith [le_max_left M 0]
private theorem fracAlpha_spec {p : ℝ} (hp : p ∈ Ico 0 μ) :
    μ < fracAlpha μ s q p ∧
      (fracAlpha μ s q p ^ q - s) / (fracAlpha μ s q p - μ) = (s - p ^ q) / (μ - p) := by
  have hlo : phiRight μ s (fun x ↦ x ^ q) (fracTau2 μ s q) ≤ phiLeft μ s (fun x ↦ x ^ q) p := by
    rw [phiRight_fracTau2 hq hμ hs_lo,
      show s / μ = phiLeft μ s (fun x ↦ x ^ q) 0 by
        rw [phiLeft_def, Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero]]
    exact (strictMonoOn_phiLeft_rpow hq hμ hs_lo).monotoneOn ⟨le_rfl, hμ⟩ hp hp.1
  rcases exists_gt_phiRight_rpow hq hμ hs_lo (phiLeft μ s (fun x ↦ x ^ q) p) with ⟨A, hτA, hA⟩
  have hsub : Icc (fracTau2 μ s q) A ⊆ Ioi μ :=
    fun _ hx ↦ (fracTau2_gt_mu hq hμ hs_lo).trans_le hx.1
  rcases intermediate_value_Icc hτA ((continuousOn_phiRight_rpow hq).mono hsub) ⟨hlo, hA.le⟩
    with ⟨a, ha, ha_eq⟩
  rw [phiRight_def, phiLeft_def] at ha_eq
  exact Classical.epsilon_spec
    (p := fun a ↦ μ < a ∧ (a ^ q - s) / (a - μ) = (s - p ^ q) / (μ - p)) ⟨a, hsub ha, ha_eq⟩

/-- For `p ∈ [0, μ)`, the unbounded two-point partner `fracAlpha μ s q p` exceeds `μ`. -/
theorem fracAlpha_gt_mu {p : ℝ} (hp : p ∈ Ico 0 μ) : μ < fracAlpha μ s q p :=
  (fracAlpha_spec hq hμ hs_lo hp).1
/-- Defining slope equality satisfied by `fracAlpha μ s q p` for `p ∈ [0, μ)`. -/
theorem fracAlpha_phiEq {p : ℝ} (hp : p ∈ Ico 0 μ) :
    (fracAlpha μ s q p ^ q - s) / (fracAlpha μ s q p - μ) = (s - p ^ q) / (μ - p) :=
  (fracAlpha_spec hq hμ hs_lo hp).2
private theorem fracAlpha_phiEq' {p : ℝ} (hp : p ∈ Ico 0 μ) :
    phiRight μ s (fun x ↦ x ^ q) (fracAlpha μ s q p) = phiLeft μ s (fun x ↦ x ^ q) p := by
  rw [phiRight_def, phiLeft_def]; exact fracAlpha_phiEq hq hμ hs_lo hp
/-- Uniqueness of `fracAlpha μ s q p` among all `a > μ` satisfying the slope equation. -/
theorem fracAlpha_unique {p a : ℝ} (hp : p ∈ Ico 0 μ) (ha : μ < a)
    (heq : (a ^ q - s) / (a - μ) = (s - p ^ q) / (μ - p)) : a = fracAlpha μ s q p := by
  have hspec := fracAlpha_spec hq hμ hs_lo hp
  exact (strictMonoOn_phiRight_rpow hq hμ hs_lo).injOn ha hspec.1
    (by rw [phiRight_def, phiRight_def]; exact heq.trans hspec.2.symm)
/-- Endpoint value `fracAlpha μ s q 0 = fracTau2 μ s q`. -/
theorem fracAlpha_zero : fracAlpha μ s q 0 = fracTau2 μ s q := by
  have h1 := phiRight_fracTau2 hq hμ hs_lo; rw [phiRight_def] at h1
  exact (fracAlpha_unique hq hμ hs_lo ⟨le_rfl, hμ⟩ (fracTau2_gt_mu hq hμ hs_lo)
    (by rw [h1, Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero])).symm
/-- `fracAlpha μ s q` is strictly increasing on `[0, μ)`. -/
theorem strictMonoOn_fracAlpha : StrictMonoOn (fracAlpha μ s q) (Ico 0 μ) :=
  fun p₁ hp₁ p₂ hp₂ hp ↦ ((strictMonoOn_phiRight_rpow hq hμ hs_lo).lt_iff_lt
    (fracAlpha_gt_mu hq hμ hs_lo hp₁) (fracAlpha_gt_mu hq hμ hs_lo hp₂)).mp (by
      rw [fracAlpha_phiEq' hq hμ hs_lo hp₁, fracAlpha_phiEq' hq hμ hs_lo hp₂]
      exact strictMonoOn_phiLeft_rpow hq hμ hs_lo hp₁ hp₂ hp)
private theorem fracTau2_le_fracAlpha {p : ℝ} (hp : p ∈ Ico 0 μ) :
    fracTau2 μ s q ≤ fracAlpha μ s q p :=
  fracAlpha_zero hq hμ hs_lo ▸
    (strictMonoOn_fracAlpha hq hμ hs_lo).monotoneOn ⟨le_rfl, hμ⟩ hp hp.1

/-- `fracAlpha μ s q` is continuous on `[0, μ)`. -/
theorem continuousOn_fracAlpha : ContinuousOn (fracAlpha μ s q) (Ico 0 μ) := by
  intro p₀ hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let fL := phiLeft μ s (fun x ↦ x ^ q); let fR := phiRight μ s (fun x ↦ x ^ q)
  have hmonoR := strictMonoOn_phiRight_rpow hq hμ hs_lo
  set α₀ := fracAlpha μ s q p₀; have hα₀ : μ < α₀ := fracAlpha_gt_mu hq hμ hs_lo hp₀
  have hEq₀ : fR α₀ = fL p₀ := fracAlpha_phiEq' hq hμ hs_lo hp₀
  set y₁ : ℝ := max ((μ + α₀) / 2) (α₀ - ε / 2); set y₂ : ℝ := α₀ + ε / 2
  have hy₁_gt : μ < y₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hy₁_lt : y₁ < α₀ := max_lt (by linarith) (by linarith)
  have hy₂_gt : α₀ < y₂ := by dsimp only [y₂]; linarith
  set η : ℝ := min (fL p₀ - fR y₁) (fR y₂ - fL p₀)
  have hη : 0 < η := lt_min (sub_pos.mpr (hEq₀ ▸ hmonoR hy₁_gt hα₀ hy₁_lt))
    (sub_pos.mpr (hEq₀ ▸ hmonoR hα₀ (hα₀.trans hy₂_gt) hy₂_gt))
  rcases Metric.continuousWithinAt_iff.mp (continuousOn_phiLeft_rpow (s := s) hq p₀ hp₀) η hη
    with ⟨δ, hδ, hδ_imp⟩
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  have hL := hδ_imp hp hdist; rw [Real.dist_eq, abs_lt] at hL ⊢
  have hα := fracAlpha_gt_mu hq hμ hs_lo hp; have hEq := fracAlpha_phiEq' hq hμ hs_lo hp
  have hη₁ : η ≤ fL p₀ - fR y₁ := min_le_left _ _
  have hη₂ : η ≤ fR y₂ - fL p₀ := min_le_right _ _; dsimp only [fL, fR] at hη₁ hη₂
  have hlo := (hmonoR.lt_iff_lt hy₁_gt hα).mp (by rw [hEq]; linarith)
  have hhi := (hmonoR.lt_iff_lt hα (hα₀.trans hy₂_gt)).mp (by rw [hEq]; linarith)
  exact ⟨by linarith [le_max_right ((μ + α₀) / 2) (α₀ - ε / 2)],
    by linarith [show y₂ = α₀ + ε / 2 from rfl]⟩

omit hμ in
private theorem tendsto_phiLeft_rpow_atTop :
    Tendsto (phiLeft μ s (fun x ↦ x ^ q)) (𝓝[<] μ) atTop := by
  have hnum : Tendsto (fun p : ℝ ↦ s - p ^ q) (𝓝[<] μ) (𝓝 (s - μ ^ q)) :=
    (tendsto_const_nhds.sub (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds)
  have hden0 : Tendsto (fun p : ℝ ↦ μ - p) (𝓝[<] μ) (𝓝 0) := by
    simpa only [sub_self, id_eq] using
      ((tendsto_const_nhds (x := μ)).sub (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ))).mono_left
        nhdsWithin_le_nhds
  have hden : Tendsto (fun p : ℝ ↦ μ - p) (𝓝[<] μ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hp ↦ sub_pos.mpr hp)
  exact (hnum.pos_mul_atTop (sub_pos.mpr hs_lo) (tendsto_inv_nhdsGT_zero.comp hden)).congr
    fun p ↦ by rw [phiLeft_def, div_eq_mul_inv]; rfl

/-- As `p → μ⁻`, the unbounded two-point partner `fracAlpha μ s q p` diverges to `+∞`. -/
theorem tendsto_fracAlpha_atTop : Tendsto (fracAlpha μ s q) (𝓝[<] μ) atTop := by
  rw [tendsto_atTop]; intro M
  set A : ℝ := max (μ + 1) M; have hA : μ < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  filter_upwards [(tendsto_atTop.mp (tendsto_phiLeft_rpow_atTop hq hs_lo)
      (phiRight μ s (fun x ↦ x ^ q) A + 1)).mono fun _ (hp : _ ≤ _) ↦ (lt_add_one _).trans_le hp,
    Ioo_mem_nhdsLT hμ] with p hp1 hp2
  have hp' : p ∈ Ico 0 μ := ⟨hp2.1.le, hp2.2⟩
  exact (le_max_right _ _).trans (((strictMonoOn_phiRight_rpow hq hμ hs_lo).lt_iff_lt hA
    (fracAlpha_gt_mu hq hμ hs_lo hp')).mp (by rwa [fracAlpha_phiEq' hq hμ hs_lo hp'])).le

/-- Derivative of the unbounded two-point partner `fracAlpha μ s q` at `p ∈ (0, μ)`. -/
theorem hasDerivAt_fracAlpha {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    HasDerivAt (fracAlpha μ s q) (fracAlphaDeriv μ s q p) p := by
  set α : ℝ := fracAlpha μ s q p; have hα : μ < α := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
  have hR'_pos : 0 < (q * α ^ (q - 1) * (α - μ) - (α ^ q - s)) / (α - μ) ^ 2 :=
    div_pos (by linarith [(rpow_secant_bounds hq hμ.le hα).2]) (sq_pos_of_pos (sub_pos.mpr hα))
  have hIoo : ∀ᶠ x in 𝓝[≠] p, x ∈ Ioo 0 μ := nhdsWithin_le_nhds (Ioo_mem_nhds hp.1 hp.2)
  have hinj : ∀ x ∈ Ioo 0 μ, x ≠ p → fracAlpha μ s q x ≠ α := fun x hx hne h ↦
    hne ((strictMonoOn_fracAlpha hq hμ hs_lo).injOn ⟨hx.1.le, hx.2⟩ ⟨hp.1.le, hp.2⟩ h)
  have hα_tend : Tendsto (fracAlpha μ s q) (𝓝[≠] p) (𝓝[≠] α) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuousOn_fracAlpha hq hμ hs_lo).continuousAt (Filter.mem_of_superset
        (Ioo_mem_nhds hp.1 hp.2) fun _ hx ↦ ⟨hx.1.le, hx.2⟩)).tendsto.mono_left
        nhdsWithin_le_nhds)
      (by filter_upwards [hIoo, self_mem_nhdsWithin] with x hx hne; exact hinj x hx hne)
  rw [fracAlphaDeriv_def, hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_phiLeft_rpow (s := s) hq hp.2)).div
    ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_phiRight_rpow (s := s) hq hα)).comp hα_tend)
    hR'_pos.ne').congr' ?_
  filter_upwards [hIoo, self_mem_nhdsWithin] with x hx hne
  have hL_ne : phiLeft μ s (fun x ↦ x ^ q) x ≠ phiLeft μ s (fun x ↦ x ^ q) p := fun h ↦
    hne ((strictMonoOn_phiLeft_rpow hq hμ hs_lo).injOn ⟨hx.1.le, hx.2⟩ ⟨hp.1.le, hp.2⟩ h)
  simp only [Pi.div_apply, Function.comp_apply]
  rw [slope_def_field, slope_def_field, slope_def_field,
    fracAlpha_phiEq' hq hμ hs_lo ⟨hx.1.le, hx.2⟩, fracAlpha_phiEq' hq hμ hs_lo ⟨hp.1.le, hp.2⟩]
  field_simp [sub_ne_zero.mpr hL_ne, sub_ne_zero.mpr hne, sub_ne_zero.mpr (hinj x hx hne)]; rfl

private theorem fracAlpha_moment_identities {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    let α := fracAlpha μ s q p
    (α - p) * (α ^ q * μ - α * s) = (α - μ) * (p * α ^ q - α * p ^ q) ∧
    (α - p) * (s * p - μ * p ^ q) = (μ - p) * (p * α ^ q - α * p ^ q) ∧
    (α ^ q - p ^ q) / (α - p) = (s - p ^ q) / (μ - p) := by
  intro α; have hα : μ < α := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
  have hcross : (α ^ q - s) * (μ - p) = (s - p ^ q) * (α - μ) :=
    (div_eq_div_iff (sub_pos.mpr hα).ne' (sub_pos.mpr hp.2).ne').mp
      (fracAlpha_phiEq hq hμ hs_lo ⟨hp.1.le, hp.2⟩)
  refine ⟨by linear_combination α * hcross, by linear_combination -p * hcross, ?_⟩
  rw [div_eq_div_iff (by linarith [hp.2] : α - p ≠ 0) (sub_pos.mpr hp.2).ne']; linarith
omit hμ hs_lo in
private theorem fracAlpha_cross_pos {p α : ℝ} (hp : 0 < p) (hpα : p < α) :
    0 < p * α ^ q - α * p ^ q := by
  rw [show p * α ^ q - α * p ^ q = p * α * (α ^ (q - 1) - p ^ (q - 1)) by
    rw [rpow_eq_mul_rpow_sub_one (hp.trans hpα), rpow_eq_mul_rpow_sub_one hp]; ring]
  exact mul_pos (mul_pos hp (hp.trans hpα))
    (sub_pos.mpr (Real.rpow_lt_rpow hp.le hpα (sub_pos.mpr hq)))
private theorem fracAlpha_deriv_aux {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    let α := fracAlpha μ s q p
    0 < s * p - μ * p ^ q ∧ 0 < q * α ^ (q - 1) * (α - p) - (α ^ q - p ^ q) := by
  intro α; have hα : μ < α := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
  have hcross := fracAlpha_cross_pos hq hp.1 (hp.2.trans hα)
  rcases fracAlpha_moment_identities hq hμ hs_lo hp with ⟨_, hM2, _⟩
  exact ⟨by nlinarith [sub_pos.mpr hp.2],
    by linarith [(rpow_secant_bounds hq hp.1.le (hp.2.trans hα)).2]⟩

/-- Equivalent implicit-differentiation form of `fracAlphaDeriv μ s q p` on `(0, μ)`. -/
theorem fracAlphaDeriv_eq {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    let α := fracAlpha μ s q p
    fracAlphaDeriv μ s q p =
      ((q * p ^ (q - 1) * (p - α) - p ^ q + α ^ q) * (α ^ q * μ - α * s)) /
        ((q * α ^ (q - 1) * (p - α) + α ^ q - p ^ q) * (p ^ q * μ - p * s)) := by
  intro α; have hα : μ < α := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
  have hαμ : 0 < α - μ := sub_pos.mpr hα; have hμp : 0 < μ - p := sub_pos.mpr hp.2
  have hαp : 0 < α - p := by linarith
  rcases fracAlpha_moment_identities hq hμ hs_lo hp with ⟨hM1, hM2, hsec⟩
  rcases fracAlpha_deriv_aux hq hμ hs_lo hp with ⟨hsp, hF4⟩
  have hL : (s - p ^ q - q * p ^ (q - 1) * (μ - p)) / (μ - p) ^ 2 =
      ((α ^ q - p ^ q) - q * p ^ (q - 1) * (α - p)) / ((α - p) * (μ - p)) := by
    rw [show s - p ^ q = (α ^ q - p ^ q) / (α - p) * (μ - p) by
      rw [hsec, div_mul_cancel₀ _ hμp.ne']]; field_simp [hμp.ne', hαp.ne']
  have hR : (q * α ^ (q - 1) * (α - μ) - (α ^ q - s)) / (α - μ) ^ 2 =
      (q * α ^ (q - 1) * (α - p) - (α ^ q - p ^ q)) / ((α - p) * (α - μ)) := by
    rw [show α ^ q - s = (α ^ q - p ^ q) / (α - p) * (α - μ) by
      rw [hsec, ← fracAlpha_phiEq hq hμ hs_lo ⟨hp.1.le, hp.2⟩, div_mul_cancel₀ _ hαμ.ne']]
    field_simp [hαμ.ne', hαp.ne']
  rw [fracAlphaDeriv_def, hL, hR, div_eq_div_iff (div_pos hF4 (mul_pos hαp hαμ)).ne'
    (mul_ne_zero (by linarith) (by linarith))]
  have hratio : (α - μ) * (s * p - μ * p ^ q) = (μ - p) * (α ^ q * μ - α * s) := by nlinarith
  field_simp [hαp.ne', hμp.ne', hαμ.ne']
  linear_combination ((α ^ q - p ^ q) - q * p ^ (q - 1) * (α - p)) *
    (q * α ^ (q - 1) * (α - p) - (α ^ q - p ^ q)) * hratio

end LowBranchNoBeta

/-- Agreement of `fracAlpha` with the bounded two-point partner `alphaParam` on `[0, τ₁]`. -/
theorem fracAlpha_eq_alphaParam {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
    (hp : p ∈ Icc 0 (tauOne μ s β (fun x ↦ x ^ q))) :
    fracAlpha μ s q p = alphaParam μ s β (fun x ↦ x ^ q) p := by
  have hshi := rpow_hs_hi hq hμ hμβ hs_hi
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo hshi
  have hτ₂ := tauTwo_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo hshi
  have hmem := alphaParam_mem_low hμ hμβ (strictConvexOn_rpow_Icc hq) (continuousOn_rpow_Icc hq)
    hs_lo hshi hp
  have heq := phiRight_alphaParam_low hμ hμβ (strictConvexOn_rpow_Icc hq)
    (continuousOn_rpow_Icc hq) hs_lo hshi hp
  rw [phiRight_def, phiLeft_def] at heq
  exact (fracAlpha_unique hq hμ hs_lo ⟨hp.1, hp.2.trans_lt hτ₁.2⟩
    (hτ₂.1.trans_le hmem.1) heq).symm

/-! ### Branch Functions `g1a`, `g1b`, `g2a`, `g2b` and Piecewise `fracCompRatio` -/

/-- Lower-branch first competitive-ratio component `g_{1a}(p) = (μ - p) / (α(p) - p)`. -/
noncomputable def fracG1a (μ s q p : ℝ) : ℝ := (μ - p) / (fracAlpha μ s q p - p)
lemma fracG1a_def (μ s q p : ℝ) : fracG1a μ s q p = (μ - p) / (fracAlpha μ s q p - p) := by rfl
/-- Lower-branch second competitive-ratio component `g_{1b}(p) = p / α(p)`. -/
noncomputable def fracG1b (μ s q p : ℝ) : ℝ := p / fracAlpha μ s q p
lemma fracG1b_def (μ s q p : ℝ) : fracG1b μ s q p = p / fracAlpha μ s q p := by rfl
/-- Upper-branch first component `(p s - μ p^q) / (μ (β^q - p^q) - s (β - p))`. -/
noncomputable def fracG2a (μ s β q p : ℝ) : ℝ :=
  (p * s - μ * p ^ q) / (μ * (β ^ q - p ^ q) - s * (β - p))
lemma fracG2a_def (μ s β q p : ℝ) :
    fracG2a μ s β q p = (p * s - μ * p ^ q) / (μ * (β ^ q - p ^ q) - s * (β - p)) := by rfl
/-- Upper-branch second competitive-ratio component `g_{2b}(p) = p / β`. -/
noncomputable def fracG2b (β p : ℝ) : ℝ := p / β
lemma fracG2b_def (β p : ℝ) : fracG2b β p = p / β := by rfl
/-- Piecewise worst-case competitive ratio for the fractional-moment ambiguity set `φ(x)=x^q`. -/
noncomputable def fracCompRatio (μ s β q p : ℝ) : ℝ :=
  if p ≤ 0 then 0
  else if p ≤ tauOne μ s β (fun x ↦ x ^ q) then min (fracG1a μ s q p) (fracG1b μ s q p)
  else if p ≤ fracTau2 μ s q then min (fracG2a μ s β q p) (fracG2b β p) else 0
lemma fracCompRatio_def (μ s β q p : ℝ) :
    fracCompRatio μ s β q p = if p ≤ 0 then 0
      else if p ≤ tauOne μ s β (fun x ↦ x ^ q) then min (fracG1a μ s q p) (fracG1b μ s q p)
      else if p ≤ fracTau2 μ s q then min (fracG2a μ s β q p) (fracG2b β p) else 0 := by rfl

private theorem fracG2a_denom_pos {μ s β q p : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_hi : s < μ * β ^ (q - 1)) (hp : p ∈ Ico 0 β) : 0 < μ * (β ^ q - p ^ q) - s * (β - p) := by
  have hβ : 0 < β := hμ.trans hμβ; have h0 : (0 : ℝ) ^ q = 0 := Real.zero_rpow (by linarith)
  have hβq : β ^ q / β = β ^ (q - 1) := by rw [Real.rpow_sub hβ, Real.rpow_one]
  have hslope : β ^ (q - 1) ≤ (β ^ q - p ^ q) / (β - p) := hp.1.eq_or_lt.elim
    (fun h ↦ by rw [← h, h0, sub_zero, sub_zero, hβq]) fun hp0 ↦ by
      have hsec := (strictConvexOn_rpow_Icc hq).secant_strict_mono_aux3
        ⟨le_rfl, hβ.le⟩ ⟨hβ.le, le_rfl⟩ hp0 hp.2
      rw [h0, sub_zero, sub_zero, hβq] at hsec; exact hsec.le
  have hlt := ((div_lt_iff₀ hμ).mpr (mul_comm μ _ ▸ hs_hi)).trans_le hslope
  rw [div_lt_div_iff₀ hμ (sub_pos.mpr hp.2)] at hlt; linarith
private theorem fracAlpha_tauOne {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    fracAlpha μ s q (tauOne μ s β (fun x ↦ x ^ q)) = β := by
  have hshi := rpow_hs_hi hq hμ hμβ hs_hi
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo hshi
  rw [fracAlpha_eq_alphaParam hq hμ hμβ hs_lo hs_hi ⟨hτ₁.1.le, le_rfl⟩,
    alphaParam_tauOne hμ hμβ (strictConvexOn_rpow_Icc hq) (continuousOn_rpow_Icc hq) hs_lo hshi]

/-- Continuity matching `g_{1a}(τ₁) = g_{2a}(τ₁)` at the regime boundary `τ₁`. -/
theorem fracG1a_tauOne_eq_fracG2a {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    fracG1a μ s q (tauOne μ s β (fun x ↦ x ^ q)) =
      fracG2a μ s β q (tauOne μ s β (fun x ↦ x ^ q)) := by
  set τ₁ := tauOne μ s β (fun x ↦ x ^ q)
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  have hατ₁ := fracAlpha_tauOne hq hμ hμβ hs_lo hs_hi
  have hden := fracG2a_denom_pos hq hμ hμβ hs_hi ⟨hτ₁.1.le, hτ₁.2.trans hμβ⟩
  have hphi := fracAlpha_phiEq hq hμ hs_lo ⟨hτ₁.1.le, hτ₁.2⟩; rw [hατ₁] at hphi
  have hcross : (β ^ q - s) * (μ - τ₁) = (s - τ₁ ^ q) * (β - μ) :=
    (div_eq_div_iff (sub_pos.mpr hμβ).ne' (sub_pos.mpr hτ₁.2).ne').mp hphi
  rw [fracG1a_def, fracG2a_def, hατ₁, div_eq_div_iff (sub_pos.mpr (hτ₁.2.trans hμβ)).ne' hden.ne']
  linear_combination μ * hcross
/-- Continuity matching `g_{1b}(τ₁) = g_{2b}(τ₁)` at the regime boundary `τ₁`. -/
theorem fracG1b_tauOne_eq_fracG2b {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
    (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1)) :
    fracG1b μ s q (tauOne μ s β (fun x ↦ x ^ q)) = fracG2b β (tauOne μ s β (fun x ↦ x ^ q)) := by
  rw [fracG1b_def, fracG2b_def, fracAlpha_tauOne hq hμ hμβ hs_lo hs_hi]
/-- `g_{1a}` is strictly decreasing on `[0, μ)`. -/
theorem strictAntiOn_fracG1a {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s) :
    StrictAntiOn (fracG1a μ s q) (Ico 0 μ) := fun p₁ hp₁ p₂ hp₂ hp ↦ by
  have hα₁ := fracAlpha_gt_mu hq hμ hs_lo hp₁; have hα₂ := fracAlpha_gt_mu hq hμ hs_lo hp₂
  have hαlt := strictMonoOn_fracAlpha hq hμ hs_lo hp₁ hp₂ hp
  rw [fracG1a_def, fracG1a_def, div_lt_div_iff₀ (by linarith [hp₂.2]) (by linarith [hp₁.2])]
  linarith [mul_lt_mul' (by linarith : μ - p₂ ≤ μ - p₁)
    (by linarith : fracAlpha μ s q p₁ - μ < fracAlpha μ s q p₂ - μ) (by linarith)
    (by linarith [hp₁.2])]

/-! ### Unimodality and Unique Local Maxima of `g1b` and `g2a` -/

/-- Lower-branch stationary candidate `p̂_l ∈ (0, μ)` solving `(α^q - p^q)/(α - p) = q s / μ`. -/
noncomputable def fracHatLow (μ s q : ℝ) : ℝ :=
  Classical.epsilon (fun p ↦ p ∈ Ioo 0 μ ∧
    (fracAlpha μ s q p ^ q - p ^ q) / (fracAlpha μ s q p - p) = q * s / μ)
lemma fracHatLow_def (μ s q : ℝ) :
    fracHatLow μ s q = Classical.epsilon (fun p ↦ p ∈ Ioo 0 μ ∧
      (fracAlpha μ s q p ^ q - p ^ q) / (fracAlpha μ s q p - p) = q * s / μ) := by rfl
/-- Upper-branch stationary candidate `p̂_h = (s / (q μ)) ^ (1 / (q - 1))`. -/
noncomputable def fracHatHigh (μ s q : ℝ) : ℝ := (s / (q * μ)) ^ (1 / (q - 1))
lemma fracHatHigh_def (μ s q : ℝ) : fracHatHigh μ s q = (s / (q * μ)) ^ (1 / (q - 1)) := by rfl
private theorem isLocalMaxOn_iff_of_unimodal {f : ℝ → ℝ} {S : Set ℝ} {m : ℝ}
    (hS : OrdConnected S) (hm : m ∈ S)
    (hinc : StrictMonoOn f (S ∩ Iic m)) (hdec : StrictAntiOn f (S ∩ Ici m)) :
    IsMaxOn f S m ∧ ∀ x ∈ S, IsLocalMaxOn f S x ↔ x = m := by
  have hmax : IsMaxOn f S m := fun x hx ↦ (lt_trichotomy x m).elim
    (fun h ↦ (hinc ⟨hx, h.le⟩ ⟨hm, le_rfl⟩ h).le)
    (fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hdec ⟨hm, le_rfl⟩ ⟨hx, h.le⟩ h).le)
  refine ⟨hmax, fun x hx ↦ ⟨fun hloc ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hmax.isLocalMaxOn⟩⟩
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  rcases hloc with ⟨ε, hε, hle⟩; rcases lt_or_gt_of_ne hne with hlt | hgt
  · set y : ℝ := min m (x + ε / 2); have hxy : x < y := lt_min hlt (by linarith)
    have hyS : y ∈ S := hS.out hx hm ⟨hxy.le, min_le_left _ _⟩
    exact not_lt_of_ge (hle (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]; linarith [min_le_right m (x + ε / 2)]) hyS)
      (hinc ⟨hx, hlt.le⟩ ⟨hyS, min_le_left _ _⟩ hxy)
  · set y : ℝ := max m (x - ε / 2); have hyx : y < x := max_lt hgt (by linarith)
    have hyS : y ∈ S := hS.out hm hx ⟨le_max_left _ _, hyx.le⟩
    exact not_lt_of_ge (hle (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)]; linarith [le_max_right m (x - ε / 2)]) hyS)
      (hdec ⟨hyS, le_max_left _ _⟩ ⟨hx, hgt.le⟩ hyx)

section LowBranchOpt
variable {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s)
include hq hμ hs_lo
/-- Exact factored derivative of `g_{1b}(p) = p / α(p)` on `(0, μ)`, whose sign matches
`q s (α(p) - p) - μ (α(p)^q - p^q)`. -/
theorem hasDerivAt_fracG1b {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    let α := fracAlpha μ s q p
    HasDerivAt (fracG1b μ s q)
      (((p * α ^ q - α * p ^ q) * (q * s * (α - p) - μ * (α ^ q - p ^ q))) /
        (α ^ 2 * (s * p - μ * p ^ q) * (q * α ^ (q - 1) * (α - p) - (α ^ q - p ^ q)))) p := by
  intro α; have hα_pos : 0 < α := hμ.trans (fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩)
  rcases fracAlpha_deriv_aux hq hμ hs_lo hp with ⟨hsp, hF4⟩
  convert (hasDerivAt_id p).div (hasDerivAt_fracAlpha hq hμ hs_lo hp) hα_pos.ne' using 1
  · ext x; exact (fracG1b_def μ s q x).symm
  · simp only [id_eq, one_mul]; rw [fracAlphaDeriv_eq hq hμ hs_lo hp]
    set N := (q * p ^ (q - 1) * (p - α) - p ^ q + α ^ q) * (α ^ q * μ - α * s)
    set D := (q * α ^ (q - 1) * (p - α) + α ^ q - p ^ q) * (p ^ q * μ - p * s)
    have hD_eq : D = (s * p - μ * p ^ q) * (q * α ^ (q - 1) * (α - p) - (α ^ q - p ^ q)) := by
      dsimp only [D]; ring
    have hnum : α * D - p * N =
        (p * α ^ q - α * p ^ q) * (q * s * (α - p) - μ * (α ^ q - p ^ q)) := by
      dsimp only [N, D]
      rw [rpow_eq_mul_rpow_sub_one (r := q) hα_pos, rpow_eq_mul_rpow_sub_one (r := q) hp.1]; ring
    rw [show (α - p * (N / D)) / α ^ 2 = (α * D - p * N) / (α ^ 2 * D) by
      field_simp [hα_pos.ne', (hD_eq ▸ mul_pos hsp hF4).ne'], hnum, hD_eq, ← mul_assoc]
private theorem fracSecant_eq_phiLeft {p : ℝ} (hp : p ∈ Ico 0 μ) :
    (fracAlpha μ s q p ^ q - p ^ q) / (fracAlpha μ s q p - p) =
      phiLeft μ s (fun x ↦ x ^ q) p := by
  have hα := fracAlpha_gt_mu hq hμ hs_lo hp; have hμp : 0 < μ - p := sub_pos.mpr hp.2
  have hcross : (fracAlpha μ s q p ^ q - s) * (μ - p) = (s - p ^ q) * (fracAlpha μ s q p - μ) :=
    (div_eq_div_iff (sub_pos.mpr hα).ne' hμp.ne').mp (fracAlpha_phiEq hq hμ hs_lo hp)
  rw [phiLeft_def, div_eq_div_iff (by linarith : fracAlpha μ s q p - p ≠ 0) hμp.ne']; linarith
/-- The secant slope `p ↦ (α(p)^q - p^q) / (α(p) - p)` is strictly increasing on `[0, μ)`. -/
theorem strictMonoOn_fracSecant :
    StrictMonoOn (fun p ↦ (fracAlpha μ s q p ^ q - p ^ q) / (fracAlpha μ s q p - p))
      (Ico 0 μ) := fun p₁ hp₁ p₂ hp₂ hp ↦ by
  dsimp only; rw [fracSecant_eq_phiLeft hq hμ hs_lo hp₁, fracSecant_eq_phiLeft hq hμ hs_lo hp₂]
  exact strictMonoOn_phiLeft_rpow hq hμ hs_lo hp₁ hp₂ hp
private theorem fracHatLow_spec :
    fracHatLow μ s q ∈ Ioo 0 μ ∧
      (fracAlpha μ s q (fracHatLow μ s q) ^ q - fracHatLow μ s q ^ q) /
        (fracAlpha μ s q (fracHatLow μ s q) - fracHatLow μ s q) = q * s / μ := by
  have hs_pos : 0 < s := (Real.rpow_pos_of_pos hμ q).trans hs_lo
  have h0 : phiLeft μ s (fun x ↦ x ^ q) 0 < q * s / μ := by
    rw [phiLeft_def, Real.zero_rpow (by linarith : q ≠ 0), sub_zero, sub_zero]
    exact div_lt_div_of_pos_right (by nlinarith) hμ
  rcases ((Filter.eventually_of_mem (Ioo_mem_nhdsLT hμ) fun _ h ↦ h).and
      ((tendsto_atTop.mp (tendsto_phiLeft_rpow_atTop hq hs_lo) (q * s / μ + 1)).mono
        fun _ (h : _ ≤ _) ↦ (lt_add_one _).trans_le h)).exists with ⟨p₁, hp₁, hp₁_gt⟩
  rcases intermediate_value_Icc hp₁.1.le
      ((continuousOn_phiLeft_rpow hq).mono fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hp₁.2⟩)
      ⟨h0.le, hp₁_gt.le⟩ with ⟨p, hp, hpeq⟩
  have hp_mem : p ∈ Ioo 0 μ :=
    ⟨lt_of_le_of_ne hp.1 fun h ↦ by subst h; linarith, hp.2.trans_lt hp₁.2⟩
  exact Classical.epsilon_spec
    (p := fun x ↦ x ∈ Ioo 0 μ ∧ (fracAlpha μ s q x ^ q - x ^ q) / (fracAlpha μ s q x - x) =
      q * s / μ)
    ⟨p, hp_mem, (fracSecant_eq_phiLeft hq hμ hs_lo ⟨hp_mem.1.le, hp_mem.2⟩).trans hpeq⟩
/-- The lower stationary candidate `fracHatLow μ s q` lies in `(0, μ)`. -/
theorem fracHatLow_mem_Ioo : fracHatLow μ s q ∈ Ioo 0 μ := (fracHatLow_spec hq hμ hs_lo).1
/-- Stationary secant equation satisfied by `fracHatLow μ s q`. -/
theorem fracHatLow_eq :
    (fracAlpha μ s q (fracHatLow μ s q) ^ q - fracHatLow μ s q ^ q) /
      (fracAlpha μ s q (fracHatLow μ s q) - fracHatLow μ s q) = q * s / μ :=
  (fracHatLow_spec hq hμ hs_lo).2
/-- Uniqueness of `fracHatLow μ s q` in `(0, μ)`. -/
theorem fracHatLow_unique {p : ℝ} (hp : p ∈ Ioo 0 μ)
    (heq : (fracAlpha μ s q p ^ q - p ^ q) / (fracAlpha μ s q p - p) = q * s / μ) :
    p = fracHatLow μ s q :=
  (strictMonoOn_fracSecant hq hμ hs_lo).injOn ⟨hp.1.le, hp.2⟩
    ⟨(fracHatLow_mem_Ioo hq hμ hs_lo).1.le, (fracHatLow_mem_Ioo hq hμ hs_lo).2⟩
    (heq.trans (fracHatLow_eq hq hμ hs_lo).symm)
private theorem continuousOn_fracG1b : ContinuousOn (fracG1b μ s q) (Ico 0 μ) :=
  continuousOn_id.div (continuousOn_fracAlpha hq hμ hs_lo)
    fun _ hp ↦ (hμ.trans (fracAlpha_gt_mu hq hμ hs_lo hp)).ne'
/-- Unimodality of `g_{1b}` on `(0, μ)`: strictly increasing on `(0, p̂_l]` and strictly
decreasing on `[p̂_l, μ)`. -/
theorem fracG1b_unimodal :
    StrictMonoOn (fracG1b μ s q) (Ioc 0 (fracHatLow μ s q)) ∧
      StrictAntiOn (fracG1b μ s q) (Ico (fracHatLow μ s q) μ) := by
  have hhat := fracHatLow_spec hq hμ hs_lo; have hcont := continuousOn_fracG1b hq hμ hs_lo
  have hsec_mono := strictMonoOn_fracSecant hq hμ hs_lo
  have hsign : ∀ p ∈ Ioo 0 μ, (p < fracHatLow μ s q → 0 < deriv (fracG1b μ s q) p) ∧
      (fracHatLow μ s q < p → deriv (fracG1b μ s q) p < 0) := fun p hp ↦ by
    set α := fracAlpha μ s q p; have hα := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
    have hα_pos : 0 < α := hμ.trans hα; have hαp : 0 < α - p := by linarith [hp.2]
    have hcross := fracAlpha_cross_pos hq hp.1 (hp.2.trans hα)
    rcases fracAlpha_deriv_aux hq hμ hs_lo hp with ⟨hsp, hF4⟩
    have hden_pos : 0 < α ^ 2 * (s * p - μ * p ^ q) *
        (q * α ^ (q - 1) * (α - p) - (α ^ q - p ^ q)) := by positivity
    rw [(hasDerivAt_fracG1b hq hμ hs_lo hp).deriv]; constructor <;> intro hcmp
    · have hsec := hsec_mono ⟨hp.1.le, hp.2⟩ ⟨hhat.1.1.le, hhat.1.2⟩ hcmp
      dsimp only at hsec; rw [hhat.2, div_lt_div_iff₀ hαp hμ] at hsec
      exact div_pos (mul_pos hcross (by linarith)) hden_pos
    · have hsec := hsec_mono ⟨hhat.1.1.le, hhat.1.2⟩ ⟨hp.1.le, hp.2⟩ hcmp
      dsimp only at hsec; rw [hhat.2, div_lt_div_iff₀ hμ hαp] at hsec
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hcross (by linarith)) hden_pos
  exact ⟨strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
      (hcont.mono fun _ hx ↦ ⟨hx.1.le, hx.2.trans_lt hhat.1.2⟩)
      (by rw [interior_Ioc]; exact fun p hp ↦ (hsign p ⟨hp.1, hp.2.trans hhat.1.2⟩).1 hp.2),
    strictAntiOn_of_deriv_neg (convex_Ico _ μ)
      (hcont.mono fun _ hx ↦ ⟨hhat.1.1.le.trans hx.1, hx.2⟩)
      (by rw [interior_Ico]; exact fun p hp ↦ (hsign p ⟨hhat.1.1.trans hp.1, hp.2⟩).2 hp.1)⟩
/-- The upper stationary candidate `fracHatHigh μ s q` lies in `(0, τ₂)`. -/
theorem fracHatHigh_mem_Ioo : fracHatHigh μ s q ∈ Ioo 0 (fracTau2 μ s q) := by
  have hs_pos : 0 < s := (Real.rpow_pos_of_pos hμ q).trans hs_lo
  have hpos : 0 < s / (q * μ) := div_pos hs_pos (mul_pos (by linarith) hμ)
  rw [fracHatHigh_def, fracTau2_def]
  refine ⟨Real.rpow_pos_of_pos hpos _,
    Real.rpow_lt_rpow hpos.le ?_ (one_div_pos.mpr (sub_pos.mpr hq))⟩
  rw [div_lt_div_iff₀ (mul_pos (by linarith) hμ) hμ]; nlinarith [mul_pos hs_pos hμ]

end LowBranchOpt

section UpperBranchOpt
variable {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
  (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
include hq hμ hμβ hs_lo hs_hi
/-- On `(0, τ₁]`, `g_{1b}` has a unique local (and global) maximizer at `min p̂_l τ₁`. -/
theorem fracG1b_unique_local_max :
    let τ₁ := tauOne μ s β (fun x ↦ x ^ q)
    IsMaxOn (fracG1b μ s q) (Ioc 0 τ₁) (min (fracHatLow μ s q) τ₁) ∧
      ∀ x ∈ Ioc 0 τ₁, IsLocalMaxOn (fracG1b μ s q) (Ioc 0 τ₁) x ↔
        x = min (fracHatLow μ s q) τ₁ := by
  intro τ₁
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  have huni := fracG1b_unimodal hq hμ hs_lo
  refine isLocalMaxOn_iff_of_unimodal ordConnected_Ioc
    ⟨lt_min (fracHatLow_mem_Ioo hq hμ hs_lo).1 hτ₁.1, min_le_right _ _⟩
    (huni.1.mono fun _ hx ↦ ⟨hx.1.1, hx.2.trans (min_le_left _ _)⟩) fun x hx y hy hxy ↦ ?_
  have hx_ge : fracHatLow μ s q ≤ x :=
    (le_total (fracHatLow μ s q) τ₁).elim (fun h ↦ by simpa [min_eq_left h] using hx.2)
      (fun h ↦ by linarith [show τ₁ ≤ x by simpa [min_eq_right h] using hx.2, hy.1.2])
  exact huni.2 ⟨hx_ge, hx.1.2.trans_lt hτ₁.2⟩ ⟨hx_ge.trans hxy.le, hy.1.2.trans_lt hτ₁.2⟩ hxy
/-- Exact derivative of `g_{2a}` on `(0, τ₂)`, whose sign matches `s p - q μ p^q`. -/
theorem hasDerivAt_fracG2a {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    HasDerivAt (fracG2a μ s β q)
      (((β ^ q * μ - β * s) * (s * p - q * μ * p ^ q)) /
        (p * (μ * (β ^ q - p ^ q) - s * (β - p)) ^ 2)) p := by
  have hden := fracG2a_denom_pos hq hμ hμβ hs_hi
    ⟨hp.1.le, hp.2.trans (fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi).2⟩
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * p ^ (q - 1)) p :=
    Real.hasDerivAt_rpow_const (Or.inr hq.le)
  convert (((hasDerivAt_id p).mul_const s).sub (hpow.const_mul μ)).div
    ((((hasDerivAt_const p (β ^ q)).sub hpow).const_mul μ).sub
      (((hasDerivAt_const p β).sub (hasDerivAt_id p)).const_mul s)) hden.ne' using 1
  · ext x; exact (fracG2a_def μ s β q x).symm
  · simp only [Pi.sub_apply, id_eq]
    rw [div_eq_div_iff (mul_ne_zero hp.1.ne' (pow_ne_zero 2 hden.ne')) (pow_ne_zero 2 hden.ne'),
      rpow_eq_mul_rpow_sub_one (r := q) hp.1]; ring
private theorem continuousOn_fracG2a :
    ContinuousOn (fracG2a μ s β q) (Icc 0 (fracTau2 μ s q)) := by
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ q) (Icc 0 (fracTau2 μ s q)) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  exact ((continuousOn_id.mul continuousOn_const).sub (continuousOn_const.mul hpow)).div
    ((continuousOn_const.mul (continuousOn_const.sub hpow)).sub
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    fun _ hp ↦ (fracG2a_denom_pos hq hμ hμβ hs_hi ⟨hp.1, hp.2.trans_lt hτ₂.2⟩).ne'
/-- Unimodality of `g_{2a}` on `(0, τ₂]`: strictly increasing on `(0, p̂_h]` and strictly
decreasing on `[p̂_h, τ₂]`. -/
theorem fracG2a_unimodal :
    StrictMonoOn (fracG2a μ s β q) (Ioc 0 (fracHatHigh μ s q)) ∧
      StrictAntiOn (fracG2a μ s β q) (Icc (fracHatHigh μ s q) (fracTau2 μ s q)) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hs_pos : 0 < s := (Real.rpow_pos_of_pos hμ q).trans hs_lo
  have hhat := fracHatHigh_mem_Ioo hq hμ hs_lo; have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hcont := continuousOn_fracG2a hq hμ hμβ hs_lo hs_hi
  have hC : 0 < β ^ q * μ - β * s := by rw [rpow_eq_mul_rpow_sub_one (hμ.trans hμβ)]; nlinarith
  have hhat_pow : fracHatHigh μ s q ^ (q - 1) = s / (q * μ) :=
    rpow_one_div_rpow (div_nonneg hs_pos.le (mul_nonneg (by linarith) hμ.le)) hq1.ne'
  have hsign : ∀ p ∈ Ioo 0 (fracTau2 μ s q),
      (p < fracHatHigh μ s q → 0 < deriv (fracG2a μ s β q) p) ∧
        (fracHatHigh μ s q < p → deriv (fracG2a μ s β q) p < 0) := fun p hp ↦ by
    have hpos := mul_pos hp.1
      (sq_pos_of_pos (fracG2a_denom_pos hq hμ hμβ hs_hi ⟨hp.1.le, hp.2.trans hτ₂.2⟩))
    have hpq := rpow_eq_mul_rpow_sub_one (r := q) hp.1
    rw [(hasDerivAt_fracG2a hq hμ hμβ hs_lo hs_hi hp).deriv]; constructor <;> intro hcmp
    · have := (lt_div_iff₀ (mul_pos (by linarith) hμ)).mp
        (hhat_pow ▸ Real.rpow_lt_rpow hp.1.le hcmp hq1)
      exact div_pos (mul_pos hC (by rw [hpq]; nlinarith [hp.1])) hpos
    · have := (div_lt_iff₀ (mul_pos (by linarith) hμ)).mp
        (hhat_pow ▸ Real.rpow_lt_rpow hhat.1.le hcmp hq1)
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hC (by rw [hpq]; nlinarith [hp.1])) hpos
  exact ⟨strictMonoOn_of_deriv_pos (convex_Ioc 0 _)
      (hcont.mono fun _ hx ↦ ⟨hx.1.le, hx.2.trans hhat.2.le⟩)
      (by rw [interior_Ioc]; exact fun p hp ↦ (hsign p ⟨hp.1, hp.2.trans hhat.2⟩).1 hp.2),
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hcont.mono fun _ hx ↦ ⟨hhat.1.le.trans hx.1, hx.2⟩)
      (by rw [interior_Icc]; exact fun p hp ↦ (hsign p ⟨hhat.1.trans hp.1, hp.2⟩).2 hp.1)⟩
/-- On `[τ₁, τ₂]`, `g_{2a}` has a unique local (and global) maximizer at `max τ₁ p̂_h`. -/
theorem fracG2a_unique_local_max :
    let τ₁ := tauOne μ s β (fun x ↦ x ^ q)
    IsMaxOn (fracG2a μ s β q) (Icc τ₁ (fracTau2 μ s q)) (max τ₁ (fracHatHigh μ s q)) ∧
      ∀ x ∈ Icc τ₁ (fracTau2 μ s q), IsLocalMaxOn (fracG2a μ s β q) (Icc τ₁ (fracTau2 μ s q)) x ↔
        x = max τ₁ (fracHatHigh μ s q) := by
  intro τ₁
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  have huni := fracG2a_unimodal hq hμ hμβ hs_lo hs_hi
  refine isLocalMaxOn_iff_of_unimodal ordConnected_Icc
    ⟨le_max_left _ _, max_le (hτ₁.2.trans (fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi).1).le
      (fracHatHigh_mem_Ioo hq hμ hs_lo).2.le⟩
    (fun x hx y hy hxy ↦ ?_) (huni.2.mono fun _ hx ↦ ⟨(le_max_right _ _).trans hx.2, hx.1.2⟩)
  have hy_le : y ≤ fracHatHigh μ s q :=
    (le_total τ₁ (fracHatHigh μ s q)).elim (fun h ↦ by simpa [max_eq_right h] using hy.2)
      (fun h ↦ by linarith [show y ≤ τ₁ by simpa [max_eq_left h] using hy.2, hx.1.1])
  exact huni.1 ⟨hτ₁.1.trans_le hx.1.1, hxy.le.trans hy_le⟩ ⟨hτ₁.1.trans_le hy.1.1, hy_le⟩ hxy

end UpperBranchOpt

/-! ### Intersection Candidates `p̄_l`, `p̄_h` and Optimal Price Characterization -/

/-- Lower-branch intersection candidate `p̄_l ∈ (0, μ)` solving `p = α(p) - √(α(p)(α(p) - μ))`. -/
noncomputable def fracBarLow (μ s q : ℝ) : ℝ :=
  Classical.epsilon (fun p ↦ p ∈ Ioo 0 μ ∧
    p = fracAlpha μ s q p - Real.sqrt (fracAlpha μ s q p * (fracAlpha μ s q p - μ)))
lemma fracBarLow_def (μ s q : ℝ) :
    fracBarLow μ s q = Classical.epsilon (fun p ↦ p ∈ Ioo 0 μ ∧
      p = fracAlpha μ s q p - Real.sqrt (fracAlpha μ s q p * (fracAlpha μ s q p - μ))) := by rfl
/-- Upper-branch intersection ratio `(β^q - p^q + β p^(q-1)) / (2 β - p)`. -/
noncomputable def fracHighRatio (β q p : ℝ) : ℝ :=
  (β ^ q - p ^ q + β * p ^ (q - 1)) / (2 * β - p)
lemma fracHighRatio_def (β q p : ℝ) :
    fracHighRatio β q p = (β ^ q - p ^ q + β * p ^ (q - 1)) / (2 * β - p) := by rfl
/-- Upper-branch intersection candidate `p̄_h`, equal to the unique solution in `(0, τ₂)` to
`fracHighRatio β q p = s / μ` when `β^(q-1) / 2 < s / μ`, and `0` otherwise. -/
noncomputable def fracBarHigh (μ s β q : ℝ) : ℝ :=
  if β ^ (q - 1) / 2 < s / μ then
    Classical.epsilon (fun p ↦ p ∈ Ioo 0 (fracTau2 μ s q) ∧ fracHighRatio β q p = s / μ)
  else 0
lemma fracBarHigh_def (μ s β q : ℝ) :
    fracBarHigh μ s β q = if β ^ (q - 1) / 2 < s / μ then
      Classical.epsilon (fun p ↦ p ∈ Ioo 0 (fracTau2 μ s q) ∧ fracHighRatio β q p = s / μ)
    else 0 := by rfl

section BarLowSection
variable {μ s q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hs_lo : μ ^ q < s)
include hq hμ hs_lo
private theorem fracG1b_pos {p : ℝ} (hp : p ∈ Ioo 0 μ) : 0 < fracG1b μ s q p := by
  rw [fracG1b_def]; exact div_pos hp.1 (hμ.trans (fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩))
/-- Equivalence between `g_{1a}(p) = g_{1b}(p)` and `p = α(p) - √(α(p)(α(p) - μ))` on `(0, μ)`. -/
theorem fracG1a_eq_fracG1b_iff {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    fracG1a μ s q p = fracG1b μ s q p ↔
      p = fracAlpha μ s q p - Real.sqrt (fracAlpha μ s q p * (fracAlpha μ s q p - μ)) := by
  set α := fracAlpha μ s q p; have hα := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
  have hαp : 0 < α - p := by linarith [hp.2]
  rw [fracG1a_def, fracG1b_def, div_eq_div_iff hαp.ne' (hμ.trans hα).ne']
  constructor <;> intro h
  · linarith [show √(α * (α - μ)) = α - p by
      rw [show α * (α - μ) = (α - p) ^ 2 by linarith, Real.sqrt_sq hαp.le]]
  · linarith [show (α - p) ^ 2 = α * (α - μ) by
      rw [show α - p = √(α * (α - μ)) by linarith,
        Real.sq_sqrt (mul_nonneg (hμ.trans hα).le (sub_pos.mpr hα).le)]]
/-- The ratio `p ↦ g_{1a}(p) / g_{1b}(p)` is strictly decreasing on `(0, μ)`. -/
theorem strictAntiOn_fracG1a_div_fracG1b :
    StrictAntiOn (fun p ↦ fracG1a μ s q p / fracG1b μ s q p) (Ioo 0 μ) := by
  have hhat := fracHatLow_mem_Ioo hq hμ hs_lo; have huni := fracG1b_unimodal hq hμ hs_lo
  have hleft : StrictAntiOn (fun p ↦ fracG1a μ s q p / fracG1b μ s q p)
      (Ioc 0 (fracHatLow μ s q)) := fun x hx y hy hxy ↦ by
    have hx' : x ∈ Ioo 0 μ := ⟨hx.1, hx.2.trans_lt hhat.2⟩
    have hy' : y ∈ Ioo 0 μ := ⟨hy.1, hy.2.trans_lt hhat.2⟩
    have hαy := fracAlpha_gt_mu hq hμ hs_lo ⟨hy'.1.le, hy'.2⟩
    dsimp only; rw [div_lt_div_iff₀ (fracG1b_pos hq hμ hs_lo hy') (fracG1b_pos hq hμ hs_lo hx')]
    exact mul_lt_mul'' (strictAntiOn_fracG1a hq hμ hs_lo ⟨hx'.1.le, hx'.2⟩ ⟨hy'.1.le, hy'.2⟩ hxy)
      (huni.1 hx hy hxy) (by rw [fracG1a_def]; exact (div_pos (sub_pos.mpr hy'.2)
        (by linarith [hy'.2])).le) (fracG1b_pos hq hμ hs_lo hx').le
  have hright : StrictAntiOn (fun p ↦ fracG1a μ s q p / fracG1b μ s q p)
      (Ico (fracHatLow μ s q) μ) := fun x hx y hy hxy ↦ by
    have hx' : x ∈ Ioo 0 μ := ⟨hhat.1.trans_le hx.1, hx.2⟩
    have hy' : y ∈ Ioo 0 μ := ⟨hhat.1.trans_le hy.1, hy.2⟩
    have haux : ∀ p ∈ Ioo 0 μ, fracG1b μ s q p < 1 ∧
        fracG1a μ s q p / fracG1b μ s q p = (1 / (1 - fracG1b μ s q p)) * (μ / p - 1) :=
      fun p hp ↦ by
        have hα := fracAlpha_gt_mu hq hμ hs_lo ⟨hp.1.le, hp.2⟩
        refine ⟨by rw [fracG1b_def, div_lt_one (hμ.trans hα)]; exact hp.2.trans hα, ?_⟩
        rw [fracG1a_def, fracG1b_def]
        field_simp [hp.1.ne', (hμ.trans hα).ne', (by linarith [hp.2] : fracAlpha μ s q p - p ≠ 0)]
    dsimp only; rw [(haux x hx').2, (haux y hy').2]
    exact mul_lt_mul''
      (one_div_lt_one_div_of_lt (sub_pos.mpr (haux x hx').1) (by linarith [huni.2 hx hy hxy]))
      (by linarith [div_lt_div_of_pos_left hμ hx'.1 hxy])
      (div_nonneg zero_le_one (sub_pos.mpr (haux y hy').1).le)
      (sub_pos.mpr ((one_lt_div hy'.1).mpr hy'.2)).le
  intro x hx y hy hxy
  rcases le_total y (fracHatLow μ s q) with hyh | hyh
  · exact hleft ⟨hx.1, hxy.le.trans hyh⟩ ⟨hy.1, hyh⟩ hxy
  · rcases lt_or_ge x (fracHatLow μ s q) with hxh | hxh
    · exact (hright.antitoneOn ⟨le_rfl, hhat.2⟩ ⟨hyh, hy.2⟩ hyh).trans_lt
        (hleft ⟨hx.1, hxh.le⟩ ⟨hhat.1, le_rfl⟩ hxh)
    · exact hright ⟨hxh, hx.2⟩ ⟨hxh.trans hxy.le, hy.2⟩ hxy
private theorem fracBarLow_spec :
    fracBarLow μ s q ∈ Ioo 0 μ ∧ fracBarLow μ s q = fracAlpha μ s q (fracBarLow μ s q) -
      √(fracAlpha μ s q (fracBarLow μ s q) * (fracAlpha μ s q (fracBarLow μ s q) - μ)) := by
  set τ₂ := fracTau2 μ s q
  have hτ₂ : μ < τ₂ := fracTau2_gt_mu hq hμ hs_lo; have hden2 : 0 < 2 * τ₂ - μ := by linarith
  set p₂ : ℝ := μ * τ₂ / (2 * τ₂ - μ)
  have hp₂ : p₂ ∈ Ioo 0 μ :=
    ⟨div_pos (mul_pos hμ (hμ.trans hτ₂)) hden2, by rw [div_lt_iff₀ hden2]; nlinarith⟩
  have h0 : 0 < fracG1a μ s q 0 - fracG1b μ s q 0 := by
    rw [fracG1a_def, fracG1b_def, zero_div, sub_zero, sub_zero, sub_zero]
    exact div_pos hμ (hμ.trans (fracAlpha_gt_mu hq hμ hs_lo ⟨le_rfl, hμ⟩))
  have hp₂_lt : fracG1a μ s q p₂ - fracG1b μ s q p₂ < 0 := by
    have hα₂ := fracAlpha_gt_mu hq hμ hs_lo ⟨hp₂.1.le, hp₂.2⟩
    have hτ₂_le := fracTau2_le_fracAlpha hq hμ hs_lo ⟨hp₂.1.le, hp₂.2⟩
    have hmul : p₂ * (2 * τ₂ - μ) = μ * τ₂ := div_mul_cancel₀ _ hden2.ne'
    have h2p : 0 < 2 * p₂ - μ := by
      nlinarith [sq_pos_of_pos hμ, show (2 * p₂ - μ) * (2 * τ₂ - μ) = μ ^ 2 by
        linear_combination 2 * hmul]
    rw [sub_neg, fracG1a_def, fracG1b_def, div_lt_div_iff₀ (by linarith [hp₂.2]) (hμ.trans hα₂)]
    have : (fracAlpha μ s q p₂ - p₂) * p₂ - (μ - p₂) * fracAlpha μ s q p₂ =
        (2 * p₂ - μ) * (fracAlpha μ s q p₂ - τ₂) + p₂ * (μ - p₂) := by linear_combination hmul
    linarith [mul_nonneg h2p.le (sub_nonneg.mpr hτ₂_le), mul_pos hp₂.1 (sub_pos.mpr hp₂.2)]
  have hsub : Icc 0 p₂ ⊆ Ico 0 μ := fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hp₂.2⟩
  have hcont : ContinuousOn (fun p ↦ fracG1a μ s q p - fracG1b μ s q p) (Icc 0 p₂) :=
    ((continuousOn_const.sub continuousOn_id).div
      (((continuousOn_fracAlpha hq hμ hs_lo).mono hsub).sub continuousOn_id) fun _ hx ↦
        (sub_pos.mpr ((hx.2.trans_lt hp₂.2).trans
          (fracAlpha_gt_mu hq hμ hs_lo (hsub hx)))).ne').sub
    ((continuousOn_fracG1b hq hμ hs_lo).mono hsub)
  rcases intermediate_value_Icc' hp₂.1.le hcont ⟨hp₂_lt.le, h0.le⟩ with ⟨p, hp, hpeq⟩
  dsimp only at hpeq
  have hp_mem : p ∈ Ioo 0 μ :=
    ⟨lt_of_le_of_ne hp.1 fun h ↦ by subst h; linarith [hpeq], hp.2.trans_lt hp₂.2⟩
  exact Classical.epsilon_spec
    (p := fun x ↦ x ∈ Ioo 0 μ ∧ x = fracAlpha μ s q x -
      √(fracAlpha μ s q x * (fracAlpha μ s q x - μ)))
    ⟨p, hp_mem, (fracG1a_eq_fracG1b_iff hq hμ hs_lo hp_mem).mp (sub_eq_zero.mp hpeq)⟩
/-- The lower intersection candidate `fracBarLow μ s q` lies in `(0, μ)`. -/
theorem fracBarLow_mem_Ioo : fracBarLow μ s q ∈ Ioo 0 μ := (fracBarLow_spec hq hμ hs_lo).1
/-- Defining fixed-point equation satisfied by `fracBarLow μ s q`. -/
theorem fracBarLow_eq :
    fracBarLow μ s q = fracAlpha μ s q (fracBarLow μ s q) -
      √(fracAlpha μ s q (fracBarLow μ s q) * (fracAlpha μ s q (fracBarLow μ s q) - μ)) :=
  (fracBarLow_spec hq hμ hs_lo).2
private theorem fracG1a_div_fracG1b_barLow :
    fracG1a μ s q (fracBarLow μ s q) / fracG1b μ s q (fracBarLow μ s q) = 1 := by
  have h := fracBarLow_spec hq hμ hs_lo
  rw [(fracG1a_eq_fracG1b_iff hq hμ hs_lo h.1).mpr h.2,
    div_self (fracG1b_pos hq hμ hs_lo h.1).ne']
/-- Uniqueness of `fracBarLow μ s q` in `(0, μ)`. -/
theorem fracBarLow_unique {p : ℝ} (hp : p ∈ Ioo 0 μ)
    (heq : p = fracAlpha μ s q p - Real.sqrt (fracAlpha μ s q p * (fracAlpha μ s q p - μ))) :
    p = fracBarLow μ s q :=
  (strictAntiOn_fracG1a_div_fracG1b hq hμ hs_lo).injOn hp (fracBarLow_mem_Ioo hq hμ hs_lo)
    (by rw [(fracG1a_eq_fracG1b_iff hq hμ hs_lo hp).mpr heq,
      div_self (fracG1b_pos hq hμ hs_lo hp).ne', fracG1a_div_fracG1b_barLow hq hμ hs_lo])
/-- Ordering characterization `g_{1b}(p) < g_{1a}(p) ↔ p < p̄_l` for `p ∈ (0, μ)`. -/
theorem fracG1b_lt_fracG1a_iff {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    fracG1b μ s q p < fracG1a μ s q p ↔ p < fracBarLow μ s q := by
  rw [← one_lt_div (fracG1b_pos hq hμ hs_lo hp), ← fracG1a_div_fracG1b_barLow hq hμ hs_lo]
  exact (strictAntiOn_fracG1a_div_fracG1b hq hμ hs_lo).lt_iff_gt
    (fracBarLow_mem_Ioo hq hμ hs_lo) hp
/-- Ordering characterization `g_{1a}(p) < g_{1b}(p) ↔ p̄_l < p` for `p ∈ (0, μ)`. -/
theorem fracG1a_lt_fracG1b_iff {p : ℝ} (hp : p ∈ Ioo 0 μ) :
    fracG1a μ s q p < fracG1b μ s q p ↔ fracBarLow μ s q < p := by
  rw [← div_lt_one (fracG1b_pos hq hμ hs_lo hp), ← fracG1a_div_fracG1b_barLow hq hμ hs_lo]
  exact (strictAntiOn_fracG1a_div_fracG1b hq hμ hs_lo).lt_iff_gt
    hp (fracBarLow_mem_Ioo hq hμ hs_lo)

end BarLowSection

private theorem continuousOn_fracHighRatio {β q : ℝ} (hq : 1 < q) (hβ : 0 < β) :
    ContinuousOn (fracHighRatio β q) (Icc 0 β) :=
  ((continuousOn_const.sub (Real.continuous_rpow_const (by linarith)).continuousOn).add
    (continuousOn_const.mul (Real.continuous_rpow_const (sub_pos.mpr hq).le).continuousOn)).div
    (continuousOn_const.sub continuousOn_id) fun _ hp ↦ (by linarith [hp.2] : 2 * β - _ ≠ 0)
/-- `fracHighRatio β q` is strictly increasing on `[0, β]` for `q > 1` and `β > 0`. -/
theorem strictMonoOn_fracHighRatio {β q : ℝ} (hq : 1 < q) (hβ : 0 < β) :
    StrictMonoOn (fracHighRatio β q) (Icc 0 β) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 β)
    (continuousOn_fracHighRatio hq hβ) fun p hp ↦ ?_
  rw [interior_Icc] at hp; have hden : 0 < 2 * β - p := by linarith [hp.2]
  have hdiv : HasDerivAt (fracHighRatio β q)
      (((0 - q * p ^ (q - 1) + β * ((q - 1) * p ^ (q - 1 - 1))) * (2 * β - p) -
        (β ^ q - p ^ q + β * p ^ (q - 1)) * (0 - 1)) / (2 * β - p) ^ 2) p := by
    convert (((hasDerivAt_const p (β ^ q)).sub (Real.hasDerivAt_rpow_const (Or.inr hq.le))).add
      ((Real.hasDerivAt_rpow_const (Or.inl hp.1.ne')).const_mul β)).div
      ((hasDerivAt_const p (2 * β)).sub (hasDerivAt_id p)) hden.ne' using 1
    · ext x; exact fracHighRatio_def β q x
    · simp only [Pi.sub_apply, Pi.add_apply, id_eq]
  rw [hdiv.deriv, show
      (0 - q * p ^ (q - 1) + β * ((q - 1) * p ^ (q - 1 - 1))) * (2 * β - p) -
        (β ^ q - p ^ q + β * p ^ (q - 1)) * (0 - 1) =
      β * (β ^ (q - 1) - p ^ (q - 1)) + (q - 1) * (β - p) * (2 * β - p) * p ^ (q - 1 - 1) by
    rw [rpow_eq_mul_rpow_sub_one (r := q) hβ, rpow_eq_mul_rpow_sub_one (r := q) hp.1,
      rpow_eq_mul_rpow_sub_one (r := q - 1) hp.1]; ring]
  exact div_pos (add_pos (mul_pos hβ (sub_pos.mpr (Real.rpow_lt_rpow hp.1.le hp.2 hq1)))
    (mul_pos (mul_pos (mul_pos hq1 (sub_pos.mpr hp.2)) hden) (Real.rpow_pos_of_pos hp.1 _)))
    (sq_pos_of_pos hden)

section MainTheoremSection
variable {μ s β q : ℝ} (hq : 1 < q) (hμ : 0 < μ) (hμβ : μ < β)
  (hs_lo : μ ^ q < s) (hs_hi : s < μ * β ^ (q - 1))
include hq hμ hμβ hs_lo hs_hi
private theorem fracG2a_sub_fracG2b_eq {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    fracG2a μ s β q p - fracG2b β p =
      (p * μ * (2 * β - p) / (β * (μ * (β ^ q - p ^ q) - s * (β - p)))) *
        (s / μ - fracHighRatio β q p) := by
  have hβ : 0 < β := hμ.trans hμβ; have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hden := fracG2a_denom_pos hq hμ hμβ hs_hi ⟨hp.1.le, hp.2.trans hτ₂.2⟩
  have h2β : 0 < 2 * β - p := by linarith [hp.2, hτ₂.2]
  rw [fracG2a_def, fracG2b_def, fracHighRatio_def, div_sub_div _ _ hden.ne' hβ.ne',
    div_sub_div _ _ hμ.ne' h2β.ne', div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden.ne' hβ.ne')
      (mul_ne_zero (mul_ne_zero hβ.ne' hden.ne') (mul_ne_zero hμ.ne' h2β.ne')),
    rpow_eq_mul_rpow_sub_one (r := q) hp.1]; ring
private theorem fracG2a_sub_fracG2b_factor_pos {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    0 < p * μ * (2 * β - p) / (β * (μ * (β ^ q - p ^ q) - s * (β - p))) := by
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  exact div_pos (mul_pos (mul_pos hp.1 hμ) (by linarith [hp.2, hτ₂.2]))
    (mul_pos (hμ.trans hμβ) (fracG2a_denom_pos hq hμ hμβ hs_hi ⟨hp.1.le, hp.2.trans hτ₂.2⟩))
/-- Strict inequality `g_{2a}(p) < g_{2b}(p) ↔ s / μ < fracHighRatio β q p` on `(0, τ₂)`. -/
theorem fracG2a_lt_fracG2b_iff {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    fracG2a μ s β q p < fracG2b β p ↔ s / μ < fracHighRatio β q p := by
  have hc := fracG2a_sub_fracG2b_factor_pos hq hμ hμβ hs_lo hs_hi hp
  rw [← sub_neg, fracG2a_sub_fracG2b_eq hq hμ hμβ hs_lo hs_hi hp, mul_neg_iff,
    iff_true_intro hc, true_and, iff_false_intro (not_lt_of_gt hc), false_and, or_false, sub_neg]
/-- Equality `g_{2a}(p) = g_{2b}(p) ↔ fracHighRatio β q p = s / μ` on `(0, τ₂)`. -/
theorem fracG2a_eq_fracG2b_iff {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    fracG2a μ s β q p = fracG2b β p ↔ fracHighRatio β q p = s / μ := by
  have hc := fracG2a_sub_fracG2b_factor_pos hq hμ hμβ hs_lo hs_hi hp
  rw [← sub_eq_zero, fracG2a_sub_fracG2b_eq hq hμ hμβ hs_lo hs_hi hp, mul_eq_zero,
    iff_false_intro hc.ne', false_or, sub_eq_zero, eq_comm]
omit hs_lo hs_hi in
private theorem fracHighRatio_zero : fracHighRatio β q 0 = β ^ (q - 1) / 2 := by
  have hβ : 0 < β := hμ.trans hμβ
  rw [fracHighRatio_def, Real.zero_rpow (by linarith : q ≠ 0),
    Real.zero_rpow (by linarith : q - 1 ≠ 0), sub_zero, mul_zero, add_zero, sub_zero,
    rpow_eq_mul_rpow_sub_one hβ]; field_simp [hβ.ne']
omit hs_lo hs_hi in
private theorem fracBarHigh_eq_zero_of_le (hcond : ¬ β ^ (q - 1) / 2 < s / μ) :
    fracBarHigh μ s β q = 0 ∧ s / μ ≤ fracHighRatio β q 0 :=
  ⟨by rw [fracBarHigh_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond],
    by rw [fracHighRatio_zero hq hμ hμβ]; exact not_lt.mp hcond⟩
private theorem fracBarHigh_spec (hcond : β ^ (q - 1) / 2 < s / μ) :
    fracBarHigh μ s β q ∈ Ioo 0 (fracTau2 μ s q) ∧
      fracHighRatio β q (fracBarHigh μ s β q) = s / μ := by
  have hβ : 0 < β := hμ.trans hμβ; have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have h0 : fracHighRatio β q 0 < s / μ := by rwa [fracHighRatio_zero hq hμ hμβ]
  have hhi : s / μ < fracHighRatio β q (fracTau2 μ s q) := by
    have hlt : s / μ < β ^ (q - 1) := (div_lt_iff₀ hμ).mpr (mul_comm μ _ ▸ hs_hi)
    rw [fracHighRatio_def, lt_div_iff₀ (by linarith [hτ₂.2]), fracTau2_rpow_q hq hμ hs_lo,
      fracTau2_rpow_sub_one hq hμ hs_lo, rpow_eq_mul_rpow_sub_one hβ]; nlinarith
  rcases intermediate_value_Icc (hμ.trans hτ₂.1).le
      ((continuousOn_fracHighRatio hq hβ).mono (Icc_subset_Icc_right hτ₂.2.le))
      ⟨h0.le, hhi.le⟩ with ⟨p, hp, hpeq⟩
  rw [fracBarHigh_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
  exact Classical.epsilon_spec
    (p := fun x ↦ x ∈ Ioo 0 (fracTau2 μ s q) ∧ fracHighRatio β q x = s / μ)
    ⟨p, ⟨lt_of_le_of_ne hp.1 fun h ↦ by subst h; linarith,
      lt_of_le_of_ne hp.2 fun h ↦ by subst h; linarith⟩, hpeq⟩
/-- When `β^(q-1) / 2 < s / μ`, `fracBarHigh μ s β q` lies in `(0, τ₂)`. -/
theorem fracBarHigh_mem_Ioo (hcond : β ^ (q - 1) / 2 < s / μ) :
    fracBarHigh μ s β q ∈ Ioo 0 (fracTau2 μ s q) :=
  (fracBarHigh_spec hq hμ hμβ hs_lo hs_hi hcond).1
/-- When `β^(q-1) / 2 < s / μ`, `fracBarHigh μ s β q` solves `fracHighRatio β q p = s / μ`. -/
theorem fracBarHigh_eq (hcond : β ^ (q - 1) / 2 < s / μ) :
    fracHighRatio β q (fracBarHigh μ s β q) = s / μ :=
  (fracBarHigh_spec hq hμ hμβ hs_lo hs_hi hcond).2
/-- Uniqueness of `fracBarHigh μ s β q` in `(0, τ₂)` when `β^(q-1) / 2 < s / μ`. -/
theorem fracBarHigh_unique (hcond : β ^ (q - 1) / 2 < s / μ) {p : ℝ}
    (hp : p ∈ Ioo 0 (fracTau2 μ s q)) (heq : fracHighRatio β q p = s / μ) :
    p = fracBarHigh μ s β q := by
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hspec := fracBarHigh_spec hq hμ hμβ hs_lo hs_hi hcond
  exact (strictMonoOn_fracHighRatio hq (hμ.trans hμβ)).injOn ⟨hp.1.le, (hp.2.trans hτ₂.2).le⟩
    ⟨hspec.1.1.le, (hspec.1.2.trans hτ₂.2).le⟩ (heq.trans hspec.2.symm)
/-- Unconditional ordering characterization `g_{2b}(p) < g_{2a}(p) ↔ p < p̄_h` on `(0, τ₂)`. -/
theorem fracG2b_lt_fracG2a_iff_lt_fracBarHigh {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    fracG2b β p < fracG2a μ s β q p ↔ p < fracBarHigh μ s β q := by
  have hβ : 0 < β := hμ.trans hμβ; have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hc := fracG2a_sub_fracG2b_factor_pos hq hμ hμβ hs_lo hs_hi hp
  rw [← sub_pos, fracG2a_sub_fracG2b_eq hq hμ hμβ hs_lo hs_hi hp, mul_pos_iff,
    iff_true_intro hc, true_and, iff_false_intro (not_lt_of_gt hc), false_and, or_false, sub_pos]
  have hmono := strictMonoOn_fracHighRatio hq hβ
  by_cases hcond : β ^ (q - 1) / 2 < s / μ
  · have hspec := fracBarHigh_spec hq hμ hμβ hs_lo hs_hi hcond
    rw [← hspec.2, hmono.lt_iff_lt ⟨hp.1.le, (hp.2.trans hτ₂.2).le⟩
      ⟨hspec.1.1.le, (hspec.1.2.trans hτ₂.2).le⟩]
  · rcases fracBarHigh_eq_zero_of_le hq hμ hμβ hcond with ⟨h0, hge⟩
    rw [h0]
    refine ⟨fun h ↦ absurd (hge.trans_lt (hmono ⟨le_rfl, hβ.le⟩
      ⟨hp.1.le, (hp.2.trans hτ₂.2).le⟩ hp.1)) (not_lt_of_gt h), fun h ↦ by linarith [hp.1]⟩
/-- Unconditional ordering characterization `g_{2a}(p) < g_{2b}(p) ↔ p̄_h < p` on `(0, τ₂)`. -/
theorem fracG2a_lt_fracG2b_iff_fracBarHigh_lt {p : ℝ} (hp : p ∈ Ioo 0 (fracTau2 μ s q)) :
    fracG2a μ s β q p < fracG2b β p ↔ fracBarHigh μ s β q < p := by
  have hβ : 0 < β := hμ.trans hμβ; have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hmono := strictMonoOn_fracHighRatio hq hβ
  rw [fracG2a_lt_fracG2b_iff hq hμ hμβ hs_lo hs_hi hp]
  by_cases hcond : β ^ (q - 1) / 2 < s / μ
  · have hspec := fracBarHigh_spec hq hμ hμβ hs_lo hs_hi hcond
    rw [← hspec.2, hmono.lt_iff_lt ⟨hspec.1.1.le, (hspec.1.2.trans hτ₂.2).le⟩
      ⟨hp.1.le, (hp.2.trans hτ₂.2).le⟩]
  · rcases fracBarHigh_eq_zero_of_le hq hμ hμβ hcond with ⟨h0, hge⟩
    rw [h0]; exact ⟨fun _ ↦ hp.1, fun _ ↦
      hge.trans_lt (hmono ⟨le_rfl, hβ.le⟩ ⟨hp.1.le, (hp.2.trans hτ₂.2).le⟩ hp.1)⟩
omit hq hμ hμβ hs_lo hs_hi in
private theorem fracCompRatio_eq_branch1 {p : ℝ} (hp : p ∈ Ioc 0 (tauOne μ s β (fun x ↦ x ^ q))) :
    fracCompRatio μ s β q p = min (fracG1a μ s q p) (fracG1b μ s q p) := by
  rw [fracCompRatio_def]; split_ifs <;> first | rfl | linarith [hp.1, hp.2]
private theorem fracCompRatio_eq_branch2 {p : ℝ}
    (hp : p ∈ Icc (tauOne μ s β (fun x ↦ x ^ q)) (fracTau2 μ s q)) :
    fracCompRatio μ s β q p = min (fracG2a μ s β q p) (fracG2b β p) := by
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  rw [fracCompRatio_def]
  split_ifs with h0 h1 h2 <;> try first | rfl | linarith [hτ₁.1, hp.1, hp.2]
  rw [le_antisymm h1 hp.1, fracG1a_tauOne_eq_fracG2a hq hμ hμβ hs_lo hs_hi,
    fracG1b_tauOne_eq_fracG2b hq hμ hμβ hs_lo hs_hi]
private theorem fracCompRatio_branch1_unique_max :
    let τ₁ := tauOne μ s β (fun x ↦ x ^ q)
    let m₁ := min (min (fracBarLow μ s q) (fracHatLow μ s q)) τ₁
    m₁ ∈ Ioc 0 τ₁ ∧ ∀ p ∈ Ioc 0 τ₁, p ≠ m₁ →
      fracCompRatio μ s β q p < fracCompRatio μ s β q m₁ := by
  intro τ₁ m₁
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  have hbar := fracBarLow_mem_Ioo hq hμ hs_lo; have h1a := strictAntiOn_fracG1a hq hμ hs_lo
  have h1b := fracG1b_unimodal hq hμ hs_lo
  have hm₁ : m₁ ∈ Ioc 0 τ₁ :=
    ⟨lt_min (lt_min hbar.1 (fracHatLow_mem_Ioo hq hμ hs_lo).1) hτ₁.1, min_le_right _ _⟩
  refine ⟨hm₁, fun p hp hne ↦ ?_⟩
  have hpμ : p ∈ Ico 0 μ := ⟨hp.1.le, hp.2.trans_lt hτ₁.2⟩
  have hmμ : m₁ ∈ Ico 0 μ := ⟨hm₁.1.le, hm₁.2.trans_lt hτ₁.2⟩
  rw [fracCompRatio_eq_branch1 hp, fracCompRatio_eq_branch1 hm₁]
  have hmin_le : ∀ x ∈ Ioc 0 m₁, min (fracG1a μ s q x) (fracG1b μ s q x) = fracG1b μ s q x :=
    fun x hx ↦ by
      have hx' : x ∈ Ioo 0 μ := ⟨hx.1, (hx.2.trans hm₁.2).trans_lt hτ₁.2⟩
      rcases (hx.2.trans ((min_le_left _ _).trans (min_le_left _ _))).eq_or_lt with rfl | hlt
      · rw [(fracG1a_eq_fracG1b_iff hq hμ hs_lo hx').mpr (fracBarLow_eq hq hμ hs_lo), min_self]
      · exact min_eq_right ((fracG1b_lt_fracG1a_iff hq hμ hs_lo hx').mpr hlt).le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hmin_le p ⟨hp.1, hlt.le⟩, hmin_le m₁ ⟨hm₁.1, le_rfl⟩]
    exact h1b.1 ⟨hp.1, hlt.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
      ⟨hm₁.1, (min_le_left _ _).trans (min_le_right _ _)⟩ hlt
  · have hm_eq : m₁ = min (fracBarLow μ s q) (fracHatLow μ s q) :=
      min_eq_left (le_of_not_ge fun h ↦ by linarith [min_eq_right h, hp.2])
    rcases le_total (fracBarLow μ s q) (fracHatLow μ s q) with hbh | hhb
    · have hm_bar : m₁ = fracBarLow μ s q := hm_eq.trans (min_eq_left hbh)
      rw [min_eq_left ((fracG1a_lt_fracG1b_iff hq hμ hs_lo ⟨hp.1, hpμ.2⟩).mpr (hm_bar ▸ hgt)).le,
        hm_bar, ← (fracG1a_eq_fracG1b_iff hq hμ hs_lo hbar).mpr (fracBarLow_eq hq hμ hs_lo),
        min_self, ← hm_bar]; exact h1a hmμ hpμ hgt
    · have hm_hat : m₁ = fracHatLow μ s q := hm_eq.trans (min_eq_right hhb)
      exact lt_min ((min_le_left _ _).trans_lt (h1a hmμ hpμ hgt))
        ((min_le_right _ _).trans_lt (h1b.2 ⟨hm_hat.ge, hmμ.2⟩ ⟨(hm_hat ▸ hgt).le, hpμ.2⟩ hgt))
private theorem fracCompRatio_branch2_unique_max :
    let τ₁ := tauOne μ s β (fun x ↦ x ^ q)
    let m₂ := max (max (fracBarHigh μ s β q) (fracHatHigh μ s q)) τ₁
    m₂ ∈ Ico τ₁ (fracTau2 μ s q) ∧ ∀ p ∈ Icc τ₁ (fracTau2 μ s q), p ≠ m₂ →
      fracCompRatio μ s β q p < fracCompRatio μ s β q m₂ := by
  intro τ₁ m₂
  have hβ : 0 < β := hμ.trans hμβ; have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  have hbar_lt : fracBarHigh μ s β q < fracTau2 μ s q :=
    if hc : β ^ (q - 1) / 2 < s / μ then (fracBarHigh_mem_Ioo hq hμ hμβ hs_lo hs_hi hc).2
    else by rw [(fracBarHigh_eq_zero_of_le hq hμ hμβ hc).1]; exact hμ.trans hτ₂.1
  have h2a := fracG2a_unimodal hq hμ hμβ hs_lo hs_hi
  have hm₂ : m₂ ∈ Ico τ₁ (fracTau2 μ s q) :=
    ⟨le_max_right _ _, max_lt (max_lt hbar_lt (fracHatHigh_mem_Ioo hq hμ hs_lo).2)
      (hτ₁.2.trans hτ₂.1)⟩
  have hbar_eq : ∀ x ∈ Ioo 0 (fracTau2 μ s q), x = fracBarHigh μ s β q →
      fracG2a μ s β q x = fracG2b β x := fun x hx hEq ↦
    (fracG2a_eq_fracG2b_iff hq hμ hμβ hs_lo hs_hi hx).mpr (hEq ▸ fracBarHigh_eq hq hμ hμβ hs_lo
      hs_hi (by_contra fun hnc ↦ by linarith [(fracBarHigh_eq_zero_of_le hq hμ hμβ hnc).1, hx.1]))
  refine ⟨hm₂, fun p hp hne ↦ ?_⟩
  rw [fracCompRatio_eq_branch2 hq hμ hμβ hs_lo hs_hi hp,
    fracCompRatio_eq_branch2 hq hμ hμβ hs_lo hs_hi ⟨hm₂.1, hm₂.2.le⟩]
  have hmin_ge : ∀ x ∈ Icc m₂ (fracTau2 μ s q),
      min (fracG2a μ s β q x) (fracG2b β x) = fracG2a μ s β q x := fun x hx ↦ by
    rcases hx.2.eq_or_lt with rfl | hx_lt
    · rw [fracG2a_def, fracTau2_rpow_q hq hμ hs_lo, mul_left_comm μ (fracTau2 μ s q),
        mul_div_cancel₀ s hμ.ne', sub_self, zero_div, fracG2b_def]
      exact min_eq_left (div_pos (hμ.trans hτ₂.1) hβ).le
    · have hx' : x ∈ Ioo 0 (fracTau2 μ s q) := ⟨hτ₁.1.trans_le (hm₂.1.trans hx.1), hx_lt⟩
      rcases (((le_max_left _ _).trans (le_max_left _ _)).trans hx.1).eq_or_lt with hEq | hlt
      · rw [hbar_eq x hx' hEq.symm, min_self]
      · exact min_eq_left
          ((fracG2a_lt_fracG2b_iff_fracBarHigh_lt hq hμ hμβ hs_lo hs_hi hx').mpr hlt).le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm_eq : m₂ = max (fracBarHigh μ s β q) (fracHatHigh μ s q) :=
      max_eq_left (le_of_not_ge fun h ↦ by linarith [max_eq_right h, hp.1])
    have h2b_lt : fracG2b β p < fracG2b β m₂ := by
      rw [fracG2b_def, fracG2b_def]; exact div_lt_div_of_pos_right hlt hβ
    rcases le_total (fracHatHigh μ s q) (fracBarHigh μ s β q) with hhb | hbh
    · have hm_bar : m₂ = fracBarHigh μ s β q := hm_eq.trans (max_eq_left hhb)
      rw [min_eq_right ((fracG2b_lt_fracG2a_iff_lt_fracBarHigh hq hμ hμβ hs_lo hs_hi
          ⟨hτ₁.1.trans_le hp.1, hlt.trans hm₂.2⟩).mpr (hm_bar ▸ hlt)).le,
        hbar_eq m₂ ⟨hτ₁.1.trans_le hm₂.1, hm₂.2⟩ hm_bar, min_self]; exact h2b_lt
    · have hm_hat : m₂ = fracHatHigh μ s q := hm_eq.trans (max_eq_right hbh)
      exact lt_min ((min_le_left _ _).trans_lt (h2a.1 ⟨hτ₁.1.trans_le hp.1, (hm_hat ▸ hlt).le⟩
          ⟨hτ₁.1.trans_le hm₂.1, hm_hat.le⟩ hlt)) ((min_le_right _ _).trans_lt h2b_lt)
  · rw [hmin_ge p ⟨hgt.le, hp.2⟩, hmin_ge m₂ ⟨le_rfl, hm₂.2.le⟩]
    have hhat_le : fracHatHigh μ s q ≤ m₂ := (le_max_right _ _).trans (le_max_left _ _)
    exact h2a.2 ⟨hhat_le, hm₂.2.le⟩ ⟨hhat_le.trans hgt.le, hp.2⟩ hgt
private theorem fracCompRatio_global_max_aux :
    (IsMaxOn (fracCompRatio μ s β q) (Ioi 0) (min (fracBarLow μ s q) (fracHatLow μ s q)) ∨
      IsMaxOn (fracCompRatio μ s β q) (Ioi 0) (max (fracBarHigh μ s β q) (fracHatHigh μ s q))) ∧
    ∀ p ∈ Ioi 0, IsMaxOn (fracCompRatio μ s β q) (Ioi 0) p →
      p = min (fracBarLow μ s q) (fracHatLow μ s q) ∨
        p = max (fracBarHigh μ s β q) (fracHatHigh μ s q) := by
  set τ₁ := tauOne μ s β (fun x ↦ x ^ q); set pL := min (fracBarLow μ s q) (fracHatLow μ s q)
  set pH := max (fracBarHigh μ s β q) (fracHatHigh μ s q)
  set m₁ := min pL τ₁; set m₂ := max pH τ₁
  have hτ₁ := tauOne_mem_Ioo hμ hμβ (continuousOn_rpow_Icc hq) hs_lo (rpow_hs_hi hq hμ hμβ hs_hi)
  have hτ₂ := fracTau2_mem_Ioo hq hμ hμβ hs_lo hs_hi; have hτ₁₂ := (hτ₁.2.trans hτ₂.1).le
  rcases fracCompRatio_branch1_unique_max hq hμ hμβ hs_lo hs_hi with ⟨hm₁, hb1⟩
  rcases fracCompRatio_branch2_unique_max hq hμ hμβ hs_lo hs_hi with ⟨hm₂, hb2⟩
  have hb1_le : ∀ p ∈ Ioc 0 τ₁, fracCompRatio μ s β q p ≤ fracCompRatio μ s β q m₁ := fun p hp ↦
    if h : p = m₁ then h ▸ le_rfl else (hb1 p hp h).le
  have hb2_le : ∀ p ∈ Icc τ₁ (fracTau2 μ s q),
      fracCompRatio μ s β q p ≤ fracCompRatio μ s β q m₂ := fun p hp ↦
    if h : p = m₂ then h ▸ le_rfl else (hb2 p hp h).le
  have hτ₁_pos : 0 < fracCompRatio μ s β q τ₁ := by
    have hα := fracAlpha_gt_mu hq hμ hs_lo ⟨hτ₁.1.le, hτ₁.2⟩
    rw [fracCompRatio_eq_branch1 ⟨hτ₁.1, le_rfl⟩, fracG1a_def]
    exact lt_min (div_pos (sub_pos.mpr hτ₁.2) (by linarith [hτ₁.2])) (fracG1b_pos hq hμ hs_lo hτ₁)
  have hzero_gt : ∀ p, fracTau2 μ s q < p → fracCompRatio μ s β q p = 0 := fun p hp ↦ by
    rw [fracCompRatio_def]; split_ifs <;> linarith [hμ, hτ₁.2, hτ₂.1]
  have hle_max : ∀ p ∈ Ioi 0,
      fracCompRatio μ s β q p ≤ max (fracCompRatio μ s β q m₁) (fracCompRatio μ s β q m₂) :=
    fun p hp ↦ if h1 : p ≤ τ₁ then (hb1_le p ⟨hp, h1⟩).trans (le_max_left _ _)
      else if h2 : p ≤ fracTau2 μ s q then
        (hb2_le p ⟨le_of_not_ge h1, h2⟩).trans (le_max_right _ _)
      else by rw [hzero_gt p (lt_of_not_ge h2)]
              exact (hτ₁_pos.le.trans (hb1_le τ₁ ⟨hτ₁.1, le_rfl⟩)).trans (le_max_left _ _)
  have hmem_m12 : ∀ p ∈ Ioi 0, IsMaxOn (fracCompRatio μ s β q) (Ioi 0) p → p = m₁ ∨ p = m₂ :=
    fun p hp hmax ↦ if h1 : p ≤ τ₁ then
      Or.inl (by_contra fun h ↦ not_lt_of_ge (hmax hm₁.1) (hb1 p ⟨hp, h1⟩ h))
    else if h2 : p ≤ fracTau2 μ s q then Or.inr (by_contra fun h ↦
      not_lt_of_ge (hmax (hτ₁.1.trans_le hm₂.1)) (hb2 p ⟨le_of_not_ge h1, h2⟩ h))
    else by
      have hle : fracCompRatio μ s β q τ₁ ≤ fracCompRatio μ s β q p := hmax hτ₁.1
      rw [hzero_gt p (lt_of_not_ge h2)] at hle; linarith
  rcases le_or_gt pL τ₁ with hL | hL <;> rcases le_or_gt τ₁ pH with hH | hH
  · have hm₁_eq : m₁ = pL := min_eq_left hL; have hm₂_eq : m₂ = pH := max_eq_left hH
    refine ⟨?_, fun p hp hmax ↦ by simpa only [hm₁_eq, hm₂_eq] using hmem_m12 p hp hmax⟩
    rcases le_total (fracCompRatio μ s β q m₁) (fracCompRatio μ s β q m₂) with hc | hc
    · exact Or.inr fun p hp ↦ by rw [← hm₂_eq, ← max_eq_right hc]; exact hle_max p hp
    · exact Or.inl fun p hp ↦ by rw [← hm₁_eq, ← max_eq_left hc]; exact hle_max p hp
  · have hm₁_eq : m₁ = pL := min_eq_left hL; have hm₂_eq : m₂ = τ₁ := max_eq_right hH.le
    refine ⟨Or.inl fun p hp ↦ (hle_max p hp).trans (max_le (hm₁_eq ▸ le_rfl)
        (hm₂_eq ▸ hm₁_eq ▸ hb1_le τ₁ ⟨hτ₁.1, le_rfl⟩)),
      fun p hp hmax ↦ (hmem_m12 p hp hmax).elim (fun h ↦ Or.inl (h.trans hm₁_eq)) fun h ↦
        hL.eq_or_lt.elim (fun hE ↦ Or.inl (h.trans (hm₂_eq.trans hE.symm))) fun hlt ↦
          absurd (h ▸ hm₂_eq ▸ hb1 τ₁ ⟨hτ₁.1, le_rfl⟩ (by linarith [hm₁_eq]))
            (not_lt_of_ge (hmax hm₁.1))⟩
  · have hm₁_eq : m₁ = τ₁ := min_eq_right hL.le; have hm₂_eq : m₂ = pH := max_eq_left hH
    refine ⟨Or.inr fun p hp ↦ (hle_max p hp).trans (max_le
        (hm₁_eq ▸ hm₂_eq ▸ hb2_le τ₁ ⟨le_rfl, hτ₁₂⟩) (hm₂_eq ▸ le_rfl)),
      fun p hp hmax ↦ (hmem_m12 p hp hmax).elim (fun h ↦
        hH.eq_or_lt.elim (fun hE ↦ Or.inr (h.trans (hm₁_eq.trans hE))) fun hlt ↦
          absurd (h ▸ hm₁_eq ▸ hb2 τ₁ ⟨le_rfl, hτ₁₂⟩ (by linarith [hm₂_eq]))
            (not_lt_of_ge (hmax (hτ₁.1.trans_le hm₂.1)))) fun h ↦ Or.inr (h.trans hm₂_eq)⟩
  · have hlt1 : fracG1b μ s q τ₁ < fracG1a μ s q τ₁ :=
      (fracG1b_lt_fracG1a_iff hq hμ hs_lo hτ₁).mpr (hL.trans_le (min_le_left _ _))
    rw [fracG1a_tauOne_eq_fracG2a hq hμ hμβ hs_lo hs_hi,
      fracG1b_tauOne_eq_fracG2b hq hμ hμβ hs_lo hs_hi] at hlt1
    linarith [(fracG2b_lt_fracG2a_iff_lt_fracBarHigh hq hμ hμβ hs_lo hs_hi
      ⟨hτ₁.1, hτ₁.2.trans hτ₂.1⟩).mp hlt1, le_max_left (fracBarHigh μ s β q) (fracHatHigh μ s q)]
/-- Global maximization of the fractional-moment worst-case competitive ratio on `(0, ∞)`:
the maximum is attained at `min (p̄_l, p̂_l)` or `max (p̄_h, p̂_h)`. -/
theorem fracCompRatio_exists_max_in_candidates :
    IsMaxOn (fracCompRatio μ s β q) (Ioi 0) (min (fracBarLow μ s q) (fracHatLow μ s q)) ∨
      IsMaxOn (fracCompRatio μ s β q) (Ioi 0) (max (fracBarHigh μ s β q) (fracHatHigh μ s q)) :=
  (fracCompRatio_global_max_aux hq hμ hμβ hs_lo hs_hi).1
/-- Every global maximizer of `fracCompRatio μ s β q` on `(0, ∞)` is either `min (p̄_l, p̂_l)` or
`max (p̄_h, p̂_h)`. -/
theorem fracCompRatio_isMaxOn_mem_candidates {p : ℝ} (hp : p ∈ Ioi 0)
    (hmax : IsMaxOn (fracCompRatio μ s β q) (Ioi 0) p) :
    p = min (fracBarLow μ s q) (fracHatLow μ s q) ∨
      p = max (fracBarHigh μ s β q) (fracHatHigh μ s q) :=
  (fracCompRatio_global_max_aux hq hμ hμβ hs_lo hs_hi).2 p hp hmax

end MainTheoremSection

end Papers.arxiv_2509_06619
