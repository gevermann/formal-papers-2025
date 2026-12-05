module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qing Zhu, Xian Yu, and Yu-Li Huang, "Distributionally Robust Optimization for Chemotherapy
Scheduling under Asymmetric and Multi-Modal Uncertainty", arXiv:2510.10953 (2025),
https://arxiv.org/abs/2510.10953. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2510.10953/README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Basic Cost, Semivariance Moments, and Mode Ambiguity Sets (`arXiv:2510.10953`)

Newsvendor idle/overtime cost, asymmetric semivariance moment parameters ($w_1, w_2, \beta$),
Assumption 1 (`IsAsymmetricMomentFeasible`), the mode ambiguity set ($U_l$), and the
Natarajan–Sim–Uichanco moment feasibility characterization (Proposition 2.1) for Zhu, Yu, and
Huang (`arXiv:2510.10953`).

## Main declarations

- **Newsvendor cost**: `newsvendorCost`, `convexOn_newsvendorCost_ξ`,
  `convexOn_newsvendorCost_t`, `newsvendorCost_nonneg`, `newsvendorCost_le_max_mul_abs`,
  `integrable_newsvendorCost`.
- **Semivariance parameters & Assumption 1**: `w1Val`, `w2Val`, `betaVal`,
  `IsAsymmetricMomentFeasible`, `w1Val_pos`, `w2Val_pos`, `betaVal_pos`,
  `neg_one_lt_of_isAsymmetricMomentFeasible`.
- **Mode ambiguity set ($U_l$) & Proposition 2.1**: `modeAmbiguitySet`,
  `integral_posPart_sq_eq_w1`, `integral_negPart_sq_eq_w2`, `integral_posPart_eq_negPart`,
  `mem_modeAmbiguitySet_iff_posPart_negPart`, `twoPointModeMeasure`,
  `nonempty_modeAmbiguitySet_Ici_iff`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec:problem section}`, `\label{eq:ul ambiguity set}`,
  `\label{ass: feasible assumption}`, lines 317–395): `newsvendorCost`, `modeAmbiguitySet`,
  `IsAsymmetricMomentFeasible`, `nonempty_modeAmbiguitySet_Ici_iff`.
- Appendix A.1–A.3 (`\label{pf:theorem 1}`, `\label{eq:new primal}`, lines 2864–2938):
  `w1Val`, `w2Val`, `betaVal`, `integral_posPart_sq_eq_w1`, `integral_negPart_sq_eq_w2`,
  `integral_posPart_eq_negPart`, `mem_modeAmbiguitySet_iff_posPart_negPart`.

-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Idle-and-Overtime Newsvendor Cost -/

section NewsvendorCost

/-- Piecewise-linear chemotherapy slot mismatch cost $q (\xi - t)^+ + b (t - \xi)^+$. -/
def newsvendorCost (b q t ξ : ℝ) : ℝ := q * max (ξ - t) 0 + b * max (t - ξ) 0

lemma newsvendorCost_def (b q t ξ : ℝ) :
    newsvendorCost b q t ξ = q * max (ξ - t) 0 + b * max (t - ξ) 0 := rfl

@[simp, grind =] lemma newsvendorCost_apply (b q t ξ : ℝ) :
    newsvendorCost b q t ξ = q * max (ξ - t) 0 + b * max (t - ξ) 0 := rfl

/-- Overtime-only simplification when `t ≤ ξ`. -/
theorem newsvendorCost_of_le {b q t ξ : ℝ} (h : t ≤ ξ) : newsvendorCost b q t ξ = q * (ξ - t) := by
  rw [newsvendorCost_def, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring

/-- Idle-time-only simplification when `ξ ≤ t`. -/
theorem newsvendorCost_of_ge {b q t ξ : ℝ} (h : ξ ≤ t) : newsvendorCost b q t ξ = b * (t - ξ) := by
  rw [newsvendorCost_def, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

/-- Zero mismatch cost when `ξ = t`. -/
theorem newsvendorCost_self (b q t : ℝ) : newsvendorCost b q t t = 0 := by simp

/-- Decomposition $q (\xi - t)^+ + b (t - \xi)^+ = b t + q \xi - (b + q) \min(t, \xi)$. -/
theorem newsvendorCost_eq_sub_min (b q t ξ : ℝ) :
    newsvendorCost b q t ξ = b * t + q * ξ - (b + q) * min t ξ := by
  rcases le_total t ξ with h | h
  · rw [newsvendorCost_of_le h, min_eq_left h]; ring
  · rw [newsvendorCost_of_ge h, min_eq_right h]; ring

/-- Representation of `newsvendorCost` as the maximum of two affine functions when `0 ≤ b + q`. -/
theorem newsvendorCost_eq_max {b q : ℝ} (hbq : 0 ≤ b + q) (t ξ : ℝ) :
    newsvendorCost b q t ξ = max (q * (ξ - t)) (b * (t - ξ)) := by
  rcases le_total t ξ with h | h
  · rw [newsvendorCost_of_le h]; exact (max_eq_left (by nlinarith)).symm
  · rw [newsvendorCost_of_ge h]; exact (max_eq_right (by nlinarith)).symm

/-- Nonnegativity of `newsvendorCost` for `0 ≤ b` and `0 ≤ q`. -/
theorem newsvendorCost_nonneg {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (t ξ : ℝ) :
    0 ≤ newsvendorCost b q t ξ := by rw [newsvendorCost_def]; positivity

/-- Upper bound `newsvendorCost b q t ξ ≤ max b q * |ξ - t|`. -/
theorem newsvendorCost_le_max_mul_abs (b q t ξ : ℝ) :
    newsvendorCost b q t ξ ≤ max b q * |ξ - t| := by
  rcases le_total t ξ with h | h
  · rw [newsvendorCost_of_le h, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right (le_max_right b q) (sub_nonneg.mpr h)
  · rw [newsvendorCost_of_ge h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right (le_max_left b q) (sub_nonneg.mpr h)

/-- `newsvendorCost b q t` is convex in `ξ` when `0 ≤ b` and `0 ≤ q`. -/
theorem convexOn_newsvendorCost_ξ {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (t : ℝ) :
    ConvexOn ℝ Set.univ (fun ξ ↦ newsvendorCost b q t ξ) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, newsvendorCost_apply]
  have h1 : max (u * x + v * y - t) 0 ≤ u * max (x - t) 0 + v * max (y - t) 0 := by
    rw [show u * x + v * y - t = u * (x - t) + v * (y - t) by linear_combination t * huv]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)) (by positivity)
  have h2 : max (t - (u * x + v * y)) 0 ≤ u * max (t - x) 0 + v * max (t - y) 0 := by
    rw [show t - (u * x + v * y) = u * (t - x) + v * (t - y) by linear_combination -t * huv]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)) (by positivity)
  nlinarith

/-- `newsvendorCost b q · ξ` is convex in `t` when `0 ≤ b` and `0 ≤ q`. -/
theorem convexOn_newsvendorCost_t {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (ξ : ℝ) :
    ConvexOn ℝ Set.univ (fun t ↦ newsvendorCost b q t ξ) := by
  rw [show (fun t ↦ newsvendorCost b q t ξ) = fun t ↦ newsvendorCost q b ξ t by
    ext t; simp [add_comm]]
  exact convexOn_newsvendorCost_ξ hq hb ξ

/-- Continuity of `newsvendorCost b q t` in `ξ`. -/
@[continuity, fun_prop]
theorem continuous_newsvendorCost_ξ (b q t : ℝ) : Continuous (fun ξ ↦ newsvendorCost b q t ξ) := by
  unfold newsvendorCost; fun_prop

/-- Continuity of `newsvendorCost b q · ξ` in `t`. -/
@[continuity, fun_prop]
theorem continuous_newsvendorCost_t (b q ξ : ℝ) : Continuous (fun t ↦ newsvendorCost b q t ξ) := by
  unfold newsvendorCost; fun_prop

private lemma integrable_posPart_of_integrable {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g μ)
    (hmeas : AEStronglyMeasurable (fun ξ ↦ max (g ξ) 0) μ) :
    Integrable (fun ξ ↦ max (g ξ) 0) μ :=
  hg.norm.mono' hmeas (Filter.Eventually.of_forall fun _ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _))

/-- Integrability of `newsvendorCost b q t` under any finite measure `μ` with `Integrable id μ`. -/
theorem integrable_newsvendorCost {μ : Measure ℝ} [IsFiniteMeasure μ] (hid : Integrable id μ)
    (b q t : ℝ) : Integrable (newsvendorCost b q t) μ :=
  ((integrable_posPart_of_integrable (hid.sub (integrable_const t)) (by fun_prop)).const_mul q).add
    ((integrable_posPart_of_integrable ((integrable_const t).sub hid) (by fun_prop)).const_mul b)

end NewsvendorCost

/-! ### 2. Semivariance Parameters and Asymmetric Moment Feasibility -/

section SemivarianceParameters

/-- Upper semivariance moment $w_1 = (1 + s) \sigma^2 / 2$. -/
noncomputable def w1Val (σ s : ℝ) : ℝ := (1 + s) * σ ^ 2 / 2

lemma w1Val_def (σ s : ℝ) : w1Val σ s = (1 + s) * σ ^ 2 / 2 := rfl

@[simp, grind =] lemma w1Val_apply (σ s : ℝ) : w1Val σ s = (1 + s) * σ ^ 2 / 2 := rfl

/-- Lower semivariance moment $w_2 = (1 - s) \sigma^2 / 2$. -/
noncomputable def w2Val (σ s : ℝ) : ℝ := (1 - s) * σ ^ 2 / 2

lemma w2Val_def (σ s : ℝ) : w2Val σ s = (1 - s) * σ ^ 2 / 2 := rfl

@[simp, grind =] lemma w2Val_apply (σ s : ℝ) : w2Val σ s = (1 - s) * σ ^ 2 / 2 := rfl

/-- Dimensionless parameter $\beta = 1 - (1 - s) \sigma^2 / (2 m^2)$. -/
noncomputable def betaVal (m σ s : ℝ) : ℝ := 1 - (1 - s) * σ ^ 2 / (2 * m ^ 2)

lemma betaVal_def (m σ s : ℝ) : betaVal m σ s = 1 - (1 - s) * σ ^ 2 / (2 * m ^ 2) := rfl

@[simp, grind =] lemma betaVal_apply (m σ s : ℝ) :
    betaVal m σ s = 1 - (1 - s) * σ ^ 2 / (2 * m ^ 2) := rfl

/-- `betaVal` expressed via `w2Val`: $\beta = 1 - w_2 / m^2$. -/
theorem betaVal_eq_one_sub_w2Val_div (m σ s : ℝ) : betaVal m σ s = 1 - w2Val σ s / m ^ 2 := by
  rw [betaVal_def, w2Val_def]; ring

/-- Assumption 1: $m > 0$, $\sigma > 0$, and $(\sigma^2 - m^2) / (\sigma^2 + m^2) \le s < 1$. -/
def IsAsymmetricMomentFeasible (m σ s : ℝ) : Prop :=
  0 < m ∧ 0 < σ ∧ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ≤ s ∧ s < 1

lemma isAsymmetricMomentFeasible_def (m σ s : ℝ) :
    IsAsymmetricMomentFeasible m σ s =
      (0 < m ∧ 0 < σ ∧ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ≤ s ∧ s < 1) := rfl

@[simp, grind =] lemma isAsymmetricMomentFeasible_iff {m σ s : ℝ} :
    IsAsymmetricMomentFeasible m σ s ↔
      0 < m ∧ 0 < σ ∧ (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) ≤ s ∧ s < 1 := .rfl

/-- Polynomial form $(1 - s) \sigma^2 \le (1 + s) m^2$ of the lower semivariance bound. -/
theorem one_sub_mul_sq_le_one_add_mul_sq {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) :
    (1 - s) * σ ^ 2 ≤ (1 + s) * m ^ 2 := by
  obtain ⟨hm, hσ, hs_lo, _⟩ := h
  linarith [(div_le_iff₀ (by positivity : 0 < σ ^ 2 + m ^ 2)).mp hs_lo]

/-- Every feasible asymmetric moment triple `(m, σ, s)` satisfies `-1 < s`. -/
theorem neg_one_lt_of_isAsymmetricMomentFeasible {m σ s : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) : -1 < s := by
  obtain ⟨hm, hσ, hs_lo, _⟩ := h
  exact (show -1 < (σ ^ 2 - m ^ 2) / (σ ^ 2 + m ^ 2) by
    rw [lt_div_iff₀ (by positivity)]; nlinarith).trans_le hs_lo

/-- Strict positivity of `w1Val σ s` under `IsAsymmetricMomentFeasible m σ s`. -/
theorem w1Val_pos {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) : 0 < w1Val σ s := by
  have hs : 0 < 1 + s := by linarith [neg_one_lt_of_isAsymmetricMomentFeasible h]
  have hσ : 0 < σ := h.2.1
  rw [w1Val_def]; positivity

/-- Strict positivity of `w2Val σ s` under `IsAsymmetricMomentFeasible m σ s`. -/
theorem w2Val_pos {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) : 0 < w2Val σ s := by
  obtain ⟨_, hσ, _, hs_hi⟩ := h
  have hs : 0 < 1 - s := by linarith
  rw [w2Val_def]; positivity

/-- Strict positivity of `betaVal m σ s` under `IsAsymmetricMomentFeasible m σ s`. -/
theorem betaVal_pos {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) : 0 < betaVal m σ s := by
  have hle := one_sub_mul_sq_le_one_add_mul_sq h
  obtain ⟨hm, _, _, hs_hi⟩ := h
  rw [betaVal_def, sub_pos, div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos hm]

/-- Upper bound `betaVal m σ s < 1` under `IsAsymmetricMomentFeasible m σ s`. -/
theorem betaVal_lt_one {m σ s : ℝ} (h : IsAsymmetricMomentFeasible m σ s) : betaVal m σ s < 1 := by
  obtain ⟨hm, hσ, _, hs_hi⟩ := h
  have hs : 0 < 1 - s := by linarith
  have hquot : 0 < (1 - s) * σ ^ 2 / (2 * m ^ 2) := by positivity
  rw [betaVal_def]; linarith

end SemivarianceParameters

/-! ### 3. Asymmetric Moment Mode Ambiguity Set ($U_l$) and Proposition 2.1 -/

section ModeAmbiguitySet

/-- Asymmetric moment-based mode ambiguity set $U_l$ of probability measures supported on $\Xi$
matching mean $m$, variance $\sigma^2$, and normalized semivariance $s$. -/
def modeAmbiguitySet (Ξ : Set ℝ) (m σ s : ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
    Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧ ∫ ξ, ξ ∂μ = m ∧
    ∫ ξ, (ξ - m) ^ 2 ∂μ = σ ^ 2 ∧
    ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ = s * σ ^ 2}

lemma modeAmbiguitySet_def (Ξ : Set ℝ) (m σ s : ℝ) :
    modeAmbiguitySet Ξ m σ s =
      {μ | IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
        Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧ ∫ ξ, ξ ∂μ = m ∧
        ∫ ξ, (ξ - m) ^ 2 ∂μ = σ ^ 2 ∧
        ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ = s * σ ^ 2} := rfl

@[simp, grind =] lemma mem_modeAmbiguitySet_iff {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ} :
    μ ∈ modeAmbiguitySet Ξ m σ s ↔
      IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
        Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧ ∫ ξ, ξ ∂μ = m ∧
        ∫ ξ, (ξ - m) ^ 2 ∂μ = σ ^ 2 ∧
        ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ - ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ = s * σ ^ 2 := .rfl

/-- Support monotonicity for `modeAmbiguitySet`. -/
theorem modeAmbiguitySet_mono_support {Ξ₁ Ξ₂ : Set ℝ} (h : Ξ₁ ⊆ Ξ₂) (m σ s : ℝ) :
    modeAmbiguitySet Ξ₁ m σ s ⊆ modeAmbiguitySet Ξ₂ m σ s :=
  fun _ ⟨hp, hsupp, hid, hsq, hm, hvar, hsemi⟩ ↦
    ⟨hp, measure_mono_null (Set.compl_subset_compl.mpr h) hsupp, hid, hsq, hm, hvar, hsemi⟩

private lemma posPart_sq_add_negPart_sq (ξ m : ℝ) :
    (max (ξ - m) 0) ^ 2 + (max (m - ξ) 0) ^ 2 = (ξ - m) ^ 2 := by
  rcases le_total m ξ with h | h <;>
    [rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)];
     rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]] <;> ring

private lemma posPart_sub_negPart (ξ m : ℝ) : max (ξ - m) 0 - max (m - ξ) 0 = ξ - m := by
  rcases le_total m ξ with h | h <;>
    [rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)];
     rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]] <;> ring

private lemma posPart_add_negPart (ξ m : ℝ) : max (ξ - m) 0 + max (m - ξ) 0 = |ξ - m| := by
  rcases le_total m ξ with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]; ring

private lemma integrable_posPart_sq_aux {μ : Measure ℝ} {m : ℝ}
    (hsq : Integrable (fun ξ ↦ (ξ - m) ^ 2) μ) :
    Integrable (fun ξ ↦ (max (ξ - m) 0) ^ 2) μ ∧ Integrable (fun ξ ↦ (max (m - ξ) 0) ^ 2) μ :=
  ⟨hsq.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [posPart_sq_add_negPart_sq ξ m, sq_nonneg (max (m - ξ) 0)]),
   hsq.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [posPart_sq_add_negPart_sq ξ m, sq_nonneg (max (ξ - m) 0)])⟩

/-- Integrability of `ξ ↦ max (ξ - m) 0` for `μ ∈ modeAmbiguitySet Ξ m σ s`. -/
theorem integrable_posPart_of_mem_modeAmbiguitySet {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : Integrable (fun ξ ↦ max (ξ - m) 0) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  exact integrable_posPart_of_integrable (hμ.2.2.1.sub (integrable_const m)) (by fun_prop)

/-- Integrability of `ξ ↦ max (m - ξ) 0` for `μ ∈ modeAmbiguitySet Ξ m σ s`. -/
theorem integrable_negPart_of_mem_modeAmbiguitySet {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : Integrable (fun ξ ↦ max (m - ξ) 0) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  exact integrable_posPart_of_integrable ((integrable_const m).sub hμ.2.2.1) (by fun_prop)

/-- Integrability of `ξ ↦ (max (ξ - m) 0) ^ 2` for `μ ∈ modeAmbiguitySet Ξ m σ s`. -/
theorem integrable_posPart_sq_of_mem_modeAmbiguitySet {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : Integrable (fun ξ ↦ (max (ξ - m) 0) ^ 2) μ :=
  (integrable_posPart_sq_aux hμ.2.2.2.1).1

/-- Integrability of `ξ ↦ (max (m - ξ) 0) ^ 2` for `μ ∈ modeAmbiguitySet Ξ m σ s`. -/
theorem integrable_negPart_sq_of_mem_modeAmbiguitySet {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : Integrable (fun ξ ↦ (max (m - ξ) 0) ^ 2) μ :=
  (integrable_posPart_sq_aux hμ.2.2.2.1).2

/-- Integrability of `newsvendorCost b q t` for `μ ∈ modeAmbiguitySet Ξ m σ s`. -/
theorem integrable_newsvendorCost_of_mem_modeAmbiguitySet {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) (b q t : ℝ) : Integrable (newsvendorCost b q t) μ := by
  have : IsProbabilityMeasure μ := hμ.1
  exact integrable_newsvendorCost hμ.2.2.1 b q t

private lemma integral_posPart_sq_add_negPart_sq {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) :
    ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ + ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ = σ ^ 2 := by
  rw [← integral_add (integrable_posPart_sq_of_mem_modeAmbiguitySet hμ)
    (integrable_negPart_sq_of_mem_modeAmbiguitySet hμ)]
  simp_rw [posPart_sq_add_negPart_sq]
  exact hμ.2.2.2.2.2.1

/-- Upper semivariance identity $\int ((\xi - m)^+)^2 \, d\mu = w_1$ for $\mu \in U_l$. -/
theorem integral_posPart_sq_eq_w1 {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ = w1Val σ s := by
  rw [w1Val_def]; linarith [integral_posPart_sq_add_negPart_sq hμ, hμ.2.2.2.2.2.2]

/-- Lower semivariance identity $\int ((m - \xi)^+)^2 \, d\mu = w_2$ for $\mu \in U_l$. -/
theorem integral_negPart_sq_eq_w2 {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ = w2Val σ s := by
  rw [w2Val_def]; linarith [integral_posPart_sq_add_negPart_sq hμ, hμ.2.2.2.2.2.2]

/-- First-order balance $\int (\xi - m)^+ \, d\mu = \int (m - \xi)^+ \, d\mu$ for $\mu \in U_l$. -/
theorem integral_posPart_eq_negPart {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ}
    (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : ∫ ξ, max (ξ - m) 0 ∂μ = ∫ ξ, max (m - ξ) 0 ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hid_fun : Integrable (fun ξ : ℝ ↦ ξ) μ := hμ.2.2.1
  have hsub : ∫ ξ, max (ξ - m) 0 ∂μ - ∫ ξ, max (m - ξ) 0 ∂μ = 0 := by
    rw [← integral_sub (integrable_posPart_of_mem_modeAmbiguitySet hμ)
      (integrable_negPart_of_mem_modeAmbiguitySet hμ)]
    simp_rw [posPart_sub_negPart]
    rw [integral_sub hid_fun (integrable_const m), integral_const, probReal_univ, one_smul,
      hμ.2.2.2.2.1, sub_self]
  linarith

/-- Split positive- and negative-part moment reformulation of `modeAmbiguitySet` (Appendix A.3). -/
theorem mem_modeAmbiguitySet_iff_posPart_negPart {Ξ : Set ℝ} {m σ s : ℝ} {μ : Measure ℝ} :
    μ ∈ modeAmbiguitySet Ξ m σ s ↔
      IsProbabilityMeasure μ ∧ μ Ξᶜ = 0 ∧ Integrable id μ ∧
        Integrable (fun ξ ↦ (ξ - m) ^ 2) μ ∧
        ∫ ξ, max (ξ - m) 0 ∂μ - ∫ ξ, max (m - ξ) 0 ∂μ = 0 ∧
        ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ = w1Val σ s ∧
        ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ = w2Val σ s := by
  refine ⟨fun hμ ↦ ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.1,
      sub_eq_zero.mpr (integral_posPart_eq_negPart hμ),
      integral_posPart_sq_eq_w1 hμ, integral_negPart_sq_eq_w2 hμ⟩, ?_⟩
  rintro ⟨hprob, hsupp, hid, hsq, hbal, hw1, hw2⟩
  have hid_fun : Integrable (fun ξ : ℝ ↦ ξ) μ := hid
  have hp1 : Integrable (fun ξ ↦ max (ξ - m) 0) μ :=
    integrable_posPart_of_integrable (hid_fun.sub (integrable_const m)) (by fun_prop)
  have hp2 : Integrable (fun ξ ↦ max (m - ξ) 0) μ :=
    integrable_posPart_of_integrable ((integrable_const m).sub hid_fun) (by fun_prop)
  obtain ⟨hs1, hs2⟩ := integrable_posPart_sq_aux hsq
  refine ⟨hprob, hsupp, hid, hsq, ?_, ?_, by rw [hw1, hw2, w1Val_def, w2Val_def]; ring⟩
  · rw [← integral_sub hp1 hp2] at hbal
    simp_rw [posPart_sub_negPart] at hbal
    rw [integral_sub hid_fun (integrable_const m), integral_const, probReal_univ, one_smul] at hbal
    linarith
  · rw [show ∫ ξ, (ξ - m) ^ 2 ∂μ = ∫ ξ, (max (ξ - m) 0) ^ 2 ∂μ + ∫ ξ, (max (m - ξ) 0) ^ 2 ∂μ by
      rw [← integral_add hs1 hs2]; simp_rw [posPart_sq_add_negPart_sq], hw1, hw2, w1Val_def,
      w2Val_def]
    ring

private lemma sq_integral_le_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ξ ↦ (f ξ) ^ 2) μ) :
    (∫ ξ, f ξ ∂μ) ^ 2 ≤ ∫ ξ, (f ξ) ^ 2 ∂μ := by
  let c : ℝ := ∫ ξ, f ξ ∂μ
  have hnn : 0 ≤ ∫ ξ, (f ξ - c) ^ 2 ∂μ := integral_nonneg fun ξ ↦ sq_nonneg (f ξ - c)
  have hlin : Integrable (fun ξ ↦ 2 * c * f ξ - c ^ 2) μ :=
    (hf.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  rw [show (fun ξ ↦ (f ξ - c) ^ 2) = fun ξ ↦ (f ξ) ^ 2 - (2 * c * f ξ - c ^ 2) by ext ξ; ring,
    integral_sub hf2 hlin, integral_sub (hf.const_mul (2 * c)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  change 0 ≤ ∫ ξ, (f ξ) ^ 2 ∂μ - (2 * c * c - c ^ 2) at hnn
  nlinarith

/-- Explicit two-point probability measure on `[0, ∞)` matching `(m, σ, s)` under Assumption 1. -/
noncomputable def twoPointModeMeasure (m σ s : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + s) / 2) • Measure.dirac (m - σ * Real.sqrt (1 - s) / Real.sqrt (1 + s)) +
    ENNReal.ofReal ((1 - s) / 2) • Measure.dirac (m + σ * Real.sqrt (1 + s) / Real.sqrt (1 - s))

lemma twoPointModeMeasure_def (m σ s : ℝ) :
    twoPointModeMeasure m σ s =
      ENNReal.ofReal ((1 + s) / 2) •
          Measure.dirac (m - σ * Real.sqrt (1 - s) / Real.sqrt (1 + s)) +
        ENNReal.ofReal ((1 - s) / 2) •
          Measure.dirac (m + σ * Real.sqrt (1 + s) / Real.sqrt (1 - s)) := rfl

private lemma integrable_twoPoint {p₁ p₂ ξ₁ ξ₂ : ℝ} (f : ℝ → ℝ) :
    Integrable f (ENNReal.ofReal p₁ • Measure.dirac ξ₁ + ENNReal.ofReal p₂ • Measure.dirac ξ₂) :=
  ((integrable_dirac (a := ξ₁) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (a := ξ₂) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoPoint {p₁ p₂ ξ₁ ξ₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (f : ℝ → ℝ) :
    ∫ ξ, f ξ ∂(ENNReal.ofReal p₁ • Measure.dirac ξ₁ + ENNReal.ofReal p₂ • Measure.dirac ξ₂) =
      p₁ * f ξ₁ + p₂ * f ξ₂ := by
  rw [integral_add_measure
      ((integrable_dirac (a := ξ₁) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (a := ξ₂) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂, smul_eq_mul, smul_eq_mul]

/-- `twoPointModeMeasure m σ s` lies in `modeAmbiguitySet (Set.Ici 0) m σ s` under Assumption 1. -/
theorem twoPointModeMeasure_mem_modeAmbiguitySet_Ici {m σ s : ℝ}
    (h : IsAsymmetricMomentFeasible m σ s) :
    twoPointModeMeasure m σ s ∈ modeAmbiguitySet (Set.Ici 0) m σ s := by
  have hs_lo : -1 < s := neg_one_lt_of_isAsymmetricMomentFeasible h
  have hpoly := one_sub_mul_sq_le_one_add_mul_sq h
  obtain ⟨hm, hσ, _, hs_hi⟩ := h
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  let p₁ : ℝ := (1 + s) / 2; let p₂ : ℝ := (1 - s) / 2
  let r₁ : ℝ := Real.sqrt (1 - s); let r₂ : ℝ := Real.sqrt (1 + s)
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos_of_pos h1m
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos_of_pos h1p
  have hr₁_sq : r₁ ^ 2 = 1 - s := Real.sq_sqrt h1m.le
  have hr₂_sq : r₂ ^ 2 = 1 + s := Real.sq_sqrt h1p.le
  let a : ℝ := σ * r₁ / r₂; let b : ℝ := σ * r₂ / r₁
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have ha_le_m : a ≤ m := by
    have hsq_le : (σ * r₁) ^ 2 ≤ (m * r₂) ^ 2 := by
      calc (σ * r₁) ^ 2 = (1 - s) * σ ^ 2 := by rw [mul_pow, hr₁_sq]; ring
        _ ≤ (1 + s) * m ^ 2 := hpoly
        _ = (m * r₂) ^ 2 := by rw [mul_pow, hr₂_sq]; ring
    have hmul : a * r₂ ≤ m * r₂ := by
      rw [show a * r₂ = σ * r₁ by dsimp [a]; field_simp [hr₂_pos.ne']]
      exact le_of_sq_le_sq hsq_le (by positivity)
    exact le_of_mul_le_mul_right hmul hr₂_pos
  let ξ₁ : ℝ := m - a; let ξ₂ : ℝ := m + b
  have hξ₁_nn : 0 ≤ ξ₁ := sub_nonneg.mpr ha_le_m
  have hξ₂_nn : 0 ≤ ξ₂ := by dsimp [ξ₂]; positivity
  have hp₁_nn : 0 ≤ p₁ := by dsimp [p₁]; positivity
  have hp₂_nn : 0 ≤ p₂ := by dsimp [p₂]; positivity
  change (ENNReal.ofReal p₁ • Measure.dirac ξ₁ + ENNReal.ofReal p₂ • Measure.dirac ξ₂) ∈
    modeAmbiguitySet (Set.Ici 0) m σ s
  rw [mem_modeAmbiguitySet_iff]
  refine ⟨⟨?_⟩, ?_, integrable_twoPoint id, integrable_twoPoint (fun ξ ↦ (ξ - m) ^ 2), ?_, ?_, ?_⟩
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add hp₁_nn hp₂_nn]
    rw [show p₁ + p₂ = 1 by dsimp [p₁, p₂]; ring, ENNReal.ofReal_one]
  · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ici.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show ξ₁ ∈ Set.Ici 0 from hξ₁_nn)),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show ξ₂ ∈ Set.Ici 0 from hξ₂_nn)),
      smul_zero, add_zero]
  · rw [integral_twoPoint hp₁_nn hp₂_nn (fun ξ ↦ ξ)]; dsimp [p₁, p₂, ξ₁, ξ₂, a, b]
    rw [← hr₂_sq, ← hr₁_sq, show (r₂ ^ 2 / 2) * (m - σ * r₁ / r₂) +
        (r₁ ^ 2 / 2) * (m + σ * r₂ / r₁) = ((r₂ ^ 2 + r₁ ^ 2) / 2) * m by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring, hr₂_sq, hr₁_sq]; ring
  · rw [integral_twoPoint hp₁_nn hp₂_nn (fun ξ ↦ (ξ - m) ^ 2), show ξ₁ - m = -a by dsimp [ξ₁]; ring,
      show ξ₂ - m = b by dsimp [ξ₂]; ring]
    dsimp [p₁, p₂, a, b]
    rw [← hr₂_sq, ← hr₁_sq, show (r₂ ^ 2 / 2) * (-(σ * r₁ / r₂)) ^ 2 +
        (r₁ ^ 2 / 2) * (σ * r₂ / r₁) ^ 2 = ((r₂ ^ 2 + r₁ ^ 2) / 2) * σ ^ 2 by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring, hr₂_sq, hr₁_sq]; ring
  · rw [integral_twoPoint hp₁_nn hp₂_nn (fun ξ ↦ (max (ξ - m) 0) ^ 2),
      integral_twoPoint hp₁_nn hp₂_nn (fun ξ ↦ (max (m - ξ) 0) ^ 2),
      show max (ξ₁ - m) 0 = 0 from max_eq_right (by dsimp [ξ₁]; linarith),
      show max (ξ₂ - m) 0 = b by rw [show ξ₂ - m = b by dsimp [ξ₂]; ring, max_eq_left hb_pos.le],
      show max (m - ξ₁) 0 = a by rw [show m - ξ₁ = a by dsimp [ξ₁]; ring, max_eq_left ha_pos.le],
      show max (m - ξ₂) 0 = 0 from max_eq_right (by dsimp [ξ₂]; linarith)]
    dsimp [p₁, p₂, a, b]
    rw [← hr₂_sq, ← hr₁_sq, show ((r₂ ^ 2 / 2) * 0 ^ 2 + (r₁ ^ 2 / 2) * (σ * r₂ / r₁) ^ 2) -
        ((r₂ ^ 2 / 2) * (σ * r₁ / r₂) ^ 2 + (r₁ ^ 2 / 2) * 0 ^ 2) =
        ((r₂ ^ 2 - r₁ ^ 2) / 2) * σ ^ 2 by
      field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring, hr₂_sq, hr₁_sq]; ring

private lemma integral_negPart_pos_of_mem_modeAmbiguitySet {Ξ : Set ℝ} {m σ s : ℝ} (hσ : 0 < σ)
    {μ : Measure ℝ} (hμ : μ ∈ modeAmbiguitySet Ξ m σ s) : 0 < ∫ ξ, max (m - ξ) 0 ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hg₁ := integrable_posPart_of_mem_modeAmbiguitySet hμ
  have hg₂ := integrable_negPart_of_mem_modeAmbiguitySet hμ
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ le_max_right _ _) fun hd0 ↦ ?_
  have habs_eq : (fun ξ ↦ |ξ - m|) = fun ξ ↦ max (ξ - m) 0 + max (m - ξ) 0 :=
    funext fun ξ ↦ (posPart_add_negPart ξ m).symm
  have habs_int : Integrable (fun ξ ↦ |ξ - m|) μ := habs_eq ▸ (hg₁.add hg₂)
  have habs_zero : ∫ ξ, |ξ - m| ∂μ = 0 := by
    rw [habs_eq, integral_add hg₁ hg₂, integral_posPart_eq_negPart hμ, ← hd0, add_zero]
  have hae_abs : (fun ξ ↦ |ξ - m|) =ᶠ[ae μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      habs_int).mp habs_zero
  have hae_sq : (fun ξ ↦ (ξ - m) ^ 2) =ᶠ[ae μ] (fun _ ↦ 0) :=
    hae_abs.mono fun ξ hξ ↦ by simp [abs_eq_zero.mp hξ]
  have hvar0 : ∫ ξ, (ξ - m) ^ 2 ∂μ = 0 := by rw [integral_congr_ae hae_sq, integral_zero]
  exact (sq_pos_of_pos hσ).ne' (hμ.2.2.2.2.2.1.symm.trans hvar0)

/-- Proposition 2.1 of Natarajan–Sim–Uichanco (2018): for $m > 0$ and $\sigma > 0$,
`modeAmbiguitySet (Set.Ici 0) m σ s` is nonempty iff `IsAsymmetricMomentFeasible m σ s`. -/
theorem nonempty_modeAmbiguitySet_Ici_iff {m σ s : ℝ} (hm : 0 < m) (hσ : 0 < σ) :
    (modeAmbiguitySet (Set.Ici 0) m σ s).Nonempty ↔ IsAsymmetricMomentFeasible m σ s := by
  refine ⟨?_, fun h ↦ ⟨twoPointModeMeasure m σ s, twoPointModeMeasure_mem_modeAmbiguitySet_Ici h⟩⟩
  rintro ⟨μ, hμ⟩
  have : IsProbabilityMeasure μ := hμ.1
  let g₁ : ℝ → ℝ := fun ξ ↦ max (ξ - m) 0; let g₂ : ℝ → ℝ := fun ξ ↦ max (m - ξ) 0
  have hg₁_int : Integrable g₁ μ := integrable_posPart_of_mem_modeAmbiguitySet hμ
  have hg₂_int : Integrable g₂ μ := integrable_negPart_of_mem_modeAmbiguitySet hμ
  have hg₁_sq : Integrable (fun ξ ↦ (g₁ ξ) ^ 2) μ :=
    integrable_posPart_sq_of_mem_modeAmbiguitySet hμ
  have hg₂_sq : Integrable (fun ξ ↦ (g₂ ξ) ^ 2) μ :=
    integrable_negPart_sq_of_mem_modeAmbiguitySet hμ
  let d : ℝ := ∫ ξ, g₂ ξ ∂μ
  have hd_pos : 0 < d := integral_negPart_pos_of_mem_modeAmbiguitySet hσ hμ
  have hd_eq : ∫ ξ, g₁ ξ ∂μ = d := integral_posPart_eq_negPart hμ
  have hw1_eq : ∫ ξ, (g₁ ξ) ^ 2 ∂μ = w1Val σ s := integral_posPart_sq_eq_w1 hμ
  have hw2_eq : ∫ ξ, (g₂ ξ) ^ 2 ∂μ = w2Val σ s := integral_negPart_sq_eq_w2 hμ
  have hs_lt_one : s < 1 := by
    have hw2_pos : 0 < w2Val σ s :=
      lt_of_lt_of_le (sq_pos_of_pos hd_pos) (hw2_eq ▸ sq_integral_le_integral_sq hg₂_int hg₂_sq)
    rw [w2Val_def] at hw2_pos; nlinarith [sq_pos_of_pos hσ]
  let A : Set ℝ := Set.Ici m; let B : Set ℝ := Set.Iio m; let p : ℝ := μ.real A
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hpB_eq : μ.real B = 1 - p := by
    have hsum := measureReal_union (μ := μ)
      (Set.Ici_disjoint_Iio le_rfl : Disjoint A B) measurableSet_Iio
    rw [Set.Ici_union_Iio, probReal_univ] at hsum; linarith
  have hd_sq_le_pw1 : d ^ 2 ≤ p * w1Val σ s := by
    have hquad : ∀ u : ℝ, 0 ≤ w1Val σ s - 2 * u * d + u ^ 2 * p := fun u ↦ by
      have hind : Integrable (A.indicator (fun _ : ℝ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Ici
      have hfn : (fun ξ ↦ A.indicator (fun ξ ↦ (g₁ ξ - u) ^ 2) ξ) =
          fun ξ ↦ (g₁ ξ) ^ 2 - (2 * u * g₁ ξ - u ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ξ) := by
        ext ξ
        by_cases hξ : m ≤ ξ
        · simp only [Set.indicator_of_mem (show ξ ∈ A from hξ)]; ring
        · simp [Set.indicator_of_notMem (show ξ ∉ A from hξ),
            show g₁ ξ = 0 from max_eq_right (by linarith)]
      have hnn : 0 ≤ ∫ ξ, A.indicator (fun ξ ↦ (g₁ ξ - u) ^ 2) ξ ∂μ :=
        integral_nonneg fun ξ ↦ by by_cases hξ : ξ ∈ A <;> simp [hξ, sq_nonneg]
      have hlin : Integrable (fun ξ ↦ 2 * u * g₁ ξ - u ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ξ) μ :=
        (hg₁_int.const_mul (2 * u)).sub (hind.const_mul (u ^ 2))
      rw [hfn, integral_sub hg₁_sq hlin,
        integral_sub (hg₁_int.const_mul (2 * u)) (hind.const_mul (u ^ 2)), integral_const_mul,
        integral_const_mul, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one,
        hw1_eq, hd_eq] at hnn
      linarith
    rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · exfalso
      have hq := hquad (w1Val σ s / (2 * d) + 1)
      have hp_zero : p = 0 := hp0.symm
      rw [hp_zero, mul_zero, add_zero, show 2 * (w1Val σ s / (2 * d) + 1) * d = w1Val σ s + 2 * d by
        field_simp [hd_pos.ne']] at hq
      linarith
    · have hq := mul_nonneg hp_pos.le (hquad (d / p))
      have hp_ne : p ≠ 0 := hp_pos.ne'
      rw [show p * (w1Val σ s - 2 * (d / p) * d + (d / p) ^ 2 * p) = p * w1Val σ s - d ^ 2 by
        field_simp [hp_ne]; ring] at hq
      linarith
  have hae_nn : ∀ᵐ ξ ∂μ, 0 ≤ ξ := by rw [ae_iff]; convert hμ.2.1 using 2; ext ξ; simp
  have hw2_le_md : w2Val σ s ≤ m * d := by
    rw [← hw2_eq, ← integral_const_mul m g₂]
    exact integral_mono_ae hg₂_sq (hg₂_int.const_mul m) (hae_nn.mono fun ξ hξ ↦ by
      nlinarith [show 0 ≤ g₂ ξ from le_max_right _ _,
        show g₂ ξ ≤ m from max_le (by linarith) hm.le])
  have hw2_le_q_m2 : w2Val σ s ≤ (1 - p) * m ^ 2 := by
    rw [← hw2_eq, ← hpB_eq]
    have hindB : Integrable (B.indicator (fun _ : ℝ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    calc ∫ ξ, (g₂ ξ) ^ 2 ∂μ
        ≤ ∫ ξ, m ^ 2 * B.indicator (fun _ ↦ (1 : ℝ)) ξ ∂μ :=
          integral_mono_ae hg₂_sq (hindB.const_mul (m ^ 2)) (hae_nn.mono fun ξ hξ ↦ by
            by_cases hlt : ξ < m
            · simp only [Set.indicator_of_mem (show ξ ∈ B from hlt), mul_one,
                show g₂ ξ = m - ξ from max_eq_left (by linarith)]; nlinarith
            · simp [Set.indicator_of_notMem (show ξ ∉ B from hlt),
                show g₂ ξ = 0 from max_eq_right (by linarith)])
      _ = (μ.real B) * m ^ 2 := by
        rw [integral_const_mul, integral_indicator_const _ measurableSet_Iio, smul_eq_mul, mul_one,
          mul_comm]
  have hw1_nn : 0 ≤ w1Val σ s := hw1_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hw2_nn : 0 ≤ w2Val σ s := hw2_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hw2_sq : w2Val σ s ^ 2 ≤ m ^ 2 * (p * w1Val σ s) :=
    (sq_le_sq' (by nlinarith) hw2_le_md).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hd_sq_le_pw1 (sq_nonneg m))
  have hcomb : w2Val σ s * (w1Val σ s + w2Val σ s) ≤ m ^ 2 * w1Val σ s := by
    nlinarith [mul_le_mul_of_nonneg_left hw2_le_q_m2 hw1_nn]
  rw [w1Val_def, w2Val_def] at hcomb
  exact ⟨hm, hσ, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_pos_of_pos hσ]), hs_lt_one⟩

end ModeAmbiguitySet

end Papers.arxiv_2510_10953
