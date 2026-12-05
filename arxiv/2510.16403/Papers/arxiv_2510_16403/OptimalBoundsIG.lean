module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tan-Phuc Nguyen, Thai-Hung Nguyen,
   Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, Trung-Hieu Huynh, "Applications of optimal error
   bounds for some generalized two-step iterative processes in Banach spaces", arXiv:2510.16403
   (v1), https://arxiv.org/abs/2510.16403. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16403.AnalysisLemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Optimal Error Bounds and Convergence for Generalized Ishikawa Iteration (IG)

Formalization of Section 3.1 of `OEB-2024-final.tex` (`arXiv:2510.16403v1`, lines 168–284),
establishing optimal upper and lower error bounds and convergence criteria for `(IG)` in real
normed spaces under standard Lean axioms.

## Main declarations

- `IsAdmissibleIG`, `isAdmissibleIG_def`, `isAdmissibleIG_iff`: admissibility predicate for `(IG)`.
- `upperBoundIG_factor_mem_Icc`, `upperBoundIG_nonneg`, `upperBoundIG_le_one`,
  `norm_krasnoselskiiAvg_sub_fixedPt_le`, `norm_ishikawaIterIG_succ_sub_fixedPt_le`,
  `ishikawaIterIG_norm_sub_le_upperBoundIG`, `ishikawaIterIG_norm_sub_le_upperBoundIG_of_alpha`,
  `isUpperErrorBound_upperBoundIG`, `isOptimalUpperErrorBound_upperBoundIG`,
  `tendsto_upperBoundIG_zero_of_not_summable`, `tendsto_upperBoundIG_zero_iff`,
  `tendsto_upperBoundIG_zero_iff_of_mem_Ioo`, `tendsto_upperBoundIG_zero_iff_or_exists_zero`,
  `theorem_3_3_zero_factor_counterexample`: Theorem 3.3 (`\label{theo-U-IG}`).
- `lowerBoundIG_factor_pos_and_le`, `lowerBoundIG_pos`, `lowerBoundIG_nonneg`,
  `lowerBoundG_IG_pos`, `lowerBoundG_IG_nonneg`, `le_norm_krasnoselskiiAvg_sub_fixedPt`,
  `le_norm_ishikawaIterIG_succ_sub_fixedPt_of_nonneg`, `le_norm_ishikawaIterIG_succ_sub_fixedPt`,
  `lowerBoundG_mul_le_ishikawaIterIG_norm_sub_of_nonneg`,
  `lowerBoundG_mul_le_ishikawaIterIG_norm_sub`, `isLowerErrorBound_lowerBoundG_of_IG`,
  `lowerBoundIG_mul_le_ishikawaIterIG_norm_sub`, `isLowerErrorBound_lowerBoundIG`,
  `isOptimalLowerErrorBound_lowerBoundIG`, `theorem_3_4_counterexample_of_lt`,
  `tendsto_lowerBoundIG_zero_of_lt_one`, `tendsto_lowerBoundIG_zero_iff_of_eq_one`: Theorem 3.4
  (`\label{theo-L-IG}`).
- `tendsto_ishikawaIterIG_of_not_summable`: Corollary 3.5 (`\label{cor-IG}`).

## Source correspondence

- `OEB-2024-final.tex` §3.1 (`\label{theo-U-IG}`, lines 176–222): Theorem 3.3. The equivalence
  `\eqref{iff-Un-IG}` requires nonvanishing step factors (e.g. $\alpha_1, \alpha_2 \in (0, 1)$,
  proved in `tendsto_upperBoundIG_zero_iff_of_mem_Ioo` and `tendsto_upperBoundIG_zero_iff`). When a
  step factor vanishes (e.g. $\alpha_1 = 0, \alpha_2 = 1, a_k = 0, b_0 = 0, b_{k+1} = 1$),
  $\mathcal{U}_n^{IG} = 0$ while the series converges (`theorem_3_3_zero_factor_counterexample`);
  `tendsto_upperBoundIG_zero_iff_or_exists_zero` gives the unconditional equivalence.
- `OEB-2024-final.tex` §3.1 (`\label{theo-L-IG}`, lines 224–279): Theorem 3.4. Bounding
  $-a_n \|T_1(x_n) - T_1(x^*)\|$ (line 243) uses $\alpha_1$ rather than $\kappa_1$, yielding
  $[1 - (1 + \alpha_1) a_k]$ (`lowerBoundG 1 κ₁ α₁ α₂`) for general $\kappa_1 \le \alpha_1$ and
  specializing to $\mathcal{L}_n^{IG}$ when $\alpha_1 = \kappa_1$ (in particular $\kappa_1 = 1$);
  `theorem_3_4_counterexample_of_lt` refutes both `IsLowerErrorBound` and
  `IsOptimalLowerErrorBound` for $\mathcal{L}_n^{IG}$ when $\kappa_1 < \alpha_1$.
- `OEB-2024-final.tex` §3.1 (`\label{cor-IG}`, lines 280–283): Corollary 3.5.
-/

public section

namespace Papers.arxiv_2510_16403

open Filter Function Set
open scoped BigOperators Topology

section AdmissibleIG
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Admissibility predicate for a configuration $(\Omega, T_1, T_2, x^*, x_0)$ of `(IG)`. -/
def IsAdmissibleIG (κ₁ α₁ κ₂ α₂ : ℝ) (cfg : Set X × (X → X) × (X → X) × X × X) : Prop :=
  let ⟨Ω, T₁, T₂, xStar, x₀⟩ := cfg
  IsClosed Ω ∧ Convex ℝ Ω ∧
    IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁ ∧ IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂ ∧
    xStar ∈ Ω ∧ IsFixedPt T₁ xStar ∧ IsFixedPt T₂ xStar ∧ x₀ ∈ Ω

/-- Definitional equality for `IsAdmissibleIG`. -/
theorem isAdmissibleIG_def (κ₁ α₁ κ₂ α₂ : ℝ) (cfg : Set X × (X → X) × (X → X) × X × X) :
    IsAdmissibleIG κ₁ α₁ κ₂ α₂ cfg = (let ⟨Ω, T₁, T₂, xStar, x₀⟩ := cfg
      IsClosed Ω ∧ Convex ℝ Ω ∧ IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁ ∧
        IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂ ∧
        xStar ∈ Ω ∧ IsFixedPt T₁ xStar ∧ IsFixedPt T₂ xStar ∧ x₀ ∈ Ω) := by
  rcases cfg with ⟨Ω, T₁, T₂, xStar, x₀⟩; rfl

/-- Unfolding equivalence for `IsAdmissibleIG`. -/
@[simp, grind =]
theorem isAdmissibleIG_iff {κ₁ α₁ κ₂ α₂ : ℝ} {Ω : Set X} {T₁ T₂ : X → X} {xStar x₀ : X} :
    IsAdmissibleIG κ₁ α₁ κ₂ α₂ (Ω, T₁, T₂, xStar, x₀) ↔
      IsClosed Ω ∧ Convex ℝ Ω ∧ IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁ ∧
        IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂ ∧
        xStar ∈ Ω ∧ IsFixedPt T₁ xStar ∧ IsFixedPt T₂ xStar ∧ x₀ ∈ Ω := Iff.rfl

private lemma isAdmissibleIG_smul_closedBall {κ₁ α₁ κ₂ α₂ c₁ c₂ : ℝ}
    (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hκ₁α₁ : κ₁ ≤ α₁)
    (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) (hκ₂α₂ : κ₂ ≤ α₂)
    (hc₁_lo : κ₁ ≤ |c₁|) (hc₁_hi : |c₁| ≤ α₁) (hc₂_lo : κ₂ ≤ |c₂|) (hc₂_hi : |c₂| ≤ α₂)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.closedBall (0 : X) (1 / 4)) :
    IsAdmissibleIG κ₁ α₁ κ₂ α₂
      (Metric.closedBall (0 : X) (1 / 2), fun x ↦ c₁ • x, fun x ↦ c₂ • x, 0, x₀) := by
  rw [isAdmissibleIG_iff]
  refine ⟨Metric.isClosed_closedBall, convex_closedBall (0 : X) (1 / 2),
    isKappaAlphaNonexpansiveOn_smul_closedBall hκ₁.1 hκ₁α₁ hα₁.2 (by norm_num) hc₁_lo hc₁_hi,
    isKappaAlphaNonexpansiveOn_smul_closedBall hκ₂.1 hκ₂α₂ hα₂.2 (by norm_num) hc₂_lo hc₂_hi,
    Metric.mem_closedBall_self (by norm_num), by simp [IsFixedPt], by simp [IsFixedPt],
    Metric.closedBall_subset_closedBall (by norm_num) hx₀⟩

end AdmissibleIG

section UpperBoundIG

/-- Each step factor of `upperBoundIG` lies in $[0, 1]$ when $\alpha_1, \alpha_2, a_k, b_k \in
[0, 1]$. -/
theorem upperBoundIG_factor_mem_Icc {α₁ α₂ ak bk : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    (hak : ak ∈ Icc (0 : ℝ) 1) (hbk : bk ∈ Icc (0 : ℝ) 1) :
    (1 - (1 - α₁) * ak) * (α₁ + (α₂ - α₁) * bk) ∈ Icc (0 : ℝ) 1 := by
  have h1_nn : 0 ≤ 1 - (1 - α₁) * ak := by nlinarith [hα₁.1, hα₁.2, hak.1, hak.2]
  have h2_nn : 0 ≤ α₁ + (α₂ - α₁) * bk := by nlinarith [hα₁.1, hα₂.1, hbk.1, hbk.2]
  exact ⟨mul_nonneg h1_nn h2_nn, (mul_le_mul (by nlinarith [hα₁.2, hak.1])
    (by nlinarith [hα₁.2, hα₂.2, hbk.1, hbk.2]) h2_nn zero_le_one).trans (one_mul 1).le⟩

/-- Nonnegativity of `upperBoundIG`. -/
theorem upperBoundIG_nonneg {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ upperBoundIG α₁ α₂ a b n := by
  rw [upperBoundIG_def]
  exact Finset.prod_nonneg fun k _ ↦ (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha k) (hb k)).1

/-- Upper bound `upperBoundIG α₁ α₂ a b n ≤ 1`. -/
theorem upperBoundIG_le_one {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    upperBoundIG α₁ α₂ a b n ≤ 1 := by
  induction n with
  | zero =>
    rw [upperBoundIG_def, Finset.range_one, Finset.prod_singleton]
    exact (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha 0) (hb 0)).2
  | succ n ih =>
    have hfac := upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha (n + 1)) (hb (n + 1))
    rw [upperBoundIG_def, Finset.prod_range_succ, ← upperBoundIG_def]
    exact (mul_le_mul ih hfac.2 hfac.1 zero_le_one).trans (one_mul 1).le

section NormedSpaceUpper
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fixed-point distance upper bound for one Krasnoselskii averaging step. -/
theorem norm_krasnoselskiiAvg_sub_fixedPt_le {Ω : Set X} {κ₁ α₁ : ℝ} {T₁ : X → X}
    (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ξ : X} (hξ : ξ ∈ Ω) :
    ‖krasnoselskiiAvg t T₁ ξ - xStar‖ ≤ (1 - (1 - α₁) * t) * ‖ξ - xStar‖ := by
  have htri := norm_add_le ((1 - t) • (ξ - xStar)) (t • (T₁ ξ - xStar))
  rw [show (1 - t) • (ξ - xStar) + t • (T₁ ξ - xStar) = krasnoselskiiAvg t T₁ ξ - xStar by
      rw [krasnoselskiiAvg_apply]; module,
    norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1] at htri
  nlinarith [ht.1, (hT₁.bounds_fixedPt hxStarΩ hxStar₁ hξ).2]

/-- One-step fixed-point distance contraction for `(IG)`. -/
theorem norm_ishikawaIterIG_succ_sub_fixedPt_le {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar)
    (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      ((1 - (1 - α₁) * a n) * (α₁ + (α₂ - α₁) * b n)) *
        ‖ishikawaIterIG T₁ T₂ a b x₀ n - xStar‖ := by
  set xn := ishikawaIterIG T₁ T₂ a b x₀ n
  set yn := krasnoselskiiAvg (a n) T₁ xn
  have hxn : xn ∈ Ω := ishikawaIterIG_mem hΩ hT₁.mapsTo hT₂.mapsTo ha hb hx₀ n
  have hyn : yn ∈ Ω := mapsTo_krasnoselskiiAvg hΩ hT₁.mapsTo (ha n) hxn
  have hy_bound := norm_krasnoselskiiAvg_sub_fixedPt_le hT₁ hxStarΩ hxStar₁ (ha n) hxn
  have htri := norm_add_le ((1 - b n) • (T₁ yn - xStar)) (b n • (T₂ yn - xStar))
  rw [show (1 - b n) • (T₁ yn - xStar) + b n • (T₂ yn - xStar) =
      ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar by rw [ishikawaIterIG_succ]; module,
    norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hb n).2),
    Real.norm_of_nonneg (hb n).1] at htri
  have hcombo_nn : 0 ≤ α₁ + (α₂ - α₁) * b n := by
    nlinarith [hT₁.nonneg_kappa, hT₁.kappa_le_alpha, hT₂.nonneg_kappa, hT₂.kappa_le_alpha,
      (hb n).1, (hb n).2]
  rw [mul_comm (1 - (1 - α₁) * a n), mul_assoc]
  exact (show ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      (α₁ + (α₂ - α₁) * b n) * ‖yn - xStar‖ by
      nlinarith [(hb n).1, (hb n).2, (hT₁.bounds_fixedPt hxStarΩ hxStar₁ hyn).2,
        (hT₂.bounds_fixedPt hxStarΩ hxStar₂ hyn).2]).trans
    (mul_le_mul_of_nonneg_left hy_bound hcombo_nn)

/-- Upper error bound inequality $\|x_{n+1} - x^*\| \le \mathcal{U}_n^{IG} \|x_0 - x^*\|$ for
`(IG)`. -/
theorem ishikawaIterIG_norm_sub_le_upperBoundIG {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar)
    (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      upperBoundIG α₁ α₂ a b n * ‖x₀ - xStar‖ := by
  induction n with
  | zero =>
    rw [upperBoundIG_def, Finset.range_one, Finset.prod_singleton]
    simpa [ishikawaIterIG_zero] using
      norm_ishikawaIterIG_succ_sub_fixedPt_le hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ 0
  | succ n ih =>
    have hfac_nn := (upperBoundIG_factor_mem_Icc
      ⟨hT₁.nonneg_kappa.trans hT₁.kappa_le_alpha, hT₁.alpha_le_one⟩
      ⟨hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha, hT₂.alpha_le_one⟩ (ha (n + 1)) (hb (n + 1))).1
    rw [upperBoundIG_def, Finset.prod_range_succ, ← upperBoundIG_def]
    exact (norm_ishikawaIterIG_succ_sub_fixedPt_le hΩ hT₁ hT₂ ha hb
      hxStarΩ hxStar₁ hxStar₂ hx₀ (n + 1)).trans
      ((mul_le_mul_of_nonneg_left ih hfac_nn).trans_eq (by ring))

/-- Upper error bound inequality for `(IG)` with $\alpha$-nonexpansive operators. -/
theorem ishikawaIterIG_norm_sub_le_upperBoundIG_of_alpha {Ω : Set X} {α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤ upperBoundIG α₁ α₂ a b n * ‖x₀ - xStar‖ := by
  rw [isAlphaNonexpansiveOn_def] at hT₁ hT₂
  exact ishikawaIterIG_norm_sub_le_upperBoundIG hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ n

/-- `upperBoundIG α₁ α₂ a b` is a valid upper error bound for `(IG)`. -/
theorem isUpperErrorBound_upperBoundIG {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar)
    (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    IsUpperErrorBound (upperBoundIG α₁ α₂ a b) (ishikawaIterIG T₁ T₂ a b x₀) xStar :=
  (isUpperErrorBound_iff).mpr ⟨upperBoundIG_nonneg
    ⟨hT₁.nonneg_kappa.trans hT₁.kappa_le_alpha, hT₁.alpha_le_one⟩
    ⟨hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha, hT₂.alpha_le_one⟩ ha hb, fun n ↦ by
    rw [ishikawaIterIG_zero]
    exact ishikawaIterIG_norm_sub_le_upperBoundIG hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ n⟩

end NormedSpaceUpper

/-- Optimality of `upperBoundIG α₁ α₂ a b` over admissible `(IG)` configurations in any nontrivial
real normed space $X$. -/
theorem isOptimalUpperErrorBound_upperBoundIG {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {κ₁ α₁ κ₂ α₂ : ℝ}
    (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hκ₁α₁ : κ₁ ≤ α₁)
    (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) (hκ₂α₂ : κ₂ ≤ α₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    IsOptimalUpperErrorBound (IsAdmissibleIG (X := X) κ₁ α₁ κ₂ α₂)
      (fun cfg : Set X × (X → X) × (X → X) × X × X ↦
        ishikawaIterIG cfg.2.1 cfg.2.2.1 a b cfg.2.2.2.2)
      (fun cfg ↦ cfg.2.2.2.1) (upperBoundIG α₁ α₂ a b) := by
  obtain ⟨x₀, hx₀_ball, hx₀_ne, _⟩ :=
    exists_mem_closedBall_norm_eq (X := X) (r := 1 / 4) (by norm_num)
  rw [isOptimalUpperErrorBound_iff]
  refine ⟨fun cfg hcfg ↦ ?_,
    (Metric.closedBall (0 : X) (1 / 2), fun x ↦ α₁ • x, fun x ↦ α₂ • x, 0, x₀),
    isAdmissibleIG_smul_closedBall hκ₁ hα₁ hκ₁α₁ hκ₂ hα₂ hκ₂α₂
      (hκ₁α₁.trans (le_abs_self α₁)) (abs_of_nonneg (hκ₁.1.trans hκ₁α₁)).le
      (hκ₂α₂.trans (le_abs_self α₂)) (abs_of_nonneg (hκ₂.1.trans hκ₂α₂)).le hx₀_ball,
    by simpa [ishikawaIterIG_zero] using hx₀_ne, fun n ↦ ?_⟩
  · obtain ⟨_, hΩ_conv, hT₁, hT₂, hxStarΩ, hxStar₁, hxStar₂, hx₀⟩ := (isAdmissibleIG_iff).mp hcfg
    exact isUpperErrorBound_upperBoundIG hΩ_conv hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀
  · simp only [ishikawaIterIG_zero, sub_zero]
    rw [ishikawaIterIG_smul, ← upperBoundIG_def, norm_smul,
      Real.norm_of_nonneg (upperBoundIG_nonneg hα₁ hα₂ ha hb n)]

private lemma summable_one_sub_upperBoundIG_factor_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    Summable (fun k ↦ 1 - (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k)) ↔
      Summable (fun k ↦ (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k) := by
  have hcomp (k) :
      (1 / 2) * ((1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k) ≤
        1 - (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k) ∧
      1 - (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k) ≤
        (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k := by
    have h2 := one_sub_mul_bounds_of_mem_Icc
      (u := (1 - α₁) * a k) (v := (1 - α₁) * (1 - b k) + (1 - α₂) * b k)
      ⟨mul_nonneg (sub_nonneg.mpr hα₁.2) (ha k).1, by nlinarith [hα₁.1, hα₁.2, (ha k).1, (ha k).2]⟩
      ⟨by nlinarith [hα₁.2, hα₂.2, (hb k).1, (hb k).2],
        by nlinarith [hα₁.1, hα₂.1, (hb k).1, (hb k).2]⟩
    simpa [show (1 - (1 - α₁) * a k) * (1 - ((1 - α₁) * (1 - b k) + (1 - α₂) * b k)) =
      (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k) by ring, add_assoc] using h2
  exact ⟨fun hsum ↦ Summable.of_nonneg_of_le
      (fun k ↦ by nlinarith [hα₁.1, hα₁.2, hα₂.1, hα₂.2, (ha k).1, (ha k).2, (hb k).1, (hb k).2])
      (fun k ↦ by linarith [(hcomp k).1]) (hsum.mul_left 2),
    fun hsum ↦ Summable.of_nonneg_of_le
      (fun k ↦ sub_nonneg.mpr (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha k) (hb k)).2)
      (fun k ↦ (hcomp k).2) hsum⟩

/-- Unconditional necessary and sufficient condition for $\mathcal{U}_n^{IG} \to 0$: either a step
factor vanishes or the series diverges. -/
theorem tendsto_upperBoundIG_zero_iff_or_exists_zero {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    Tendsto (upperBoundIG α₁ α₂ a b) atTop (nhds 0) ↔
      (∃ k, (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k) = 0) ∨
        ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k) := by
  change Tendsto (fun n ↦ upperBoundIG α₁ α₂ a b n) atTop (nhds 0) ↔ _; simp only [upperBoundIG_def]
  rw [tendsto_prod_range_succ_zero_iff_exists_zero_or_not_summable_sub
    (fun k ↦ (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha k) (hb k)).1)
    (fun k ↦ (upperBoundIG_factor_mem_Icc hα₁ hα₂ (ha k) (hb k)).2),
    not_congr (summable_one_sub_upperBoundIG_factor_iff hα₁ hα₂ ha hb)]

/-- Sufficient series-divergence condition for $\mathcal{U}_n^{IG} \to 0$. -/
theorem tendsto_upperBoundIG_zero_of_not_summable {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k)) :
    Tendsto (upperBoundIG α₁ α₂ a b) atTop (nhds 0) :=
  (tendsto_upperBoundIG_zero_iff_or_exists_zero hα₁ hα₂ ha hb).mpr (Or.inr hdiv)

/-- Necessary and sufficient series-divergence condition for $\mathcal{U}_n^{IG} \to 0$ when all
step factors are strictly positive. -/
theorem tendsto_upperBoundIG_zero_iff {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ k, 0 < (1 - (1 - α₁) * a k) * (α₁ + (α₂ - α₁) * b k)) :
    Tendsto (upperBoundIG α₁ α₂ a b) atTop (nhds 0) ↔
      ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k) := by
  simpa [fun k ↦ (hpos k).ne'] using tendsto_upperBoundIG_zero_iff_or_exists_zero hα₁ hα₂ ha hb

/-- Specialization of `tendsto_upperBoundIG_zero_iff` when $\alpha_1, \alpha_2 \in (0, 1)$. -/
theorem tendsto_upperBoundIG_zero_iff_of_mem_Ioo {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioo (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    Tendsto (upperBoundIG α₁ α₂ a b) atTop (nhds 0) ↔
      ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k) := by
  refine tendsto_upperBoundIG_zero_iff ⟨hα₁.1.le, hα₁.2.le⟩ ⟨hα₂.1.le, hα₂.2.le⟩ ha hb fun k ↦
    mul_pos (by nlinarith [hα₁.1, hα₁.2, (ha k).1, (ha k).2]) ?_
  rw [show α₁ + (α₂ - α₁) * b k = (1 - b k) * α₁ + b k * α₂ by ring]
  by_cases hb0 : b k = 0
  · simp [hb0, hα₁.1]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hb k).2) hα₁.1.le)
      (mul_pos (lt_of_le_of_ne (hb k).1 (Ne.symm hb0)) hα₂.1)

/-- Counterexample showing $\mathcal{U}_n^{IG} \to 0$ with a convergent series when a step factor
vanishes ($\alpha_1 = 0$, $\alpha_2 = 1$, $a_k = 0$, $b_0 = 0$, $b_{k+1} = 1$). -/
theorem theorem_3_3_zero_factor_counterexample :
    let α₁ : ℝ := 0
    let α₂ : ℝ := 1
    let a : ℕ → ℝ := fun _ ↦ 0
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    α₁ ∈ Icc (0 : ℝ) 1 ∧ α₂ ∈ Icc (0 : ℝ) 1 ∧
      0 < α₁ + α₂ ∧ α₁ + α₂ < 2 ∧
      (∀ k, a k ∈ Icc (0 : ℝ) 1) ∧ (∀ k, b k ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (upperBoundIG α₁ α₂ a b) atTop (nhds 0) ∧
      Summable (fun k ↦ (1 - α₁) * a k + (1 - α₁) * (1 - b k) + (1 - α₂) * b k) := by
  dsimp only
  refine ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun k ↦ by split_ifs <;> norm_num, ?_, ?_⟩
  · have hzero : upperBoundIG 0 1 (fun _ ↦ 0) (fun k ↦ if k = 0 then 0 else 1) = fun _ ↦ 0 := by
      ext n; rw [upperBoundIG_def]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by simp)
    rw [hzero]; exact tendsto_const_nhds
  · exact (summable_nat_add_iff 1).mp
      ((summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ))).congr fun k ↦ by simp)

end UpperBoundIG

section LowerBoundIG

private theorem sub_mul_pos_of_lt_div {c d t : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht0 : 0 ≤ t) (ht : t < c / (c + d)) : 0 < c - (c + d) * t := by
  have hdiv_pos : 0 < c / (c + d) := lt_of_le_of_lt ht0 ht
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle; simp [le_antisymm hle hc] at hdiv_pos
  have hmul : (c + d) * t < c := by
    rw [mul_comm]; exact (lt_div_iff₀ (add_pos_of_pos_of_nonneg hc_pos hd)).mp ht
  linarith

/-- Positivity and upper bound $\le \kappa_1$ for each step factor of `lowerBoundIG` under the
step-size bounds $a_k < \frac{1}{1 + \kappa_1}$ and $b_k < \frac{\kappa_1}{\kappa_1 + \alpha_2}$. -/
theorem lowerBoundIG_factor_pos_and_le {κ₁ α₂ ak bk : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hα₂0 : 0 ≤ α₂) (hak : ak ∈ Icc (0 : ℝ) 1) (hbk : bk ∈ Icc (0 : ℝ) 1)
    (hak_lt : ak < 1 / (1 + κ₁)) (hbk_lt : bk < κ₁ / (κ₁ + α₂)) :
    0 < κ₁ ∧ 0 < 1 - (1 + κ₁) * ak ∧ 1 - (1 + κ₁) * ak ≤ 1 ∧
      0 < κ₁ - (κ₁ + α₂) * bk ∧ κ₁ - (κ₁ + α₂) * bk ≤ κ₁ ∧
      0 < (1 - (1 + κ₁) * ak) * (κ₁ - (κ₁ + α₂) * bk) ∧
      (1 - (1 + κ₁) * ak) * (κ₁ - (κ₁ + α₂) * bk) ≤ κ₁ := by
  have hdiv_pos : 0 < κ₁ / (κ₁ + α₂) := lt_of_le_of_lt hbk.1 hbk_lt
  have hκ₁_pos : 0 < κ₁ := by
    by_contra hle; push Not at hle; simp [le_antisymm hle hκ₁] at hdiv_pos
  have h1_pos : 0 < 1 - (1 + κ₁) * ak := sub_mul_pos_of_lt_div zero_le_one hκ₁ hak.1 hak_lt
  have h2_pos : 0 < κ₁ - (κ₁ + α₂) * bk := sub_mul_pos_of_lt_div hκ₁ hα₂0 hbk.1 hbk_lt
  refine ⟨hκ₁_pos, h1_pos, by nlinarith [hak.1], h2_pos, by nlinarith [hα₂0, hbk.1],
    mul_pos h1_pos h2_pos, ?_⟩
  simpa using mul_le_mul (by nlinarith [hak.1]) (by nlinarith [hα₂0, hbk.1]) h2_pos.le zero_le_one

/-- Strict positivity of `lowerBoundIG` under the step-size bounds. -/
theorem lowerBoundIG_pos {κ₁ α₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hα₂0 : 0 ≤ α₂) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ k, a k < 1 / (1 + κ₁)) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) (n : ℕ) :
    0 < lowerBoundIG κ₁ α₂ a b n := by
  rw [lowerBoundIG_def]; exact Finset.prod_pos fun k _ ↦
    (lowerBoundIG_factor_pos_and_le hκ₁ hα₂0 (ha k) (hb k) (ha_lt k) (hb_lt k)).2.2.2.2.2.1

/-- Nonnegativity of `lowerBoundIG` under the step-size bounds. -/
theorem lowerBoundIG_nonneg {κ₁ α₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hα₂0 : 0 ≤ α₂) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ k, a k < 1 / (1 + κ₁)) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) (n : ℕ) :
    0 ≤ lowerBoundIG κ₁ α₂ a b n := (lowerBoundIG_pos hκ₁ hα₂0 ha hb ha_lt hb_lt n).le

/-- Strict positivity of `lowerBoundG 1 κ₁ α₁ α₂ a b n` under the step-size bounds. -/
theorem lowerBoundG_IG_pos {κ₁ α₁ α₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκα : κ₁ ≤ α₁) (hα₂ : 0 ≤ α₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ k, a k < 1 / (1 + α₁)) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) (n : ℕ) :
    0 < lowerBoundG 1 κ₁ α₁ α₂ a b n := by
  rw [lowerBoundG_def]; exact Finset.prod_pos fun k _ ↦
    mul_pos (sub_mul_pos_of_lt_div zero_le_one (hκ₁.trans hκα) (ha k).1 (ha_lt k))
      (sub_mul_pos_of_lt_div hκ₁ hα₂ (hb k).1 (hb_lt k))

/-- Nonnegativity of `lowerBoundG 1 κ₁ α₁ α₂ a b n` under the step-size bounds. -/
theorem lowerBoundG_IG_nonneg {κ₁ α₁ α₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκα : κ₁ ≤ α₁) (hα₂ : 0 ≤ α₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ k, a k < 1 / (1 + α₁)) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) (n : ℕ) :
    0 ≤ lowerBoundG 1 κ₁ α₁ α₂ a b n := (lowerBoundG_IG_pos hκ₁ hκα hα₂ ha hb ha_lt hb_lt n).le

section NormedSpaceLower
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fixed-point lower distance bound for one Krasnoselskii averaging step. -/
theorem le_norm_krasnoselskiiAvg_sub_fixedPt {Ω : Set X} {κ₁ α₁ : ℝ} {T₁ : X → X}
    (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {ξ : X} (hξ : ξ ∈ Ω) :
    (1 - (1 + α₁) * t) * ‖ξ - xStar‖ ≤ ‖krasnoselskiiAvg t T₁ ξ - xStar‖ := by
  have htri := norm_add_le (krasnoselskiiAvg t T₁ ξ - xStar) (-(t • (T₁ ξ - xStar)))
  rw [show (krasnoselskiiAvg t T₁ ξ - xStar) + -(t • (T₁ ξ - xStar)) = (1 - t) • (ξ - xStar) by
      rw [krasnoselskiiAvg_apply]; module,
    norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
    Real.norm_of_nonneg ht.1] at htri
  nlinarith [ht.1, (hT₁.bounds_fixedPt hxStarΩ hxStar₁ hξ).2]

/-- One-step fixed-point distance lower bound for `(IG)` under nonnegativity of
$\kappa_1 - (\kappa_1 + \alpha_2) b_n$. -/
theorem le_norm_ishikawaIterIG_succ_sub_fixedPt_of_nonneg {Ω : Set X} {κ₁ α₁ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar)
    (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ)
    (hb_nn : 0 ≤ κ₁ - (κ₁ + α₂) * b n) :
    ((1 - (1 + α₁) * a n) * (κ₁ - (κ₁ + α₂) * b n)) *
        ‖ishikawaIterIG T₁ T₂ a b x₀ n - xStar‖ ≤
      ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  obtain ⟨_, _, hmap₂, _⟩ := (isAlphaNonexpansiveOn_iff).mp hT₂
  set xn := ishikawaIterIG T₁ T₂ a b x₀ n
  set yn := krasnoselskiiAvg (a n) T₁ xn
  have hxn : xn ∈ Ω := ishikawaIterIG_mem hΩ hT₁.mapsTo hmap₂ ha hb hx₀ n
  have hyn : yn ∈ Ω := mapsTo_krasnoselskiiAvg hΩ hT₁.mapsTo (ha n) hxn
  have hy_ge := le_norm_krasnoselskiiAvg_sub_fixedPt hT₁ hxStarΩ hxStar₁ (ha n) hxn
  have htri := norm_add_le (ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar) (-(b n • (T₂ yn - xStar)))
  rw [show (ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar) + -(b n • (T₂ yn - xStar)) =
      (1 - b n) • (T₁ yn - xStar) by rw [ishikawaIterIG_succ]; module,
    norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hb n).2),
    Real.norm_of_nonneg (hb n).1] at htri
  rw [mul_comm (1 - (1 + α₁) * a n), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hy_ge hb_nn).trans
    (by nlinarith [(hb n).1, (hb n).2, (hT₁.bounds_fixedPt hxStarΩ hxStar₁ hyn).1,
      hT₂.norm_sub_fixedPt_le hxStarΩ hxStar₂ hyn])

/-- One-step fixed-point distance lower bound for `(IG)`. -/
theorem le_norm_ishikawaIterIG_succ_sub_fixedPt {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂))
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    ((1 - (1 + α₁) * a n) * (κ₁ - (κ₁ + α₂) * b n)) *
        ‖ishikawaIterIG T₁ T₂ a b x₀ n - xStar‖ ≤
      ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ :=
  le_norm_ishikawaIterIG_succ_sub_fixedPt_of_nonneg hΩ hT₁ hT₂.isAlphaNonexpansiveOn ha hb
    hxStarΩ hxStar₁ hxStar₂ hx₀ n
    (sub_mul_pos_of_lt_div hT₁.nonneg_kappa (hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha)
      (hb n).1 (hb_lt n)).le

/-- General lower error bound inequality for `(IG)` under factor nonnegativity. -/
theorem lowerBoundG_mul_le_ishikawaIterIG_norm_sub_of_nonneg {Ω : Set X} {κ₁ α₁ α₂ : ℝ}
    {T₁ T₂ : X → X} (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (ha_nn : ∀ k, 0 ≤ 1 - (1 + α₁) * a k)
    (hb_nn : ∀ k, 0 ≤ κ₁ - (κ₁ + α₂) * b k) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (n : ℕ) :
    lowerBoundG 1 κ₁ α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
      ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  induction n with
  | zero =>
    rw [lowerBoundG_def, Finset.range_one, Finset.prod_singleton]
    simpa [ishikawaIterIG_zero] using le_norm_ishikawaIterIG_succ_sub_fixedPt_of_nonneg
      hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀ 0 (hb_nn 0)
  | succ n ih =>
    rw [lowerBoundG_def, Finset.prod_range_succ, ← lowerBoundG_def]
    exact ((mul_le_mul_of_nonneg_left ih (mul_nonneg (ha_nn (n + 1)) (hb_nn (n + 1)))).trans_eq'
      (by ring)).trans (le_norm_ishikawaIterIG_succ_sub_fixedPt_of_nonneg hΩ hT₁ hT₂ ha hb
        hxStarΩ hxStar₁ hxStar₂ hx₀ (n + 1) (hb_nn (n + 1)))

/-- General lower error bound inequality for `(IG)` (`lowerBoundG 1 κ₁ α₁ α₂ a b n`). -/
theorem lowerBoundG_mul_le_ishikawaIterIG_norm_sub {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (ha_lt : ∀ k, a k < 1 / (1 + α₁))
    (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (n : ℕ) :
    lowerBoundG 1 κ₁ α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
      ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ :=
  lowerBoundG_mul_le_ishikawaIterIG_norm_sub_of_nonneg hΩ hT₁ hT₂.isAlphaNonexpansiveOn ha hb
    (fun k ↦ (sub_mul_pos_of_lt_div zero_le_one
      (hT₁.nonneg_kappa.trans hT₁.kappa_le_alpha) (ha k).1 (ha_lt k)).le)
    (fun k ↦ (sub_mul_pos_of_lt_div hT₁.nonneg_kappa
      (hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha) (hb k).1 (hb_lt k)).le)
    hxStarΩ hxStar₁ hxStar₂ hx₀ n

/-- `lowerBoundG 1 κ₁ α₁ α₂ a b` is a valid lower error bound for `(IG)`. -/
theorem isLowerErrorBound_lowerBoundG_of_IG {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (ha_lt : ∀ k, a k < 1 / (1 + α₁))
    (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    IsLowerErrorBound (lowerBoundG 1 κ₁ α₁ α₂ a b) (ishikawaIterIG T₁ T₂ a b x₀) xStar :=
  (isLowerErrorBound_iff).mpr ⟨lowerBoundG_IG_nonneg hT₁.nonneg_kappa hT₁.kappa_le_alpha
    (hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha) ha hb ha_lt hb_lt, fun n ↦ by
    rw [ishikawaIterIG_zero]
    exact lowerBoundG_mul_le_ishikawaIterIG_norm_sub hΩ hT₁ hT₂ ha hb ha_lt hb_lt
      hxStarΩ hxStar₁ hxStar₂ hx₀ n⟩

/-- Lower error bound inequality for `lowerBoundIG κ₁ α₂ a b` when $\alpha_1 = \kappa_1$. -/
theorem lowerBoundIG_mul_le_ishikawaIterIG_norm_sub {Ω : Set X} {κ₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ κ₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (ha_lt : ∀ k, a k < 1 / (1 + κ₁))
    (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (n : ℕ) :
    lowerBoundIG κ₁ α₂ a b n * ‖x₀ - xStar‖ ≤ ‖ishikawaIterIG T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  simpa [lowerBoundIG_def, lowerBoundG_def] using lowerBoundG_mul_le_ishikawaIterIG_norm_sub
    hΩ hT₁ hT₂ ha hb ha_lt hb_lt hxStarΩ hxStar₁ hxStar₂ hx₀ n

/-- `lowerBoundIG κ₁ α₂ a b` is a valid lower error bound for `(IG)` when $\alpha_1 = \kappa_1$. -/
theorem isLowerErrorBound_lowerBoundIG {Ω : Set X} {κ₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ κ₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (ha_lt : ∀ k, a k < 1 / (1 + κ₁))
    (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStar₁ : IsFixedPt T₁ xStar) (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    IsLowerErrorBound (lowerBoundIG κ₁ α₂ a b) (ishikawaIterIG T₁ T₂ a b x₀) xStar :=
  (isLowerErrorBound_iff).mpr ⟨lowerBoundIG_nonneg hT₁.nonneg_kappa
    (hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha) ha hb ha_lt hb_lt, fun n ↦ by
    rw [ishikawaIterIG_zero]
    exact lowerBoundIG_mul_le_ishikawaIterIG_norm_sub hΩ hT₁ hT₂ ha hb ha_lt hb_lt
      hxStarΩ hxStar₁ hxStar₂ hx₀ n⟩

end NormedSpaceLower

/-- Optimality of `lowerBoundIG κ₁ α₂ a b` over admissible `(IG)` configurations in any nontrivial
real normed space $X$ when $\alpha_1 = \kappa_1$. -/
theorem isOptimalLowerErrorBound_lowerBoundIG {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {κ₁ κ₂ α₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) (hκ₂α₂ : κ₂ ≤ α₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ k, a k < 1 / (1 + κ₁)) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) :
    IsOptimalLowerErrorBound (IsAdmissibleIG (X := X) κ₁ κ₁ κ₂ α₂)
      (fun cfg : Set X × (X → X) × (X → X) × X × X ↦
        ishikawaIterIG cfg.2.1 cfg.2.2.1 a b cfg.2.2.2.2)
      (fun cfg ↦ cfg.2.2.2.1) (lowerBoundIG κ₁ α₂ a b) := by
  obtain ⟨x₀, hx₀_ball, hx₀_ne, _⟩ :=
    exists_mem_closedBall_norm_eq (X := X) (r := 1 / 4) (by norm_num)
  rw [isOptimalLowerErrorBound_iff]
  refine ⟨fun cfg hcfg ↦ ?_,
    (Metric.closedBall (0 : X) (1 / 2), fun x ↦ (-κ₁) • x, fun x ↦ α₂ • x, 0, x₀),
    isAdmissibleIG_smul_closedBall hκ₁ hκ₁ le_rfl hκ₂ hα₂ hκ₂α₂
      (abs_neg κ₁ ▸ le_abs_self κ₁) (abs_neg κ₁ ▸ (abs_of_nonneg hκ₁.1).le)
      (hκ₂α₂.trans (le_abs_self α₂)) (abs_of_nonneg (hκ₂.1.trans hκ₂α₂)).le hx₀_ball,
    by simpa [ishikawaIterIG_zero] using hx₀_ne, fun n ↦ ?_⟩
  · obtain ⟨_, hΩ_conv, hT₁, hT₂, hxStarΩ, hxStar₁, hxStar₂, hx₀⟩ := (isAdmissibleIG_iff).mp hcfg
    exact isLowerErrorBound_lowerBoundIG hΩ_conv hT₁ hT₂ ha hb ha_lt hb_lt
      hxStarΩ hxStar₁ hxStar₂ hx₀
  · simp only [ishikawaIterIG_zero, sub_zero]
    rw [ishikawaIterIG_smul, norm_smul, Real.norm_eq_abs, Finset.abs_prod, lowerBoundIG_def]
    refine mul_eq_mul_right_iff.mpr (Or.inl (Finset.prod_congr rfl fun k _ ↦ ?_))
    have hfac_pos := (lowerBoundIG_factor_pos_and_le hκ₁.1 hα₂.1
      (ha k) (hb k) (ha_lt k) (hb_lt k)).2.2.2.2.2.1
    rw [show (1 - (1 - -κ₁) * a k) * (-κ₁ + (α₂ - -κ₁) * b k) =
      -((1 - (1 + κ₁) * a k) * (κ₁ - (κ₁ + α₂) * b k)) by ring, abs_neg, abs_of_pos hfac_pos]

/-- Explicit counterexample showing that when $\kappa_1 < \alpha_1$, `lowerBoundIG κ₁ α₂ a b` fails
both `IsLowerErrorBound` and `IsOptimalLowerErrorBound` under all standing and step-size
hypotheses. -/
theorem theorem_3_4_counterexample_of_lt :
    let Ω : Set ℝ := Icc (-1 / 2) (1 / 2)
    let T₁ : ℝ → ℝ := fun x ↦ -x
    let T₂ : ℝ → ℝ := fun _ ↦ 0
    let a : ℕ → ℝ := fun _ ↦ 1 / 2
    let b : ℕ → ℝ := fun _ ↦ 0
    IsAdmissibleIG (9 / 10) 1 0 0 (Ω, T₁, T₂, 0, 1 / 4) ∧
      (0 : ℝ) < 1 + 0 ∧ (1 : ℝ) + 0 < 2 ∧
      (∀ k, a k ∈ Icc (0 : ℝ) 1) ∧ (∀ k, b k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, a k < 1 / (1 + (9 / 10 : ℝ))) ∧ (∀ k, b k < (9 / 10 : ℝ) / (9 / 10 + 0)) ∧
      (1 / 4 : ℝ) ≠ 0 ∧
      ‖ishikawaIterIG T₁ T₂ a b (1 / 4) 1 - 0‖ <
        lowerBoundIG (9 / 10) 0 a b 0 * ‖(1 / 4 : ℝ) - 0‖ ∧
      ¬ IsLowerErrorBound (lowerBoundIG (9 / 10) 0 a b) (ishikawaIterIG T₁ T₂ a b (1 / 4)) 0 ∧
      ¬ IsOptimalLowerErrorBound (IsAdmissibleIG (X := ℝ) (9 / 10) 1 0 0)
        (fun cfg ↦ ishikawaIterIG cfg.2.1 cfg.2.2.1 a b cfg.2.2.2.2)
        (fun cfg ↦ cfg.2.2.2.1) (lowerBoundIG (9 / 10) 0 a b) := by
  intro Ω T₁ T₂ a b
  have hadm : IsAdmissibleIG (9 / 10) 1 0 0 (Ω, T₁, T₂, 0, 1 / 4) := by
    refine (isAdmissibleIG_iff).mpr ⟨isClosed_Icc, convex_Icc (-1 / 2) (1 / 2),
      (isKappaAlphaNonexpansiveOn_iff).mpr ⟨by norm_num, by norm_num, le_rfl,
        fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩, fun ξ _ η _ ↦ by
          rw [show T₁ ξ - T₁ η = -(ξ - η) by simp [T₁]; ring, norm_neg]
          exact ⟨mul_le_of_le_one_left (norm_nonneg _) (by norm_num), by rw [one_mul]⟩⟩,
      (isKappaAlphaNonexpansiveOn_iff).mpr ⟨le_rfl, le_rfl, zero_le_one,
        fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ _ ↦ by simp [T₂]⟩,
      ⟨by norm_num, by norm_num⟩, by simp [T₁, IsFixedPt], by simp [T₂, IsFixedPt],
      ⟨by norm_num, by norm_num⟩⟩
  have hlt : ‖ishikawaIterIG T₁ T₂ a b (1 / 4) 1 - 0‖ <
      lowerBoundIG (9 / 10) 0 a b 0 * ‖(1 / 4 : ℝ) - 0‖ := by
    rw [ishikawaIterIG_succ, ishikawaIterIG_zero, krasnoselskiiAvg_apply,
      lowerBoundIG_def, Finset.range_one, Finset.prod_singleton]
    simp only [T₁, T₂, a, b, smul_eq_mul]; norm_num
  have hnot_leb : ¬ IsLowerErrorBound (lowerBoundIG (9 / 10) 0 a b)
      (ishikawaIterIG T₁ T₂ a b (1 / 4)) 0 := fun hleb ↦ by
    rw [isLowerErrorBound_iff] at hleb; have h0 :=
      hleb.2 0; rw [ishikawaIterIG_zero] at h0; linarith
  refine ⟨hadm, by norm_num, by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
    hlt, hnot_leb, fun hopt ↦ ?_⟩
  rw [isOptimalLowerErrorBound_iff] at hopt; exact hnot_leb (hopt.1 _ hadm)

/-- Asymptotic convergence $\lim_{n \to \infty} \mathcal{L}_n^{IG} = 0$ when $\kappa_1 < 1$. -/
theorem tendsto_lowerBoundIG_zero_of_lt_one {κ₁ α₂ : ℝ} (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ < 1)
    (hα₂0 : 0 ≤ α₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ k, a k < 1 / (1 + κ₁)) (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) :
    Tendsto (lowerBoundIG κ₁ α₂ a b) atTop (nhds 0) := by
  refine squeeze_zero (lowerBoundIG_nonneg hκ₁0 hα₂0 ha hb ha_lt hb_lt) (fun n ↦ ?_)
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hκ₁0 hκ₁1))
  have hfac (k) :=
    (lowerBoundIG_factor_pos_and_le hκ₁0 hα₂0 (ha k) (hb k) (ha_lt k) (hb_lt k)).2.2.2.2.2
  induction n with
  | zero => rw [lowerBoundIG_def, Finset.range_one, Finset.prod_singleton,
    pow_one]; exact (hfac 0).2
  | succ n ih =>
    rw [lowerBoundIG_def, Finset.prod_range_succ, ← lowerBoundIG_def, pow_succ]
    exact mul_le_mul ih (hfac (n + 1)).2 (hfac (n + 1)).1.le (pow_nonneg hκ₁0 _)

/-- Necessary and sufficient series-divergence condition for $\mathcal{L}_n^{IG} \to 0$ when
$\kappa_1 = 1$. -/
theorem tendsto_lowerBoundIG_zero_iff_of_eq_one {κ₁ α₂ : ℝ} (hκ₁ : κ₁ = 1)
    (hα₂ : α₂ ∈ Icc (0 : ℝ) 1) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (ha_lt : ∀ k, a k < 1 / (1 + κ₁))
    (hb_lt : ∀ k, b k < κ₁ / (κ₁ + α₂)) :
    Tendsto (lowerBoundIG κ₁ α₂ a b) atTop (nhds 0) ↔ ¬ Summable (fun n ↦ a n + b n) := by
  subst hκ₁
  have hfac (k) :=
    lowerBoundIG_factor_pos_and_le zero_le_one hα₂.1 (ha k) (hb k) (ha_lt k) (hb_lt k)
  change Tendsto (fun n ↦ lowerBoundIG 1 α₂ a b n) atTop (nhds 0) ↔ _; simp only [lowerBoundIG_def]
  rw [tendsto_prod_range_succ_zero_iff_not_summable_sub
    (fun k ↦ (hfac k).2.2.2.2.2.1) (fun k ↦ (hfac k).2.2.2.2.2.2), not_iff_not,
    show Summable (fun n ↦ a n + b n) ↔ Summable a ∧ Summable b from by
      simpa [one_mul] using summable_const_mul_add_const_mul_iff
        (fun k ↦ (ha k).1) (fun k ↦ (hb k).1) zero_lt_one zero_lt_one,
    ← summable_const_mul_add_const_mul_iff (c₁ := 2) (c₂ := 1 + α₂)
      (fun k ↦ (ha k).1) (fun k ↦ (hb k).1) (by norm_num) (by linarith [hα₂.1])]
  have hcomp (k) :
      (1 / 2) * (2 * a k + (1 + α₂) * b k) ≤ 1 - (1 - (1 + 1) * a k) * (1 - (1 + α₂) * b k) ∧
      1 - (1 - (1 + 1) * a k) * (1 - (1 + α₂) * b k) ≤ 2 * a k + (1 + α₂) * b k := by
    simpa [show (1 - 2 * a k) * (1 - (1 + α₂) * b k) =
      (1 - (1 + 1) * a k) * (1 - (1 + α₂) * b k) by ring] using
      one_sub_mul_bounds_of_mem_Icc (u := 2 * a k) (v := (1 + α₂) * b k)
        ⟨by linarith [(ha k).1], by linarith [(hfac k).2.1]⟩
        ⟨mul_nonneg (by linarith [hα₂.1]) (hb k).1, by linarith [(hfac k).2.2.2.1]⟩
  exact ⟨fun hsub ↦ Summable.of_nonneg_of_le (fun k ↦ by nlinarith [(ha k).1, (hb k).1, hα₂.1])
      (fun k ↦ by linarith [(hcomp k).1]) (hsub.mul_left 2),
    fun hlin ↦ Summable.of_nonneg_of_le
      (fun k ↦ sub_nonneg.mpr (hfac k).2.2.2.2.2.2) (fun k ↦ (hcomp k).2) hlin⟩

end LowerBoundIG

section ConvergenceIG
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Strong convergence of `(IG)` to the common fixed point $x^*$ under series divergence. -/
theorem tendsto_ishikawaIterIG_of_not_summable {Ω : Set X} {κ₁ α₁ κ₂ α₂ : ℝ} {T₁ T₂ : X → X}
    (hΩ : Convex ℝ Ω) (hT₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ α₁ T₁)
    (hT₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ α₂ T₂) {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStar₁ : IsFixedPt T₁ xStar)
    (hxStar₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (hdiv : ¬ Summable (fun k ↦ (1 - α₁) * (a k + 1 - b k) + (1 - α₂) * b k)) :
    Tendsto (ishikawaIterIG T₁ T₂ a b x₀) atTop (nhds xStar) := by
  have hub := tendsto_upperBoundIG_zero_of_not_summable
    ⟨hT₁.nonneg_kappa.trans hT₁.kappa_le_alpha, hT₁.alpha_le_one⟩
    ⟨hT₂.nonneg_kappa.trans hT₂.kappa_le_alpha, hT₂.alpha_le_one⟩
    ha hb (fun hsum ↦ hdiv (hsum.congr fun k ↦ by ring))
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (ishikawaIterIG_norm_sub_le_upperBoundIG hΩ hT₁ hT₂ ha hb hxStarΩ hxStar₁ hxStar₂ hx₀)
    (by simpa using hub.mul_const ‖x₀ - xStar‖)

end ConvergenceIG

end Papers.arxiv_2510_16403
