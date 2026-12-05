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
# Optimal Error Bounds and Convergence Analysis for the Generalized Two-Step Process `(G)`

Formalization of Section 3.2 (`\subsection{Generalized two-step iteration (G)}`, lines 285–415)
of `OEB-2024-final.tex` (`arXiv:2510.16403v1`), proved under standard Lean axioms.

## Main declarations

- `norm_convex_combo_sub_le`, `IsAdmissibleG`, `isAdmissibleG_def`, `isAdmissibleG_iff`
- Theorem 3.6 (`\label{theo-U-G}`): `upperBoundG_nonneg`, `upperBoundG_le_one`,
  `generalizedIterG_norm_sub_le_upperBoundG`, `generalizedIterG_norm_sub_le_upperBoundG_of_alpha`,
  `isUpperErrorBound_upperBoundG`, `isOptimalUpperErrorBound_upperBoundG`,
  `theorem_3_6_zero_factor_counterexample`, `tendsto_upperBoundG_zero_iff_or_exists_zero`,
  `tendsto_upperBoundG_zero_of_not_summable`, `tendsto_upperBoundG_zero_iff`,
  `tendsto_upperBoundG_zero_iff_of_Ioo`
- Theorem 3.7 (`\label{theo-L-G}`): `lowerBoundG_nonneg`,
  `lowerBoundG_mul_le_generalizedIterG_norm_sub`, `isLowerErrorBound_lowerBoundG`,
  `isOptimalLowerErrorBound_lowerBoundG`, `tendsto_lowerBoundG_zero_of_lt_one`,
  `theorem_3_7_part2_boundary_counterexample`, `tendsto_lowerBoundG_zero_iff_of_eq_one_le`,
  `tendsto_lowerBoundG_zero_iff_of_eq_one`
- Corollary 3.8 (`\label{cor-G}`): `cor38_part1_counterexample`, `cor38_part2_counterexample`,
  `tendsto_generalizedIterG_of_not_summable`, `tendsto_generalizedIterG_of_eq_one`,
  `tendsto_generalizedIterG_iff_of_eq_one`

## Source correspondence and repairs

1. **Theorem 3.6 (`\label{theo-U-G}`, lines 298–302, 319–339)**: `\eqref{iff-Un-G}` omits zero
   step factors (`theorem_3_6_zero_factor_counterexample`); repaired in
   `tendsto_upperBoundG_zero_iff_or_exists_zero`, `tendsto_upperBoundG_zero_iff`, and
   `tendsto_upperBoundG_zero_iff_of_Ioo`.
2. **Theorem 3.7 proof (`\label{theo-L-G}`, line 365)**: $T_i(x) = \alpha_i x$ gives
   $\mathcal{U}_n^G$; $T_i(x) = -\alpha_i x$ on $\overline{B}(0, 1/2)$ attains $\mathcal{L}_n^G$
   (`isOptimalLowerErrorBound_lowerBoundG`).
3. **Theorem 3.7(ii) (`\label{theo-L-G}`, lines 344–355, 375–388)**: Non-strict bounds allow
   $a_k = 1/(1+\alpha_1)$ or $b_k = 1/(1+\alpha_2)$, forcing $\mathcal{L}_n^G = 0$ eventually
   even when $\sum (a_n + b_n) < +\infty$ (`theorem_3_7_part2_boundary_counterexample`); repaired
   in `tendsto_lowerBoundG_zero_iff_of_eq_one_le` and `tendsto_lowerBoundG_zero_iff_of_eq_one`.
4. **Corollary 3.8 (`\label{cor-G}`, lines 391–414)**: Deducing $x_n^G \to x^*$ from
   $\mathcal{L}_n^G \to 0$ fails for both (i) and (ii) even under strict step-size inequalities
   (`cor38_part1_counterexample`, `cor38_part2_counterexample`), and `\eqref{dl-1.7}` also needs
   $\alpha_1, \alpha_2 < 1$, strict step bounds, and $x_0 \ne x^*$; repaired in
   `tendsto_generalizedIterG_of_not_summable`, `tendsto_generalizedIterG_of_eq_one`, and
   `tendsto_generalizedIterG_iff_of_eq_one`.
-/

public section

namespace Papers.arxiv_2510_16403

open Filter Function Set
open scoped BigOperators Topology

section ElementaryHelpers

private lemma affine_mem_Icc {β α t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : β + (α - β) * t ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma affine_pos_of_pos {β α t : ℝ} (hβ : 0 < β) (hα : 0 < α) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : 0 < β + (α - β) * t := by
  rcases eq_or_lt_of_le ht0 with rfl | _ <;> [linarith; nlinarith]

private lemma lower_factor_nonneg {κ α t : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (ht : t ≤ κ / (κ + α)) : 0 ≤ κ - (κ + α) * t := by
  rcases eq_or_lt_of_le (add_nonneg hκ hα) with h0 | hpos
  · have : κ = 0 := by linarith
    have : α = 0 := by linarith
    subst_vars; simp
  · linarith [(le_div_iff₀ hpos).mp ht]

private lemma lower_factor_le {κ α t : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α) (ht0 : 0 ≤ t) :
    κ - (κ + α) * t ≤ κ := by nlinarith

private lemma mul_le_min_of_Icc {κ₁ κ₂ : ℝ} (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ ≤ 1) (hκ₂0 : 0 ≤ κ₂)
    (hκ₂1 : κ₂ ≤ 1) : κ₁ * κ₂ ≤ min κ₁ κ₂ := le_min (by nlinarith) (by nlinarith)

/-- One-step fixed-point distance upper bound for a convex combination $(1 - t)S(x) + t T(x)$
when $S \in \mathcal{N}_{\kappa,\beta}(\Omega)$ and $T \in \mathcal{N}_\alpha(\Omega)$. -/
theorem norm_convex_combo_sub_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {κ β α t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {S T : X → X}
    (hS : IsKappaAlphaNonexpansiveOn Ω κ β S) (hT : IsAlphaNonexpansiveOn Ω α T)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStarS : IsFixedPt S xStar)
    (hxStarT : IsFixedPt T xStar) {x : X} (hx : x ∈ Ω) :
    ‖((1 - t) • S x + t • T x) - xStar‖ ≤ (β + (α - β) * t) * ‖x - xStar‖ := by
  calc ‖((1 - t) • S x + t • T x) - xStar‖
      = ‖(1 - t) • (S x - xStar) + t • (T x - xStar)‖ := by congr 1; module
    _ ≤ ‖(1 - t) • (S x - xStar)‖ + ‖t • (T x - xStar)‖ := norm_add_le _ _
    _ = (1 - t) * ‖S x - xStar‖ + t * ‖T x - xStar‖ := by
        rw [norm_smul_of_nonneg (sub_nonneg.mpr ht1), norm_smul_of_nonneg ht0]
    _ ≤ (1 - t) * (β * ‖x - xStar‖) + t * (α * ‖x - xStar‖) := by
        gcongr
        · exact (hS.bounds_fixedPt hxStarΩ hxStarS hx).2
        · exact hT.norm_sub_fixedPt_le hxStarΩ hxStarT hx
    _ = (β + (α - β) * t) * ‖x - xStar‖ := by ring

private lemma le_norm_convex_combo_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {κ β α t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {S T : X → X}
    (hS : IsKappaAlphaNonexpansiveOn Ω κ β S) (hT : IsAlphaNonexpansiveOn Ω α T)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStarS : IsFixedPt S xStar)
    (hxStarT : IsFixedPt T xStar) {x : X} (hx : x ∈ Ω) :
    (κ - (κ + α) * t) * ‖x - xStar‖ ≤ ‖((1 - t) • S x + t • T x) - xStar‖ := by
  have htri : ‖(1 - t) • (S x - xStar)‖ ≤
      ‖((1 - t) • S x + t • T x) - xStar‖ + ‖-(t • (T x - xStar))‖ := by
    rw [show (1 - t) • (S x - xStar) =
      (((1 - t) • S x + t • T x) - xStar) + -(t • (T x - xStar)) by module]
    exact norm_add_le _ _
  rw [norm_neg, norm_smul_of_nonneg (sub_nonneg.mpr ht1), norm_smul_of_nonneg ht0] at htri
  have h1 := mul_le_mul_of_nonneg_left (hS.bounds_fixedPt hxStarΩ hxStarS hx).1 (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left (hT.norm_sub_fixedPt_le hxStarΩ hxStarT hx) ht0
  linarith [show (κ - (κ + α) * t) * ‖x - xStar‖ =
    (1 - t) * (κ * ‖x - xStar‖) - t * (α * ‖x - xStar‖) by ring]

end ElementaryHelpers

section AdmissibilityAndBounds

/-- Admissibility predicate for a tuple $(\Omega, S_1, S_2, T_1, T_2, x^*, x_0)$ under the
standing assumptions of Section 3.2. -/
def IsAdmissibleG {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set X) (κ₁ κ₂ β₁ β₂ α₁ α₂ : ℝ) (S₁ S₂ T₁ T₂ : X → X) (xStar x₀ : X) : Prop :=
  IsClosed Ω ∧ Convex ℝ Ω ∧
    IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁ ∧ IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂ ∧
    IsAlphaNonexpansiveOn Ω α₁ T₁ ∧ IsAlphaNonexpansiveOn Ω α₂ T₂ ∧
    xStar ∈ Ω ∧ IsFixedPt S₁ xStar ∧ IsFixedPt S₂ xStar ∧
    IsFixedPt T₁ xStar ∧ IsFixedPt T₂ xStar ∧ x₀ ∈ Ω

/-- Definitional equality for `IsAdmissibleG`. -/
theorem isAdmissibleG_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set X) (κ₁ κ₂ β₁ β₂ α₁ α₂ : ℝ) (S₁ S₂ T₁ T₂ : X → X) (xStar x₀ : X) :
    IsAdmissibleG Ω κ₁ κ₂ β₁ β₂ α₁ α₂ S₁ S₂ T₁ T₂ xStar x₀ = (IsClosed Ω ∧ Convex ℝ Ω ∧
      IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁ ∧ IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂ ∧
      IsAlphaNonexpansiveOn Ω α₁ T₁ ∧ IsAlphaNonexpansiveOn Ω α₂ T₂ ∧ xStar ∈ Ω ∧
      IsFixedPt S₁ xStar ∧ IsFixedPt S₂ xStar ∧ IsFixedPt T₁ xStar ∧
      IsFixedPt T₂ xStar ∧ x₀ ∈ Ω) := by unfold IsAdmissibleG; rfl

/-- Unfolding equivalence for `IsAdmissibleG`. -/
@[simp, grind =]
theorem isAdmissibleG_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {κ₁ κ₂ β₁ β₂ α₁ α₂ : ℝ} {S₁ S₂ T₁ T₂ : X → X} {xStar x₀ : X} :
    IsAdmissibleG Ω κ₁ κ₂ β₁ β₂ α₁ α₂ S₁ S₂ T₁ T₂ xStar x₀ ↔ IsClosed Ω ∧ Convex ℝ Ω ∧
      IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁ ∧ IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂ ∧
      IsAlphaNonexpansiveOn Ω α₁ T₁ ∧ IsAlphaNonexpansiveOn Ω α₂ T₂ ∧ xStar ∈ Ω ∧
      IsFixedPt S₁ xStar ∧ IsFixedPt S₂ xStar ∧ IsFixedPt T₁ xStar ∧
      IsFixedPt T₂ xStar ∧ x₀ ∈ Ω := by rw [isAdmissibleG_def]

private lemma isAdmissibleG_smul_closedBall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {κ₁ κ₂ β₁ β₂ α₁ α₂ c₁ c₂ d₁ d₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₁β₁ : κ₁ ≤ β₁) (hβ₁ : β₁ ≤ 1)
    (hκ₂ : 0 ≤ κ₂) (hκ₂β₂ : κ₂ ≤ β₂) (hβ₂ : β₂ ≤ 1) (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hc₁1 : κ₁ ≤ |c₁|) (hc₁2 : |c₁| ≤ β₁)
    (hc₂1 : κ₂ ≤ |c₂|) (hc₂2 : |c₂| ≤ β₂) (hd₁ : |d₁| ≤ α₁) (hd₂ : |d₂| ≤ α₂)
    {x₀ : X} (hx₀ : x₀ ∈ Metric.closedBall (0 : X) (1 / 2)) :
    IsAdmissibleG (Metric.closedBall (0 : X) (1 / 2)) κ₁ κ₂ β₁ β₂ α₁ α₂
      (fun x ↦ c₁ • x) (fun x ↦ c₂ • x) (fun x ↦ d₁ • x) (fun x ↦ d₂ • x) 0 x₀ :=
  isAdmissibleG_iff.mpr ⟨Metric.isClosed_closedBall, convex_closedBall (0 : X) (1 / 2),
    isKappaAlphaNonexpansiveOn_smul_closedBall hκ₁ hκ₁β₁ hβ₁ (by norm_num) hc₁1 hc₁2,
    isKappaAlphaNonexpansiveOn_smul_closedBall hκ₂ hκ₂β₂ hβ₂ (by norm_num) hc₂1 hc₂2,
    isAlphaNonexpansiveOn_smul_closedBall hα₁0 hα₁1 (by norm_num) hd₁,
    isAlphaNonexpansiveOn_smul_closedBall hα₂0 hα₂1 (by norm_num) hd₂,
    Metric.mem_closedBall_self (by norm_num),
    by simp [IsFixedPt], by simp [IsFixedPt], by simp [IsFixedPt], by simp [IsFixedPt], hx₀⟩

/-- Nonnegativity of `upperBoundG` for parameters in $[0, 1]$. -/
theorem upperBoundG_nonneg {α₁ α₂ β₁ β₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ upperBoundG α₁ α₂ β₁ β₂ a b n :=
  upperBoundG_def α₁ α₂ β₁ β₂ a b n ▸ Finset.prod_nonneg fun k _ ↦
    mul_nonneg (affine_mem_Icc hβ₁0 hβ₁1 hα₁0 hα₁1 (ha k).1 (ha k).2).1
      (affine_mem_Icc hβ₂0 hβ₂1 hα₂0 hα₂1 (hb k).1 (hb k).2).1

/-- Upper bound `upperBoundG ≤ 1` for parameters in $[0, 1]$. -/
theorem upperBoundG_le_one {α₁ α₂ β₁ β₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1)
    (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    upperBoundG α₁ α₂ β₁ β₂ a b n ≤ 1 :=
  upperBoundG_def α₁ α₂ β₁ β₂ a b n ▸ Finset.prod_le_one₀
    (fun k _ ↦ mul_nonneg (affine_mem_Icc hβ₁0 hβ₁1 hα₁0 hα₁1 (ha k).1 (ha k).2).1
      (affine_mem_Icc hβ₂0 hβ₂1 hα₂0 hα₂1 (hb k).1 (hb k).2).1)
    (fun k _ ↦ by
      have hu := affine_mem_Icc hβ₁0 hβ₁1 hα₁0 hα₁1 (ha k).1 (ha k).2
      have hv := affine_mem_Icc hβ₂0 hβ₂1 hα₂0 hα₂1 (hb k).1 (hb k).2
      nlinarith [hu.1, hu.2, hv.1, hv.2])

/-- Step-by-step upper error estimate $\|x_{n+1} - x^*\| \le \mathcal{U}_n^G \|x_0 - x^*\|$
for `(G)` (Theorem 3.6, `\label{theo-U-G}`). -/
theorem generalizedIterG_norm_sub_le_upperBoundG {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁) (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStarS₁ : IsFixedPt S₁ xStar)
    (hxStarS₂ : IsFixedPt S₂ xStar) (hxStarT₁ : IsFixedPt T₁ xStar)
    (hxStarT₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      upperBoundG α₁ α₂ β₁ β₂ a b n * ‖x₀ - xStar‖ := by
  obtain ⟨hα₁0, hα₁1, hmapT₁, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₁
  obtain ⟨hα₂0, hα₂1, hmapT₂, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₂
  have hβ₁0 : 0 ≤ β₁ := hS₁.nonneg_kappa.trans hS₁.kappa_le_alpha
  have hβ₂0 : 0 ≤ β₂ := hS₂.nonneg_kappa.trans hS₂.kappa_le_alpha
  have hstep : ∀ k, ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ (k + 1) - xStar‖ ≤
      ((β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k)) *
        ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ k - xStar‖ := fun k ↦ by
    have hxk := generalizedIterG_mem hΩ hS₁.mapsTo hS₂.mapsTo hmapT₁ hmapT₂ ha hb hx₀ k
    rw [generalizedIterG_succ, mul_comm (β₁ + _), mul_assoc]
    exact (norm_convex_combo_sub_le (hb k).1 (hb k).2 hS₂ hT₂ hxStarΩ hxStarS₂ hxStarT₂
      (convex_combo_mapsTo_mem hΩ hS₁.mapsTo hmapT₁ (ha k) hxk)).trans
      (mul_le_mul_of_nonneg_left
        (norm_convex_combo_sub_le (ha k).1 (ha k).2 hS₁ hT₁ hxStarΩ hxStarS₁ hxStarT₁ hxk)
        (affine_mem_Icc hβ₂0 hS₂.alpha_le_one hα₂0 hα₂1 (hb k).1 (hb k).2).1)
  induction n with
  | zero => rw [upperBoundG_def, Finset.prod_range_one]; simpa using hstep 0
  | succ n ih =>
    rw [upperBoundG_def, Finset.prod_range_succ, ← upperBoundG_def,
      mul_comm (upperBoundG α₁ α₂ β₁ β₂ a b n), mul_assoc]
    exact (hstep (n + 1)).trans (mul_le_mul_of_nonneg_left ih (mul_nonneg
      (affine_mem_Icc hβ₁0 hS₁.alpha_le_one hα₁0 hα₁1 (ha (n + 1)).1 (ha (n + 1)).2).1
      (affine_mem_Icc hβ₂0 hS₂.alpha_le_one hα₂0 hα₂1 (hb (n + 1)).1 (hb (n + 1)).2).1))

/-- Step-by-step upper error estimate $\|x_{n+1} - x^*\| \le \mathcal{U}_n^G \|x_0 - x^*\|$
when $S_1, S_2$ are $\beta_i$-nonexpansive (Theorem 3.6, `\label{theo-U-G}`). -/
theorem generalizedIterG_norm_sub_le_upperBoundG_of_alpha {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsAlphaNonexpansiveOn Ω β₁ S₁) (hS₂ : IsAlphaNonexpansiveOn Ω β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStarS₁ : IsFixedPt S₁ xStar)
    (hxStarS₂ : IsFixedPt S₂ xStar) (hxStarT₁ : IsFixedPt T₁ xStar)
    (hxStarT₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ (n + 1) - xStar‖ ≤
      upperBoundG α₁ α₂ β₁ β₂ a b n * ‖x₀ - xStar‖ := by
  rw [isAlphaNonexpansiveOn_def] at hS₁ hS₂
  exact generalizedIterG_norm_sub_le_upperBoundG hΩ ha hb hS₁ hS₂ hT₁ hT₂
    hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀ n

/-- `upperBoundG` is an upper error bound for `(G)` (Theorem 3.6, `\label{theo-U-G}`). -/
theorem isUpperErrorBound_upperBoundG {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁) (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStarS₁ : IsFixedPt S₁ xStar)
    (hxStarS₂ : IsFixedPt S₂ xStar) (hxStarT₁ : IsFixedPt T₁ xStar)
    (hxStarT₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    IsUpperErrorBound (upperBoundG α₁ α₂ β₁ β₂ a b)
      (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) xStar := by
  obtain ⟨hα₁0, hα₁1, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₁
  obtain ⟨hα₂0, hα₂1, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₂
  rw [isUpperErrorBound_iff, generalizedIterG_zero]
  exact ⟨upperBoundG_nonneg hα₁0 hα₁1 hα₂0 hα₂1 (hS₁.nonneg_kappa.trans hS₁.kappa_le_alpha)
    hS₁.alpha_le_one (hS₂.nonneg_kappa.trans hS₂.kappa_le_alpha) hS₂.alpha_le_one ha hb,
    generalizedIterG_norm_sub_le_upperBoundG hΩ ha hb hS₁ hS₂ hT₁ hT₂ hxStarΩ
      hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀⟩

/-- `upperBoundG` is the optimal upper error bound of `(G)` in any nontrivial real normed space,
attained on $\Omega = \overline{B}(0, 1/2)$ by $S_i(x) = \beta_i x$, $T_i(x) = \alpha_i x$,
$x^* = 0$, and $\|x_0\| = 1/4$ (Theorem 3.6, `\label{theo-U-G}`). -/
theorem isOptimalUpperErrorBound_upperBoundG {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X]
    {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₁β₁ : κ₁ ≤ β₁) (hβ₁ : β₁ ≤ 1)
    (hκ₂ : 0 ≤ κ₂) (hκ₂β₂ : κ₂ ≤ β₂) (hβ₂ : β₂ ≤ 1)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    IsOptimalUpperErrorBound
      (fun t : Set X × (X → X) × (X → X) × (X → X) × (X → X) × X × X ↦
        IsAdmissibleG t.1 κ₁ κ₂ β₁ β₂ α₁ α₂ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
          t.2.2.2.2.2.1 t.2.2.2.2.2.2)
      (fun t ↦ generalizedIterG t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 a b t.2.2.2.2.2.2)
      (fun t ↦ t.2.2.2.2.2.1) (upperBoundG α₁ α₂ β₁ β₂ a b) := by
  rw [isOptimalUpperErrorBound_iff]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · obtain ⟨_, hΩ, hS₁, hS₂, hT₁, hT₂, hxStarΩ, hfp₁, hfp₂, hfp₃, hfp₄, hx₀⟩ :=
      isAdmissibleG_iff.mp ht
    exact isUpperErrorBound_upperBoundG hΩ ha hb hS₁ hS₂ hT₁ hT₂ hxStarΩ hfp₁ hfp₂ hfp₃ hfp₄ hx₀
  · obtain ⟨x₀, hx₀_ball, hx₀_ne, _⟩ :=
      exists_mem_closedBall_norm_eq (X := X) (r := 1 / 4) (by norm_num)
    have hβ₁0 : 0 ≤ β₁ := hκ₁.trans hκ₁β₁
    have hβ₂0 : 0 ≤ β₂ := hκ₂.trans hκ₂β₂
    refine ⟨(Metric.closedBall (0 : X) (1 / 2), fun x ↦ β₁ • x, fun x ↦ β₂ • x,
      fun x ↦ α₁ • x, fun x ↦ α₂ • x, 0, x₀),
      isAdmissibleG_smul_closedBall hκ₁ hκ₁β₁ hβ₁ hκ₂ hκ₂β₂ hβ₂ hα₁0 hα₁1 hα₂0 hα₂1
        (by rw [abs_of_nonneg hβ₁0]; exact hκ₁β₁) (by rw [abs_of_nonneg hβ₁0])
        (by rw [abs_of_nonneg hβ₂0]; exact hκ₂β₂) (by rw [abs_of_nonneg hβ₂0])
        (by rw [abs_of_nonneg hα₁0]) (by rw [abs_of_nonneg hα₂0])
        (Metric.closedBall_subset_closedBall (by norm_num) hx₀_ball),
      by simp [generalizedIterG_zero, hx₀_ne], fun n ↦ ?_⟩
    dsimp only
    rw [generalizedIterG_smul, generalizedIterG_zero, ← upperBoundG_def, sub_zero, sub_zero,
      norm_smul, Real.norm_of_nonneg
        (upperBoundG_nonneg hα₁0 hα₁1 hα₂0 hα₂1 hβ₁0 hβ₁ hβ₂0 hβ₂ ha hb n)]

/-- Counterexample to the unguarded equivalence `\eqref{iff-Un-G}` in Theorem 3.6
(`\label{theo-U-G}`): when $\alpha_1 = 0$, $\alpha_2 = \beta_1 = \beta_2 = \kappa_2 = 1$,
$\kappa_1 = 0$, $a_0 = 1$, $a_{k+1} = 0$, and $b_k = 0$, $\mathcal{U}_n^G = 0 \to 0$ yet the
series converges. -/
theorem theorem_3_6_zero_factor_counterexample :
    let α₁ : ℝ := 0; let α₂ : ℝ := 1; let β₁ : ℝ := 1; let β₂ : ℝ := 1
    let κ₁ : ℝ := 0; let κ₂ : ℝ := 1
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0; let b : ℕ → ℝ := fun _ ↦ 0
    0 ≤ κ₁ ∧ κ₁ ≤ β₁ ∧ β₁ ≤ 1 ∧ 0 ≤ κ₂ ∧ κ₂ ≤ β₂ ∧ β₂ ≤ 1 ∧
      α₁ ∈ Icc (0 : ℝ) 1 ∧ α₂ ∈ Icc (0 : ℝ) 1 ∧
      0 < α₁ + α₂ + β₁ + β₂ ∧ α₁ + α₂ + β₁ + β₂ < 4 ∧
      (∀ k, a k ∈ Icc (0 : ℝ) 1) ∧ (∀ k, b k ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (upperBoundG α₁ α₂ β₁ β₂ a b) atTop (nhds 0) ∧
      Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
        (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)) := by
  dsimp only
  have hU_zero : ∀ n : ℕ, upperBoundG 0 1 1 1 (fun k ↦ if k = 0 then 1 else 0)
      (fun _ ↦ 0) n = 0 := fun n ↦ upperBoundG_def 0 1 1 1 _ _ n ▸
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by norm_num)
  exact ⟨le_rfl, zero_le_one, le_rfl, zero_le_one, le_rfl, le_rfl,
    ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num,
    fun k ↦ by split_ifs <;> norm_num, fun _ ↦ by norm_num,
    tendsto_const_nhds.congr fun n ↦ (hU_zero n).symm,
    (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun k ↦ by split_ifs <;> norm_num⟩

/-- Exact characterization of $\lim_{n \to \infty} \mathcal{U}_n^G = 0$ without positivity
assumptions (Theorem 3.6, `\label{theo-U-G}`). -/
theorem tendsto_upperBoundG_zero_iff_or_exists_zero {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    Tendsto (upperBoundG α₁ α₂ β₁ β₂ a b) atTop (nhds 0) ↔
      (∃ k, (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k) = 0) ∨
        ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
          (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)) := by
  have hu : ∀ k, β₁ + (α₁ - β₁) * a k ∈ Icc (0 : ℝ) 1 :=
    fun k ↦ affine_mem_Icc hβ₁0 hβ₁1 hα₁0 hα₁1 (ha k).1 (ha k).2
  have hv : ∀ k, β₂ + (α₂ - β₂) * b k ∈ Icc (0 : ℝ) 1 :=
    fun k ↦ affine_mem_Icc hβ₂0 hβ₂1 hα₂0 hα₂1 (hb k).1 (hb k).2
  have hf1 : ∀ k, (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k) ≤ 1 :=
    fun k ↦ by nlinarith [(hu k).1, (hu k).2, (hv k).1, (hv k).2]
  have hcomp : ∀ k,
      (1 / 2) * ((1 - α₁) * a k + (1 - α₂) * b k +
        (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)) ≤
      1 - (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k) ∧
      1 - (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k) ≤
      (1 - α₁) * a k + (1 - α₂) * b k + (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k) := fun k ↦ by
    have hbnds := one_sub_mul_bounds_of_mem_Icc
      (⟨sub_nonneg.mpr (hu k).2, sub_le_self 1 (hu k).1⟩ :
        1 - (β₁ + (α₁ - β₁) * a k) ∈ Icc (0 : ℝ) 1)
      (⟨sub_nonneg.mpr (hv k).2, sub_le_self 1 (hv k).1⟩ :
        1 - (β₂ + (α₂ - β₂) * b k) ∈ Icc (0 : ℝ) 1)
    rwa [show 1 - (1 - (1 - (β₁ + (α₁ - β₁) * a k))) * (1 - (1 - (β₂ + (α₂ - β₂) * b k))) =
        1 - (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k) by ring,
      show (1 - (β₁ + (α₁ - β₁) * a k)) + (1 - (β₂ + (α₂ - β₂) * b k)) =
        (1 - α₁) * a k + (1 - α₂) * b k + (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)
        by ring] at hbnds
  rw [show upperBoundG α₁ α₂ β₁ β₂ a b = fun n ↦ ∏ k ∈ Finset.range (n + 1),
      ((β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k)) from
      funext (upperBoundG_def α₁ α₂ β₁ β₂ a b),
    tendsto_prod_range_succ_zero_iff_exists_zero_or_not_summable_sub
      (fun k ↦ mul_nonneg (hu k).1 (hv k).1) hf1,
    show Summable (fun k ↦ 1 - (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k)) ↔
        Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
          (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)) from
      ⟨fun h ↦ Summable.of_nonneg_of_le (fun k ↦ by
        have := (ha k).1; have := (ha k).2; have := (hb k).1; have := (hb k).2; nlinarith)
        (fun k ↦ by linarith [(hcomp k).1]) (h.mul_left 2),
        fun h ↦ Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (hf1 k))
          (fun k ↦ (hcomp k).2) h⟩]

/-- Sufficient divergence criterion for $\lim_{n \to \infty} \mathcal{U}_n^G = 0$
(Theorem 3.6, `\label{theo-U-G}`). -/
theorem tendsto_upperBoundG_zero_of_not_summable {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (hdiv : ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
      (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k))) :
    Tendsto (upperBoundG α₁ α₂ β₁ β₂ a b) atTop (nhds 0) :=
  (tendsto_upperBoundG_zero_iff_or_exists_zero
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁0 hβ₁1 hβ₂0 hβ₂1 ha hb).mpr (Or.inr hdiv)

/-- Necessary and sufficient series divergence criterion for $\lim_{n \to \infty} \mathcal{U}_n^G
= 0$ when all step factors are strictly positive (Theorem 3.6, `\label{iff-Un-G}`). -/
theorem tendsto_upperBoundG_zero_iff {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ k, 0 < (β₁ + (α₁ - β₁) * a k) * (β₂ + (α₂ - β₂) * b k)) :
    Tendsto (upperBoundG α₁ α₂ β₁ β₂ a b) atTop (nhds 0) ↔
      ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
        (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)) := by
  rw [tendsto_upperBoundG_zero_iff_or_exists_zero
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁0 hβ₁1 hβ₂0 hβ₂1 ha hb,
    or_iff_right fun ⟨k, hk⟩ ↦ (hpos k).ne' hk]

/-- Specialization of `tendsto_upperBoundG_zero_iff` when
$\alpha_1, \alpha_2, \beta_1, \beta_2 \in (0, 1)$. -/
theorem tendsto_upperBoundG_zero_iff_of_Ioo {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Ioo (0 : ℝ) 1)
    (hβ₁ : β₁ ∈ Ioo (0 : ℝ) 1) (hβ₂ : β₂ ∈ Ioo (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) :
    Tendsto (upperBoundG α₁ α₂ β₁ β₂ a b) atTop (nhds 0) ↔
      ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
        (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k)) :=
  tendsto_upperBoundG_zero_iff hα₁.1.le hα₁.2.le hα₂.1.le hα₂.2.le
    hβ₁.1.le hβ₁.2.le hβ₂.1.le hβ₂.2.le ha hb fun k ↦
      mul_pos (affine_pos_of_pos hβ₁.1 hα₁.1 (ha k).1 (ha k).2)
        (affine_pos_of_pos hβ₂.1 hα₂.1 (hb k).1 (hb k).2)

/-- Nonnegativity of `lowerBoundG` under $a_n \le \kappa_1 / (\kappa_1 + \alpha_1)$ and
$b_n \le \kappa_2 / (\kappa_2 + \alpha_2)$. -/
theorem lowerBoundG_nonneg {κ₁ κ₂ α₁ α₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {a b : ℕ → ℝ}
    (ha_le : ∀ n, a n ≤ κ₁ / (κ₁ + α₁)) (hb_le : ∀ n, b n ≤ κ₂ / (κ₂ + α₂)) (n : ℕ) :
    0 ≤ lowerBoundG κ₁ κ₂ α₁ α₂ a b n :=
  lowerBoundG_def κ₁ κ₂ α₁ α₂ a b n ▸ Finset.prod_nonneg fun k _ ↦
    mul_nonneg (lower_factor_nonneg hκ₁ hα₁ (ha_le k)) (lower_factor_nonneg hκ₂ hα₂ (hb_le k))

/-- Step-by-step lower error estimate $\mathcal{L}_n^G \|x_0 - x^*\| \le \|x_{n+1} - x^*\|$
for `(G)` (Theorem 3.7, `\label{theo-L-G}`). -/
theorem lowerBoundG_mul_le_generalizedIterG_norm_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ κ₁ / (κ₁ + α₁)) (hb_le : ∀ n, b n ≤ κ₂ / (κ₂ + α₂))
    {S₁ S₂ T₁ T₂ : X → X} (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁)
    (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂) (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁)
    (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (n : ℕ) :
    lowerBoundG κ₁ κ₂ α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
      ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ (n + 1) - xStar‖ := by
  obtain ⟨hα₁0, _, hmapT₁, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₁
  obtain ⟨hα₂0, _, hmapT₂, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₂
  have hstep : ∀ k, ((κ₁ - (κ₁ + α₁) * a k) * (κ₂ - (κ₂ + α₂) * b k)) *
      ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ k - xStar‖ ≤
      ‖generalizedIterG S₁ S₂ T₁ T₂ a b x₀ (k + 1) - xStar‖ := fun k ↦ by
    have hxk := generalizedIterG_mem hΩ hS₁.mapsTo hS₂.mapsTo hmapT₁ hmapT₂ ha hb hx₀ k
    rw [generalizedIterG_succ, mul_comm (κ₁ - _), mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (le_norm_convex_combo_sub (ha k).1 (ha k).2 hS₁ hT₁ hxStarΩ hxStarS₁ hxStarT₁ hxk)
      (lower_factor_nonneg hS₂.nonneg_kappa hα₂0 (hb_le k))).trans
      (le_norm_convex_combo_sub (hb k).1 (hb k).2 hS₂ hT₂ hxStarΩ hxStarS₂ hxStarT₂
        (convex_combo_mapsTo_mem hΩ hS₁.mapsTo hmapT₁ (ha k) hxk))
  induction n with
  | zero => rw [lowerBoundG_def, Finset.prod_range_one]; simpa using hstep 0
  | succ n ih =>
    rw [lowerBoundG_def, Finset.prod_range_succ, ← lowerBoundG_def,
      mul_comm (lowerBoundG κ₁ κ₂ α₁ α₂ a b n), mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (mul_nonneg
      (lower_factor_nonneg hS₁.nonneg_kappa hα₁0 (ha_le (n + 1)))
      (lower_factor_nonneg hS₂.nonneg_kappa hα₂0 (hb_le (n + 1))))).trans (hstep (n + 1))

/-- `lowerBoundG` is a lower error bound for `(G)` (Theorem 3.7, `\label{theo-L-G}`). -/
theorem isLowerErrorBound_lowerBoundG {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ κ₁ / (κ₁ + α₁)) (hb_le : ∀ n, b n ≤ κ₂ / (κ₂ + α₂))
    {S₁ S₂ T₁ T₂ : X → X} (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁)
    (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂) (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁)
    (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    IsLowerErrorBound (lowerBoundG κ₁ κ₂ α₁ α₂ a b)
      (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) xStar := by
  obtain ⟨hα₁0, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₁
  obtain ⟨hα₂0, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₂
  rw [isLowerErrorBound_iff, generalizedIterG_zero]
  exact ⟨lowerBoundG_nonneg hS₁.nonneg_kappa hS₂.nonneg_kappa hα₁0 hα₂0 ha_le hb_le,
    lowerBoundG_mul_le_generalizedIterG_norm_sub hΩ ha hb ha_le hb_le
      hS₁ hS₂ hT₁ hT₂ hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀⟩

/-- `lowerBoundG` is the optimal lower error bound of `(G)` in any nontrivial real normed space,
attained on $\Omega = \overline{B}(0, 1/2)$ by $S_i(x) = \kappa_i x$, $T_i(x) = -\alpha_i x$,
$x^* = 0$, and $\|x_0\| = 1/4$ (Theorem 3.7, `\label{theo-L-G}`). -/
theorem isOptimalLowerErrorBound_lowerBoundG {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X]
    {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₁β₁ : κ₁ ≤ β₁) (hβ₁ : β₁ ≤ 1)
    (hκ₂ : 0 ≤ κ₂) (hκ₂β₂ : κ₂ ≤ β₂) (hβ₂ : β₂ ≤ 1)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ κ₁ / (κ₁ + α₁)) (hb_le : ∀ n, b n ≤ κ₂ / (κ₂ + α₂)) :
    IsOptimalLowerErrorBound
      (fun t : Set X × (X → X) × (X → X) × (X → X) × (X → X) × X × X ↦
        IsAdmissibleG t.1 κ₁ κ₂ β₁ β₂ α₁ α₂ t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
          t.2.2.2.2.2.1 t.2.2.2.2.2.2)
      (fun t ↦ generalizedIterG t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 a b t.2.2.2.2.2.2)
      (fun t ↦ t.2.2.2.2.2.1) (lowerBoundG κ₁ κ₂ α₁ α₂ a b) := by
  rw [isOptimalLowerErrorBound_iff]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · obtain ⟨_, hΩ, hS₁, hS₂, hT₁, hT₂, hxStarΩ, hfp₁, hfp₂, hfp₃, hfp₄, hx₀⟩ :=
      isAdmissibleG_iff.mp ht
    exact isLowerErrorBound_lowerBoundG hΩ ha hb ha_le hb_le
      hS₁ hS₂ hT₁ hT₂ hxStarΩ hfp₁ hfp₂ hfp₃ hfp₄ hx₀
  · obtain ⟨x₀, hx₀_ball, hx₀_ne, _⟩ :=
      exists_mem_closedBall_norm_eq (X := X) (r := 1 / 4) (by norm_num)
    refine ⟨(Metric.closedBall (0 : X) (1 / 2), fun x ↦ κ₁ • x, fun x ↦ κ₂ • x,
      fun x ↦ (-α₁) • x, fun x ↦ (-α₂) • x, 0, x₀),
      isAdmissibleG_smul_closedBall hκ₁ hκ₁β₁ hβ₁ hκ₂ hκ₂β₂ hβ₂ hα₁0 hα₁1 hα₂0 hα₂1
        (by rw [abs_of_nonneg hκ₁]) (by rw [abs_of_nonneg hκ₁]; exact hκ₁β₁)
        (by rw [abs_of_nonneg hκ₂]) (by rw [abs_of_nonneg hκ₂]; exact hκ₂β₂)
        (by rw [abs_neg, abs_of_nonneg hα₁0]) (by rw [abs_neg, abs_of_nonneg hα₂0])
        (Metric.closedBall_subset_closedBall (by norm_num) hx₀_ball),
      by simp [generalizedIterG_zero, hx₀_ne], fun n ↦ ?_⟩
    dsimp only
    rw [generalizedIterG_smul, generalizedIterG_zero,
      show (∏ k ∈ Finset.range (n + 1), ((κ₁ + (-α₁ - κ₁) * a k) * (κ₂ + (-α₂ - κ₂) * b k))) =
        lowerBoundG κ₁ κ₂ α₁ α₂ a b n from by
          rw [lowerBoundG_def]; exact Finset.prod_congr rfl fun k _ ↦ by ring,
      sub_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (lowerBoundG_nonneg hκ₁ hκ₂ hα₁0 hα₂0 ha_le hb_le n)]

/-- When $\kappa_1 < 1$ or $\kappa_2 < 1$, $\lim_{n \to \infty} \mathcal{L}_n^G = 0$
(Theorem 3.7(i), `\label{theo-L-G}`). -/
theorem tendsto_lowerBoundG_zero_of_lt_one {κ₁ κ₂ α₁ α₂ : ℝ}
    (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ ≤ 1) (hκ₂0 : 0 ≤ κ₂) (hκ₂1 : κ₂ ≤ 1)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ κ₁ / (κ₁ + α₁)) (hb_le : ∀ n, b n ≤ κ₂ / (κ₂ + α₂))
    (hlt : κ₁ < 1 ∨ κ₂ < 1) :
    Tendsto (lowerBoundG κ₁ κ₂ α₁ α₂ a b) atTop (nhds 0) := by
  have hstep : ∀ k, (κ₁ - (κ₁ + α₁) * a k) * (κ₂ - (κ₂ + α₂) * b k) ≤ min κ₁ κ₂ := fun k ↦
    (mul_le_mul (lower_factor_le hκ₁0 hα₁ (ha k).1) (lower_factor_le hκ₂0 hα₂ (hb k).1)
      (lower_factor_nonneg hκ₂0 hα₂ (hb_le k)) hκ₁0).trans
      (mul_le_min_of_Icc hκ₁0 hκ₁1 hκ₂0 hκ₂1)
  refine squeeze_zero (lowerBoundG_nonneg hκ₁0 hκ₂0 hα₁ hα₂ ha_le hb_le) (fun n ↦ ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_min hκ₁0 hκ₂0) (min_lt_iff.mpr hlt)).comp
      (tendsto_add_atTop_nat 1))
  dsimp only [Function.comp_apply]
  induction n with
  | zero => rw [lowerBoundG_def, Finset.prod_range_one, pow_one]; exact hstep 0
  | succ n ih =>
    rw [lowerBoundG_def, Finset.prod_range_succ, ← lowerBoundG_def, pow_succ]
    exact mul_le_mul ih (hstep (n + 1))
      (mul_nonneg (lower_factor_nonneg hκ₁0 hα₁ (ha_le (n + 1)))
        (lower_factor_nonneg hκ₂0 hα₂ (hb_le (n + 1))))
      (pow_nonneg (le_min hκ₁0 hκ₂0) (n + 1))

/-- Counterexample to the unguarded equivalence in Theorem 3.7(ii) (`\label{theo-L-G}`):
when $\alpha_1 = \alpha_2 = 1/2$, $\beta_1 = \beta_2 = \kappa_1 = \kappa_2 = 1$, $a_0 = 2/3$,
$a_{k+1} = 0$, and $b_k = 0$, all non-strict step bounds hold and $\mathcal{L}_n^G = 0 \to 0$,
yet $\sum_{n \in \mathbb{N}} (a_n + b_n) = 2/3 < +\infty$. -/
theorem theorem_3_7_part2_boundary_counterexample :
    let α₁ : ℝ := 1 / 2; let α₂ : ℝ := 1 / 2; let β₁ : ℝ := 1; let β₂ : ℝ := 1
    let κ₁ : ℝ := 1; let κ₂ : ℝ := 1
    let a : ℕ → ℝ := fun n ↦ if n = 0 then 2 / 3 else 0; let b : ℕ → ℝ := fun _ ↦ 0
    0 ≤ κ₁ ∧ κ₁ ≤ β₁ ∧ β₁ ≤ 1 ∧ 0 ≤ κ₂ ∧ κ₂ ≤ β₂ ∧ β₂ ≤ 1 ∧
      α₁ ∈ Icc (0 : ℝ) 1 ∧ α₂ ∈ Icc (0 : ℝ) 1 ∧
      0 < α₁ + α₂ + β₁ + β₂ ∧ α₁ + α₂ + β₁ + β₂ < 4 ∧ κ₁ = 1 ∧ κ₂ = 1 ∧
      (∀ n, a n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, b n ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, a n ≤ κ₁ / (κ₁ + α₁)) ∧ (∀ n, b n ≤ κ₂ / (κ₂ + α₂)) ∧
      Tendsto (lowerBoundG κ₁ κ₂ α₁ α₂ a b) atTop (nhds 0) ∧
      Summable (fun n ↦ a n + b n) := by
  dsimp only
  have hL_zero : ∀ n : ℕ, lowerBoundG 1 1 (1 / 2) (1 / 2)
      (fun k ↦ if k = 0 then 2 / 3 else 0) (fun _ ↦ 0) n = 0 := fun n ↦
    lowerBoundG_def 1 1 (1 / 2) (1 / 2) _ _ n ▸
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos n)) (by norm_num)
  exact ⟨zero_le_one, le_rfl, le_rfl, zero_le_one, le_rfl, le_rfl,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    rfl, rfl, fun n ↦ by split_ifs <;> norm_num, fun _ ↦ by norm_num,
    fun n ↦ by split_ifs <;> norm_num, fun _ ↦ by norm_num,
    tendsto_const_nhds.congr fun n ↦ (hL_zero n).symm,
    (hasSum_ite_eq 0 (2 / 3 : ℝ)).summable.congr fun n ↦ by split_ifs <;> norm_num⟩

/-- Exact characterization of $\lim_{n \to \infty} \mathcal{L}_n^G = 0$ when $\kappa_1 = \kappa_2
= 1$ under the non-strict bounds $a_n \le 1 / (1 + \alpha_1)$, $b_n \le 1 / (1 + \alpha_2)$
(Theorem 3.7(ii), `\label{theo-L-G}`). -/
theorem tendsto_lowerBoundG_zero_iff_of_eq_one_le {κ₁ κ₂ α₁ α₂ : ℝ}
    (hκ₁ : κ₁ = 1) (hκ₂ : κ₂ = 1) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_le : ∀ n, a n ≤ 1 / (1 + α₁)) (hb_le : ∀ n, b n ≤ 1 / (1 + α₂)) :
    Tendsto (lowerBoundG κ₁ κ₂ α₁ α₂ a b) atTop (nhds 0) ↔
      (∃ k, a k = 1 / (1 + α₁) ∨ b k = 1 / (1 + α₂)) ∨ ¬ Summable (fun n ↦ a n + b n) := by
  subst hκ₁; subst hκ₂
  have h1α₁ : 0 < 1 + α₁ := by linarith
  have h1α₂ : 0 < 1 + α₂ := by linarith
  have hu : ∀ k, (1 + α₁) * a k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg h1α₁.le (ha k).1, by rw [mul_comm]; exact (le_div_iff₀ h1α₁).mp (ha_le k)⟩
  have hv : ∀ k, (1 + α₂) * b k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨mul_nonneg h1α₂.le (hb k).1, by rw [mul_comm]; exact (le_div_iff₀ h1α₂).mp (hb_le k)⟩
  have hf1 : ∀ k, (1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k) ≤ 1 := fun k ↦ by
    nlinarith [(hu k).1, (hu k).2, (hv k).1, (hv k).2]
  rw [show lowerBoundG 1 1 α₁ α₂ a b = fun n ↦ ∏ k ∈ Finset.range (n + 1),
      ((1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k)) from
      funext (lowerBoundG_def 1 1 α₁ α₂ a b),
    tendsto_prod_range_succ_zero_iff_exists_zero_or_not_summable_sub
      (fun k ↦ mul_nonneg (sub_nonneg.mpr (hu k).2) (sub_nonneg.mpr (hv k).2)) hf1]
  have hex_iff : (∃ k, (1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k) = 0) ↔
      (∃ k, a k = 1 / (1 + α₁) ∨ b k = 1 / (1 + α₂)) :=
    exists_congr fun k ↦ by
      rw [mul_eq_zero]
      exact or_congr ⟨fun h ↦ (eq_div_iff h1α₁.ne').mpr (by linarith),
        fun h ↦ by rw [eq_div_iff h1α₁.ne'] at h; linarith⟩
        ⟨fun h ↦ (eq_div_iff h1α₂.ne').mpr (by linarith),
        fun h ↦ by rw [eq_div_iff h1α₂.ne'] at h; linarith⟩
  have hlin : Summable (fun k ↦ (1 + α₁) * a k + (1 + α₂) * b k) ↔
      Summable (fun k ↦ a k + b k) := by
    rw [summable_const_mul_add_const_mul_iff (fun k ↦ (ha k).1) (fun k ↦ (hb k).1) h1α₁ h1α₂,
      ← summable_const_mul_add_const_mul_iff (fun k ↦ (ha k).1) (fun k ↦ (hb k).1)
        zero_lt_one zero_lt_one]
    simp only [one_mul]
  rw [hex_iff, show Summable (fun k ↦ 1 - (1 - (1 + α₁) * a k) * (1 - (1 + α₂) * b k)) ↔
      Summable (fun k ↦ a k + b k) from by
    rw [← hlin]
    exact ⟨fun h ↦ Summable.of_nonneg_of_le (fun k ↦ add_nonneg (hu k).1 (hv k).1)
      (fun k ↦ by linarith [(one_sub_mul_bounds_of_mem_Icc (hu k) (hv k)).1]) (h.mul_left 2),
      fun h ↦ Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr (hf1 k))
        (fun k ↦ (one_sub_mul_bounds_of_mem_Icc (hu k) (hv k)).2) h⟩]

/-- When $\kappa_1 = \kappa_2 = 1$ and $a_n < 1 / (1 + \alpha_1)$, $b_n < 1 / (1 + \alpha_2)$,
$\lim_{n \to \infty} \mathcal{L}_n^G = 0 \iff \sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$
(Theorem 3.7(ii), `\label{theo-L-G}`). -/
theorem tendsto_lowerBoundG_zero_iff_of_eq_one {κ₁ κ₂ α₁ α₂ : ℝ}
    (hκ₁ : κ₁ = 1) (hκ₂ : κ₂ = 1) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ n, a n < 1 / (1 + α₁)) (hb_lt : ∀ n, b n < 1 / (1 + α₂)) :
    Tendsto (lowerBoundG κ₁ κ₂ α₁ α₂ a b) atTop (nhds 0) ↔
      ¬ Summable (fun n ↦ a n + b n) := by
  rw [tendsto_lowerBoundG_zero_iff_of_eq_one_le hκ₁ hκ₂ hα₁ hα₂ ha hb
    (fun n ↦ (ha_lt n).le) (fun n ↦ (hb_lt n).le),
    or_iff_right fun ⟨k, hk⟩ ↦ hk.elim (fun h ↦ (ha_lt k).ne h) (fun h ↦ (hb_lt k).ne h)]

end AdmissibilityAndBounds

section Corollary38CounterexamplesAndRepairs

private lemma isAdmissibleG_univ_id {κ₁ κ₂ α₂ : ℝ} (hκ₁0 : 0 ≤ κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hκ₂0 : 0 ≤ κ₂) (hκ₂1 : κ₂ ≤ 1) {T₂ : ℝ → ℝ} (hT₂ : IsAlphaNonexpansiveOn Set.univ α₂ T₂)
    (hfp : IsFixedPt T₂ 0) :
    IsAdmissibleG (Set.univ : Set ℝ) κ₁ κ₂ 1 1 1 α₂ id id id T₂ 0 1 :=
  isAdmissibleG_iff.mpr ⟨isClosed_univ, convex_univ,
    isKappaAlphaNonexpansiveOn_iff.mpr ⟨hκ₁0, hκ₁1, le_rfl, mapsTo_univ _ _, fun ξ _ η _ ↦ by
      dsimp only [id_eq]
      exact ⟨mul_le_of_le_one_left (norm_nonneg _) hκ₁1, by linarith [norm_nonneg (ξ - η)]⟩⟩,
    isKappaAlphaNonexpansiveOn_iff.mpr ⟨hκ₂0, hκ₂1, le_rfl, mapsTo_univ _ _, fun ξ _ η _ ↦ by
      dsimp only [id_eq]
      exact ⟨mul_le_of_le_one_left (norm_nonneg _) hκ₂1, by linarith [norm_nonneg (ξ - η)]⟩⟩,
    isAlphaNonexpansiveOn_iff.mpr ⟨zero_le_one, le_rfl, mapsTo_univ _ _, fun _ _ _ _ ↦ by simp⟩,
    hT₂, mem_univ _, rfl, rfl, rfl, hfp, mem_univ _⟩

/-- Counterexample to Corollary 3.8(i) (`\label{cor-G}`) even under strict step bounds
$a_n < \frac{\kappa_1}{\kappa_1 + \alpha_1} = \frac{1}{3}$ and
$b_n < \frac{\kappa_2}{\kappa_2 + \alpha_2} = \frac{2}{3}$, $\min\{\kappa_1, \kappa_2\} < 1$,
and $x_0 \ne x^*$: $x_n^G = 1$ for all $n \in \mathbb{N}$. -/
theorem cor38_part1_counterexample :
    let Ω : Set ℝ := Set.univ; let α₁ : ℝ := 1; let α₂ : ℝ := 1 / 2
    let β₁ : ℝ := 1; let β₂ : ℝ := 1; let κ₁ : ℝ := 1 / 2; let κ₂ : ℝ := 1
    let a : ℕ → ℝ := fun _ ↦ 0; let b : ℕ → ℝ := fun _ ↦ 0
    let S₁ : ℝ → ℝ := id; let S₂ : ℝ → ℝ := id; let T₁ : ℝ → ℝ := id
    let T₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x; let xStar : ℝ := 0; let x₀ : ℝ := 1
    IsAdmissibleG Ω κ₁ κ₂ β₁ β₂ α₁ α₂ S₁ S₂ T₁ T₂ xStar x₀ ∧
      0 < α₁ + α₂ + β₁ + β₂ ∧ α₁ + α₂ + β₁ + β₂ < 4 ∧
      (∀ n, a n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, b n ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, a n < κ₁ / (κ₁ + α₁)) ∧ (∀ n, b n < κ₂ / (κ₂ + α₂)) ∧
      min κ₁ κ₂ < 1 ∧ x₀ ≠ xStar ∧
      (∀ n, generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n = 1) ∧
      ¬ Tendsto (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) atTop (nhds xStar) := by
  dsimp only
  have hadm := isAdmissibleG_univ_id (κ₁ := 1 / 2) (κ₂ := 1) (α₂ := 1 / 2)
    (by norm_num) (by norm_num) zero_le_one le_rfl (T₂ := fun x ↦ (1 / 2) * x)
    (isAlphaNonexpansiveOn_iff.mpr ⟨by norm_num, by norm_num, mapsTo_univ _ _, fun ξ _ η _ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]⟩)
    (by simp [IsFixedPt])
  have hconst : ∀ n, generalizedIterG (id : ℝ → ℝ) id id (fun x ↦ (1 / 2) * x)
      (fun _ ↦ 0) (fun _ ↦ 0) 1 n = 1 := fun n ↦
    Nat.rec (generalizedIterG_zero _ _ _ _ _ _ _)
      (fun _ ih ↦ by rw [generalizedIterG_succ, ih]; simp) n
  refine ⟨hadm, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, by norm_num, hconst, fun hlim ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)
  norm_num at h10

/-- Counterexample to Corollary 3.8(ii) (`\label{cor-G}`) even under strict step bounds
$a_n = \frac{1}{3} < \frac{1}{2} = \frac{\kappa_1}{\kappa_1 + \alpha_1}$,
$b_n = 0 < 1 = \frac{\kappa_2}{\kappa_2 + \alpha_2}$, $\kappa_1 = \kappa_2 = 1$,
$\sum (a_n + b_n) = +\infty$, and $x_0 \ne x^*$: $x_n^G = 1$ for all $n \in \mathbb{N}$. -/
theorem cor38_part2_counterexample :
    let Ω : Set ℝ := Set.univ; let α₁ : ℝ := 1; let α₂ : ℝ := 0
    let β₁ : ℝ := 1; let β₂ : ℝ := 1; let κ₁ : ℝ := 1; let κ₂ : ℝ := 1
    let a : ℕ → ℝ := fun _ ↦ 1 / 3; let b : ℕ → ℝ := fun _ ↦ 0
    let S₁ : ℝ → ℝ := id; let S₂ : ℝ → ℝ := id; let T₁ : ℝ → ℝ := id
    let T₂ : ℝ → ℝ := fun _ ↦ 0; let xStar : ℝ := 0; let x₀ : ℝ := 1
    IsAdmissibleG Ω κ₁ κ₂ β₁ β₂ α₁ α₂ S₁ S₂ T₁ T₂ xStar x₀ ∧
      0 < α₁ + α₂ + β₁ + β₂ ∧ α₁ + α₂ + β₁ + β₂ < 4 ∧
      (∀ n, a n ∈ Icc (0 : ℝ) 1) ∧ (∀ n, b n ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, a n < κ₁ / (κ₁ + α₁)) ∧ (∀ n, b n < κ₂ / (κ₂ + α₂)) ∧
      κ₁ = 1 ∧ κ₂ = 1 ∧ ¬ Summable (fun n ↦ a n + b n) ∧ x₀ ≠ xStar ∧
      (∀ n, generalizedIterG S₁ S₂ T₁ T₂ a b x₀ n = 1) ∧
      ¬ Tendsto (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) atTop (nhds xStar) := by
  dsimp only
  have hadm := isAdmissibleG_univ_id (κ₁ := 1) (κ₂ := 1) (α₂ := 0)
    zero_le_one le_rfl zero_le_one le_rfl (T₂ := fun _ : ℝ ↦ (0 : ℝ))
    (isAlphaNonexpansiveOn_iff.mpr ⟨le_rfl, zero_le_one, mapsTo_univ _ _, fun _ _ _ _ ↦ by simp⟩)
    rfl
  have hconst : ∀ n, generalizedIterG (id : ℝ → ℝ) id id (fun _ ↦ 0)
      (fun _ ↦ 1 / 3) (fun _ ↦ 0) 1 n = 1 := fun n ↦
    Nat.rec (generalizedIterG_zero _ _ _ _ _ _ _)
      (fun _ ih ↦ by rw [generalizedIterG_succ, ih]; dsimp only [id_eq]; norm_num) n
  have hnot_sum : ¬ Summable (fun _ : ℕ ↦ (1 / 3 : ℝ) + 0) := fun hsum ↦ by
    have h10 : (1 / 3 : ℝ) + 0 = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
    norm_num at h10
  refine ⟨hadm, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, rfl, rfl, hnot_sum, by norm_num,
    hconst, fun hlim ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)
  norm_num at h10

/-- Repaired general convergence theorem for `(G)` (Corollary 3.8, `\label{cor-G}`):
$(1 - \alpha_1)\sum a_k + (1 - \alpha_2)\sum b_k + (1 - \beta_1)\sum (1 - a_k) +
(1 - \beta_2)\sum (1 - b_k) = +\infty \implies x_n^G \to x^*$. -/
theorem tendsto_generalizedIterG_of_not_summable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) {S₁ S₂ T₁ T₂ : X → X}
    (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁) (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂)
    (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁) (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂)
    {xStar : X} (hxStarΩ : xStar ∈ Ω) (hxStarS₁ : IsFixedPt S₁ xStar)
    (hxStarS₂ : IsFixedPt S₂ xStar) (hxStarT₁ : IsFixedPt T₁ xStar)
    (hxStarT₂ : IsFixedPt T₂ xStar) {x₀ : X} (hx₀ : x₀ ∈ Ω)
    (hdiv : ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k +
      (1 - β₁) * (1 - a k) + (1 - β₂) * (1 - b k))) :
    Tendsto (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) atTop (nhds xStar) := by
  obtain ⟨hα₁0, hα₁1, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₁
  obtain ⟨hα₂0, hα₂1, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₂
  have hU := tendsto_upperBoundG_zero_of_not_summable hα₁0 hα₁1 hα₂0 hα₂1
    (hS₁.nonneg_kappa.trans hS₁.kappa_le_alpha) hS₁.alpha_le_one
    (hS₂.nonneg_kappa.trans hS₂.kappa_le_alpha) hS₂.alpha_le_one ha hb hdiv
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_add_atTop_iff_nat 1).mp (squeeze_zero (fun _ ↦ norm_nonneg _)
      (generalizedIterG_norm_sub_le_upperBoundG hΩ ha hb hS₁ hS₂ hT₁ hT₂ hxStarΩ
        hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀)
      (by simpa using hU.mul_const ‖x₀ - xStar‖))))

/-- Repaired Corollary 3.8(ii) (`\label{cor-G}`): when $\kappa_1 = \kappa_2 = 1$,
$\alpha_1 < 1$, $\alpha_2 < 1$, and $\sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$,
$x_n^G \to x^*$. -/
theorem tendsto_generalizedIterG_of_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ = 1) (hκ₂ : κ₂ = 1) (hα₁_lt : α₁ < 1) (hα₂_lt : α₂ < 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    {S₁ S₂ T₁ T₂ : X → X} (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁)
    (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂) (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁)
    (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (hdiv : ¬ Summable (fun n ↦ a n + b n)) :
    Tendsto (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) atTop (nhds xStar) := by
  have hβ₁ : β₁ = 1 := le_antisymm hS₁.alpha_le_one (hκ₁ ▸ hS₁.kappa_le_alpha)
  have hβ₂ : β₂ = 1 := le_antisymm hS₂.alpha_le_one (hκ₂ ▸ hS₂.kappa_le_alpha)
  refine tendsto_generalizedIterG_of_not_summable hΩ ha hb hS₁ hS₂ hT₁ hT₂ hxStarΩ
    hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀ (fun hsum ↦ hdiv ?_)
  have hboth := (summable_const_mul_add_const_mul_iff (fun k ↦ (ha k).1) (fun k ↦ (hb k).1)
    (sub_pos.mpr hα₁_lt) (sub_pos.mpr hα₂_lt)).mp (hsum.congr fun k ↦ by simp [hβ₁, hβ₂])
  exact hboth.1.add hboth.2

/-- Repaired equivalence `\eqref{dl-1.7}` in Corollary 3.8 (`\label{cor-G}`): when
$\kappa_1 = \kappa_2 = 1$, $\alpha_1 < 1$, $\alpha_2 < 1$, $a_n < 1 / (1 + \alpha_1)$,
$b_n < 1 / (1 + \alpha_2)$, and $x_0 \ne x^*$,
$x_n^G \to x^* \iff \sum_{n \in \mathbb{N}} (a_n + b_n) = +\infty$. -/
theorem tendsto_generalizedIterG_iff_of_eq_one {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Ω : Set X} (hΩ : Convex ℝ Ω) {α₁ α₂ β₁ β₂ κ₁ κ₂ : ℝ}
    (hκ₁ : κ₁ = 1) (hκ₂ : κ₂ = 1) (hα₁_lt : α₁ < 1) (hα₂_lt : α₂ < 1)
    {a b : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (ha_lt : ∀ n, a n < 1 / (1 + α₁)) (hb_lt : ∀ n, b n < 1 / (1 + α₂))
    {S₁ S₂ T₁ T₂ : X → X} (hS₁ : IsKappaAlphaNonexpansiveOn Ω κ₁ β₁ S₁)
    (hS₂ : IsKappaAlphaNonexpansiveOn Ω κ₂ β₂ S₂) (hT₁ : IsAlphaNonexpansiveOn Ω α₁ T₁)
    (hT₂ : IsAlphaNonexpansiveOn Ω α₂ T₂) {xStar : X} (hxStarΩ : xStar ∈ Ω)
    (hxStarS₁ : IsFixedPt S₁ xStar) (hxStarS₂ : IsFixedPt S₂ xStar)
    (hxStarT₁ : IsFixedPt T₁ xStar) (hxStarT₂ : IsFixedPt T₂ xStar)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) (hx₀_ne : x₀ ≠ xStar) :
    Tendsto (generalizedIterG S₁ S₂ T₁ T₂ a b x₀) atTop (nhds xStar) ↔
      ¬ Summable (fun n ↦ a n + b n) := by
  obtain ⟨hα₁0, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₁
  obtain ⟨hα₂0, _⟩ := isAlphaNonexpansiveOn_iff.mp hT₂
  refine ⟨fun hconv ↦ ?_, tendsto_generalizedIterG_of_eq_one hΩ hκ₁ hκ₂ hα₁_lt hα₂_lt
    ha hb hS₁ hS₂ hT₁ hT₂ hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀⟩
  have ha_le : ∀ n, a n ≤ κ₁ / (κ₁ + α₁) := fun n ↦ by subst hκ₁; exact (ha_lt n).le
  have hb_le : ∀ n, b n ≤ κ₂ / (κ₂ + α₂) := fun n ↦ by subst hκ₂; exact (hb_lt n).le
  have hL_mul : Tendsto (fun n ↦ lowerBoundG κ₁ κ₂ α₁ α₂ a b n * ‖x₀ - xStar‖)
      atTop (nhds 0) :=
    squeeze_zero (fun n ↦ mul_nonneg (lowerBoundG_nonneg hS₁.nonneg_kappa hS₂.nonneg_kappa
        hα₁0 hα₂0 ha_le hb_le n) (norm_nonneg _))
      (lowerBoundG_mul_le_generalizedIterG_norm_sub hΩ ha hb ha_le hb_le
        hS₁ hS₂ hT₁ hT₂ hxStarΩ hxStarS₁ hxStarS₂ hxStarT₁ hxStarT₂ hx₀)
      ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hconv)))
  have hL : Tendsto (lowerBoundG κ₁ κ₂ α₁ α₂ a b) atTop (nhds 0) := by
    simpa [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₀_ne))]
      using hL_mul.mul_const ‖x₀ - xStar‖⁻¹
  exact (tendsto_lowerBoundG_zero_iff_of_eq_one hκ₁ hκ₂ hα₁0 hα₂0 ha hb ha_lt hb_lt).mp hL

end Corollary38CounterexamplesAndRepairs

end Papers.arxiv_2510_16403
