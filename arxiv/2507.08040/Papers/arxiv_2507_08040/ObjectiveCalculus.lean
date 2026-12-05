module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny,
"Conditional Probability formula as a consequence of the Insufficient Reason Principle",
arXiv:2507.08040 (v1), https://arxiv.org/abs/2507.08040v1.
Original paper copyright (c) 2025 Alexander Dukhovny, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2507_08040/README.md.
-/

public import Papers.arxiv_2507_08040.Defs

/-!
# Calculus of the Two-Step Relative Divergence Objective

First and second derivatives, strict concavity on $(0, 1)$, unique critical point $x = p_1 / p_2$,
optimal value $\log p_2$, and unique global maximizer characterization for the two-step relative
divergence objective $q(x) = -x \log(x / p_1) - (1 - x) \log((1 - x) / (p_2 - p_1))$ of
arXiv:2507.08040 (v1). All results use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_08040.hasDerivAt_cpObjective`,
  `Papers.arxiv_2507_08040.deriv_cpObjective`,
  `Papers.arxiv_2507_08040.hasDerivAt_deriv_cpObjective`,
  `Papers.arxiv_2507_08040.deriv_deriv_cpObjective`,
  `Papers.arxiv_2507_08040.deriv_deriv_cpObjective_neg`.
- `Papers.arxiv_2507_08040.strictConcaveOn_cpObjective`,
  `Papers.arxiv_2507_08040.div_mem_Ioo_of_pos_of_lt`,
  `Papers.arxiv_2507_08040.deriv_cpObjective_eq_zero_iff`,
  `Papers.arxiv_2507_08040.cpObjective_div_self`,
  `Papers.arxiv_2507_08040.cpObjective_lt_cpObjective_div_of_ne`,
  `Papers.arxiv_2507_08040.isMaxOn_cpObjective_div`,
  `Papers.arxiv_2507_08040.isMaxOn_cpObjective_iff`.
-/

public section

open InformationTheory MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2507_08040

section ObjectiveCalculus

/-- First derivative of `cpObjective p₁ p₂` at $x \in (0, 1)$ when $0 < p_1 < p_2$:
$q'(x) = \log(1 - x) - \log x + \log p_1 - \log(p_2 - p_1)$. -/
theorem hasDerivAt_cpObjective {p₁ p₂ x : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (cpObjective p₁ p₂)
      (Real.log (1 - x) - Real.log x + Real.log p₁ - Real.log (p₂ - p₁)) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have hp₁0 : p₁ ≠ 0 := hp₁.ne'
  have hp₁₂0 : p₂ - p₁ ≠ 0 := (sub_pos.2 hp₁₂).ne'
  have hxp₁ : x / p₁ ≠ 0 := div_ne_zero hx0 hp₁0
  have hx1p : (1 - x) / (p₂ - p₁) ≠ 0 := div_ne_zero hx1 hp₁₂0
  have hd_id : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub hd_id
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (t / p₁)) ((1 / p₁) / (x / p₁)) x :=
    (hd_id.div_const p₁).log hxp₁
  have hd_log2 :
      HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / (p₂ - p₁)))
        (((0 - 1) / (p₂ - p₁)) / ((1 - x) / (p₂ - p₁))) x :=
    (hd_sub.div_const (p₂ - p₁)).log hx1p
  have hd_term1 :
      HasDerivAt (fun t : ℝ ↦ -t * Real.log (t / p₁))
        ((-1) * Real.log (x / p₁) + (-x) * ((1 / p₁) / (x / p₁))) x :=
    hd_id.fun_neg.fun_mul hd_log1
  have hd_term2 :
      HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log ((1 - t) / (p₂ - p₁)))
        ((0 - 1) * Real.log ((1 - x) / (p₂ - p₁)) +
          (1 - x) * (((0 - 1) / (p₂ - p₁)) / ((1 - x) / (p₂ - p₁)))) x :=
    hd_sub.fun_mul hd_log2
  have hd := hd_term1.fun_sub hd_term2
  rw [cpObjective_def]
  refine hd.congr_deriv ?_
  rw [Real.log_div hx0 hp₁0, Real.log_div hx1 hp₁₂0]
  field_simp
  ring

/-- Pointwise formula for `deriv (cpObjective p₁ p₂) x` on $(0, 1)$ when $0 < p_1 < p_2$. -/
theorem deriv_cpObjective {p₁ p₂ x : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (cpObjective p₁ p₂) x =
      Real.log (1 - x) - Real.log x + Real.log p₁ - Real.log (p₂ - p₁) :=
  (hasDerivAt_cpObjective hp₁ hp₁₂ hx).deriv

/-- Second derivative of `cpObjective p₁ p₂` at $x \in (0, 1)$ when $0 < p_1 < p_2$:
$q''(x) = -((1 - x) x)^{-1}$. -/
theorem hasDerivAt_deriv_cpObjective {p₁ p₂ x : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv (cpObjective p₁ p₂)) (-(((1 - x) * x)⁻¹)) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have hev : deriv (cpObjective p₁ p₂) =ᶠ[nhds x]
      fun y ↦ Real.log (1 - y) - Real.log y + Real.log p₁ - Real.log (p₂ - p₁) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_cpObjective hp₁ hp₁₂ hy
  have hd_sub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((0 - 1) / (1 - x)) x :=
    hd_sub.log hx1
  have hd2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hd : HasDerivAt
      (fun y ↦ Real.log (1 - y) - Real.log y + Real.log p₁ - Real.log (p₂ - p₁))
      ((0 - 1) / (1 - x) - x⁻¹ + 0 - 0) x :=
    ((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (Real.log p₁))).fun_sub
      (hasDerivAt_const x (Real.log (p₂ - p₁)))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp
  ring

/-- Pointwise formula for the second derivative `deriv (deriv (cpObjective p₁ p₂)) x` on $(0, 1)$
when $0 < p_1 < p_2$. -/
theorem deriv_deriv_cpObjective {p₁ p₂ x : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (deriv (cpObjective p₁ p₂)) x = -(((1 - x) * x)⁻¹) :=
  (hasDerivAt_deriv_cpObjective hp₁ hp₁₂ hx).deriv

/-- On $(0, 1)$, the second derivative of `cpObjective p₁ p₂` is strictly negative when
$0 < p_1 < p_2$. -/
theorem deriv_deriv_cpObjective_neg {p₁ p₂ x : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (deriv (cpObjective p₁ p₂)) x < 0 := by
  rw [deriv_deriv_cpObjective hp₁ hp₁₂ hx]
  have hpos : 0 < (1 - x) * x := mul_pos (sub_pos.2 hx.2) hx.1
  exact neg_lt_zero.2 (inv_pos.2 hpos)

/-- When $0 < p_1 < p_2$, `cpObjective p₁ p₂` is strictly concave on $(0, 1)$. -/
theorem strictConcaveOn_cpObjective {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (cpObjective p₁ p₂) := by
  have hcont : ContinuousOn (cpObjective p₁ p₂) (Set.Ioo 0 1) :=
    fun x hx ↦ (hasDerivAt_cpObjective hp₁ hp₁₂ hx).continuousAt.continuousWithinAt
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo 0 1) hcont fun x hx ↦ ?_
  exact deriv_deriv_cpObjective_neg hp₁ hp₁₂ hx

/-- When $0 < p_1 < p_2$, the ratio $p_1 / p_2$ lies in the open unit interval $(0, 1)$. -/
theorem div_mem_Ioo_of_pos_of_lt {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    p₁ / p₂ ∈ Set.Ioo 0 1 :=
  ⟨div_pos hp₁ (hp₁.trans hp₁₂), (div_lt_one (hp₁.trans hp₁₂)).2 hp₁₂⟩

/-- For $0 < p_1 < p_2$ and $x \in (0, 1)$, `deriv (cpObjective p₁ p₂) x = 0` holds if and only if
$x = p_1 / p_2$. -/
theorem deriv_cpObjective_eq_zero_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv (cpObjective p₁ p₂) x = 0 ↔ x = p₁ / p₂ := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have hp₂ : 0 < p₂ := hp₁.trans hp₁₂
  have hp₁₂' : 0 < p₂ - p₁ := sub_pos.2 hp₁₂
  rw [deriv_cpObjective hp₁ hp₁₂ hx]
  have hlog_eq : Real.log (1 - x) - Real.log x + Real.log p₁ - Real.log (p₂ - p₁) = 0 ↔
      Real.log ((1 - x) * p₁) = Real.log (x * (p₂ - p₁)) := by
    rw [Real.log_mul hx1.ne' hp₁.ne', Real.log_mul hx0.ne' hp₁₂'.ne']
    constructor <;> intro h <;> linarith
  rw [hlog_eq, Real.log_injOn_pos.eq_iff (mul_pos hx1 hp₁) (mul_pos hx0 hp₁₂')]
  constructor
  · intro h
    have hmul : x * p₂ = p₁ := by linarith
    exact (eq_div_iff hp₂.ne').2 hmul
  · rintro rfl
    field_simp

/-- At the critical point $x = p_1 / p_2$ ($0 < p_1 < p_2$), `cpObjective p₁ p₂ (p₁ / p₂)` equals
$\log p_2$. -/
theorem cpObjective_div_self {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    cpObjective p₁ p₂ (p₁ / p₂) = Real.log p₂ := by
  have hp₁0 : p₁ ≠ 0 := hp₁.ne'
  have hp₂0 : p₂ ≠ 0 := (hp₁.trans hp₁₂).ne'
  have hp₁₂0 : p₂ - p₁ ≠ 0 := (sub_pos.2 hp₁₂).ne'
  rw [cpObjective_apply]
  have h1 : (p₁ / p₂) / p₁ = p₂⁻¹ := by
    field_simp
  have h2 : (1 - p₁ / p₂) / (p₂ - p₁) = p₂⁻¹ := by
    field_simp
  rw [h1, h2, Real.log_inv]
  ring

/-- Strict global maximum inequality on $(0, 1)$: for $0 < p_1 < p_2$ and $x \in (0, 1)$ with
$x \ne p_1 / p_2$, `cpObjective p₁ p₂ x < cpObjective p₁ p₂ (p₁ / p₂)`. -/
theorem cpObjective_lt_cpObjective_div_of_ne {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hne : x ≠ p₁ / p₂) :
    cpObjective p₁ p₂ x < cpObjective p₁ p₂ (p₁ / p₂) := by
  set x₀ : ℝ := p₁ / p₂
  have hx₀ : x₀ ∈ Set.Ioo 0 1 := div_mem_Ioo_of_pos_of_lt hp₁ hp₁₂
  have hd₀ : HasDerivAt (cpObjective p₁ p₂) 0 x₀ := by
    have hd := hasDerivAt_cpObjective hp₁ hp₁₂ hx₀
    have hz : deriv (cpObjective p₁ p₂) x₀ = 0 :=
      (deriv_cpObjective_eq_zero_iff hp₁ hp₁₂ hx₀).2 rfl
    rw [hd.deriv] at hz
    exact hz ▸ hd
  have hsc := strictConcaveOn_cpObjective hp₁ hp₁₂
  rcases lt_trichotomy x x₀ with hlt | hEq | hgt
  · have hslope := hsc.lt_slope_of_hasDerivAt hx hx₀ hlt hd₀
    rw [slope_def_field] at hslope
    have hpos := div_pos_iff.1 hslope
    rcases hpos with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  · exact absurd hEq hne
  · have hslope := hsc.slope_lt_of_hasDerivAt hx₀ hx hgt hd₀
    rw [slope_def_field] at hslope
    have hneg := div_neg_iff.1 hslope
    rcases hneg with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · linarith

/-- When $0 < p_1 < p_2$, `cpObjective p₁ p₂` attains its maximum over $(0, 1)$ at $p_1 / p_2$. -/
theorem isMaxOn_cpObjective_div {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    IsMaxOn (cpObjective p₁ p₂) (Set.Ioo 0 1) (p₁ / p₂) := by
  intro x hx
  rcases eq_or_ne x (p₁ / p₂) with rfl | hne
  · exact le_rfl
  · exact (cpObjective_lt_cpObjective_div_of_ne hp₁ hp₁₂ hx hne).le

/-- Unique maximizer characterization on $(0, 1)$: for $0 < p_1 < p_2$ and $x \in (0, 1)$,
`IsMaxOn (cpObjective p₁ p₂) (Set.Ioo 0 1) x` holds if and only if $x = p_1 / p_2$. -/
theorem isMaxOn_cpObjective_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    IsMaxOn (cpObjective p₁ p₂) (Set.Ioo 0 1) x ↔ x = p₁ / p₂ := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hne
    exact (cpObjective_lt_cpObjective_div_of_ne hp₁ hp₁₂ hx hne).not_ge
      (hmax (div_mem_Ioo_of_pos_of_lt hp₁ hp₁₂))
  · rintro rfl
    exact isMaxOn_cpObjective_div hp₁ hp₁₂

end ObjectiveCalculus

end Papers.arxiv_2507_08040
