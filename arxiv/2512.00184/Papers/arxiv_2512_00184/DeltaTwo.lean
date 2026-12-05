module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2512_00184.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The $\Delta_2$-Condition and Directional Derivative Characterization

This module formalizes Section 5 of Sergey G. Bobkov and Friedrich Götze, *On Subgradients of
Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions* (`arXiv:2512.00184v3`).

## Main declarations

- `Papers.arxiv_2512_00184.HasDelta2`, `Papers.arxiv_2512_00184.hasDelta2_iff`,
  `Papers.arxiv_2512_00184.hasDelta2_iff_one_le`, `Papers.arxiv_2512_00184.hasDelta2_iff_one`:
  the $\Delta_2$-condition (5.1) and equivalence with threshold $x_0 = 1$.
- `Papers.arxiv_2512_00184.deltaTwoRatio`, `Papers.arxiv_2512_00184.deltaTwoRatio_def`,
  `Papers.arxiv_2512_00184.hasDelta2_iff_bddAbove_two`, and
  `Papers.arxiv_2512_00184.hasDelta2_iff_bddAbove_deltaTwoRatio`: the radial growth function
  $R_L(r) = \sup_{\|x\| \ge 1} L(rx) / L(x)$ (5.3) and finiteness equivalence.
- `Papers.arxiv_2512_00184.deltaTwoRatio_nonneg`, `Papers.arxiv_2512_00184.deltaTwoRatio_mono`,
  `Papers.arxiv_2512_00184.convexOn_deltaTwoRatio`,
  `Papers.arxiv_2512_00184.deltaTwoRatio_zero`, `Papers.arxiv_2512_00184.deltaTwoRatio_pos`,
  `Papers.arxiv_2512_00184.deltaTwoRatio_one`,
  `Papers.arxiv_2512_00184.one_le_leftDirDeriv_deltaTwoRatio`,
  `Papers.arxiv_2512_00184.leftDirDeriv_le_rightDirDeriv_deltaTwoRatio`,
  `Papers.arxiv_2512_00184.deltaTwoRatio_mul_le`,
  `Papers.arxiv_2512_00184.deltaTwoRatio_le_rpow_right`,
  `Papers.arxiv_2512_00184.deltaTwoRatio_le_self_of_le_one`,
  `Papers.arxiv_2512_00184.one_sub_leftDirDeriv_mul_le_deltaTwoRatio`, and
  `Papers.arxiv_2512_00184.le_const_mul_norm_rpow_of_hasDelta2`: Proposition 5.1 (5.4) and the
  large-norm polynomial growth bound.
- `Papers.arxiv_2512_00184.sSup_dirDeriv_div_eq_sSup_subdiff`,
  `Papers.arxiv_2512_00184.sSup_dirDeriv_div_le_rightDirDeriv`,
  `Papers.arxiv_2512_00184.prop_5_2_iff`, `Papers.arxiv_2512_00184.prop_5_2_subdiff_iff`,
  `Papers.arxiv_2512_00184.prop_5_2_differentiable_iff`, and
  `Papers.arxiv_2512_00184.prop_5_2_legendre_iff`: Proposition 5.2 (5.7)–(5.8) and the
  equivalent Legendre–Fenchel conjugate criterion.
- `Papers.arxiv_2512_00184.quadCost_hasDelta2`: non-vacuity witness showing that $L(x) = x^2$
  on $\mathbb{R}$ satisfies all standing hypotheses of Section 5 with $R_L(2) = 4$.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Section 5 (lines 556–727):
  - Eq. (5.1) and threshold reduction $x_0 = 1$ (lines 563–567): `HasDelta2`, `hasDelta2_iff`,
    `hasDelta2_iff_one_le`, `hasDelta2_iff_one`.
  - Eq. (5.3) and finiteness equivalence (lines 585–589): `deltaTwoRatio`, `deltaTwoRatio_def`,
    `hasDelta2_iff_bddAbove_two`, `hasDelta2_iff_bddAbove_deltaTwoRatio`.
  - Proposition 5.1 (lines 592–633; Eq. (5.4)–(5.6)) and polynomial growth bound (lines 636–640):
    `deltaTwoRatio_nonneg` through `le_const_mul_norm_rpow_of_hasDelta2`.
  - Proposition 5.2 (lines 646–727; Eq. (5.7)–(5.8) and the conjugate display at lines 659–663):
    `sSup_dirDeriv_div_eq_sSup_subdiff`, `sSup_dirDeriv_div_le_rightDirDeriv`, `prop_5_2_iff`,
    `prop_5_2_subdiff_iff`, `prop_5_2_differentiable_iff`, `prop_5_2_legendre_iff`.

## Formalization notes

- In display (5.7) (`Orlicz-norms6-Revision2.tex`, line 649), the second supremum is written with
  $\langle x, y \rangle / L(x)$, whereas display (2.3) and line 676 write $\langle y, x \rangle$.
  In a real inner product space $\langle x, y \rangle = \langle y, x \rangle$.
-/

public section

namespace Papers.arxiv_2512_00184

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. The $\Delta_2$-Condition and Radial Growth Function $R_L$ -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The $\Delta_2$-condition (5.1): there exist $C > 0$ and $x_0 > 0$ such that
$L(2x) \le C L(x)$ whenever $\|x\| > x_0$. -/
@[expose] def HasDelta2 (L : E → ℝ) : Prop :=
  ∃ C > 0, ∃ x₀ > 0, ∀ x : E, x₀ < ‖x‖ → L ((2 : ℝ) • x) ≤ C * L x

/-- Definitional characterization of `HasDelta2`. -/
@[simp, grind =]
theorem hasDelta2_iff {L : E → ℝ} :
    HasDelta2 L ↔ ∃ C > 0, ∃ x₀ > 0, ∀ x : E, x₀ < ‖x‖ → L ((2 : ℝ) • x) ≤ C * L x :=
  Iff.rfl

/-- The radial growth function $R_L(r) = \sup_{\|x\| \ge 1} \frac{L(rx)}{L(x)}$ from (5.3). -/
@[expose] noncomputable def deltaTwoRatio (L : E → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | 1 ≤ ‖x‖})

/-- Definitional formula for `deltaTwoRatio`. -/
theorem deltaTwoRatio_def (L : E → ℝ) (r : ℝ) :
    deltaTwoRatio L r = sSup ((fun x : E ↦ L (r • x) / L x) '' {x : E | 1 ≤ ‖x‖}) :=
  rfl

end Definitions

section Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma cost_pos_of_one_le_norm {L : E → ℝ} (hL : IsRadialConvexCost L) {x : E}
    (hx : 1 ≤ ‖x‖) : 0 < L x :=
  hL.2.2.2 x (norm_pos_iff.mp (zero_lt_one.trans_le hx))

private lemma exists_unit_norm [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le), inv_mul_cancel₀ hvp.ne']

private lemma one_le_norm_nonempty [Nontrivial E] : {x : E | 1 ≤ ‖x‖}.Nonempty := by
  obtain ⟨u, hu⟩ := exists_unit_norm (E := E)
  exact ⟨u, by simp [hu]⟩

private lemma cost_smul_mono {L : E → ℝ} (hL : IsRadialConvexCost L) (x : E) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : L (a • x) ≤ L (b • x) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hb : 0 < b := lt_of_le_of_lt ha hlt
    have hcomb : (1 - a / b) • (0 : E) + (a / b) • (b • x) = a • x := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ a hb.ne']
    have hconv := hL.1.2 (mem_univ (0 : E)) (mem_univ (b • x))
      (sub_nonneg.mpr ((div_le_one hb).mpr hab)) (div_nonneg ha hb.le) (sub_add_cancel 1 (a / b))
    rw [hcomb, hL.2.2.1, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
    exact hconv.trans (mul_le_of_le_one_left (hL.2.1 (b • x)) ((div_le_one hb).mpr hab))

end Auxiliary

section ThresholdAndFiniteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under `IsRadialConvexCost L`, `HasDelta2 L` is equivalent to $L(2x) \le C L(x)$ for all
$\|x\| \ge 1$. -/
theorem hasDelta2_iff_one_le {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔ ∃ C > 0, ∀ x : E, 1 ≤ ‖x‖ → L ((2 : ℝ) • x) ≤ C * L x := by
  refine ⟨?_, fun ⟨C, hC, h⟩ ↦ ⟨C, hC, 1, zero_lt_one, fun x hx ↦ h x hx.le⟩⟩
  rintro ⟨C₀, hC₀, x₀, -, hC₀_bound⟩
  by_cases hx₀ : x₀ < 1
  · exact ⟨C₀, hC₀, fun x hx ↦ hC₀_bound x (lt_of_lt_of_le hx₀ hx)⟩
  · push Not at hx₀
    let A : Set E := closedBall (0 : E) x₀ ∩ {x : E | 1 ≤ ‖x‖}
    have hA_closed : IsClosed A :=
      isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)
    have hA_comp : IsCompact A :=
      (isCompact_closedBall (0 : E) x₀).of_isClosed_subset hA_closed inter_subset_left
    have hcont : Continuous L := continuous_of_convexOn_univ hL.1
    rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
    · refine ⟨C₀, hC₀, fun x hx ↦ hC₀_bound x ?_⟩
      by_contra hle
      push Not at hle
      have hxA : x ∈ A := ⟨mem_closedBall_zero_iff.mpr hle, hx⟩
      simp [hA_empty] at hxA
    · obtain ⟨xmin, hxmin, hmin⟩ := hA_comp.exists_isMinOn hA_ne hcont.continuousOn
      obtain ⟨xmax, -, hmax⟩ := hA_comp.exists_isMaxOn hA_ne
        (hcont.comp (continuous_const_smul (2 : ℝ))).continuousOn
      have hm_pos : 0 < L xmin := cost_pos_of_one_le_norm hL hxmin.2
      refine ⟨max C₀ (L ((2 : ℝ) • xmax) / L xmin) + 1, by positivity, fun x hx ↦ ?_⟩
      by_cases hle : ‖x‖ ≤ x₀
      · have hxA : x ∈ A := ⟨mem_closedBall_zero_iff.mpr hle, hx⟩
        have hnum : L ((2 : ℝ) • x) ≤ L ((2 : ℝ) • xmax) := hmax hxA
        have hden : L xmin ≤ L x := hmin hxA
        have hdiv : L ((2 : ℝ) • x) ≤ (L ((2 : ℝ) • xmax) / L xmin) * L x := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
          exact mul_le_mul hnum hden hm_pos.le (hL.2.1 _)
        exact hdiv.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (hL.2.1 x))
      · push Not at hle
        exact (hC₀_bound x hle).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (hL.2.1 x))

/-- Under `IsRadialConvexCost L`, `HasDelta2 L` is equivalent to holding with threshold
$x_0 = 1$ (line 567). -/
theorem hasDelta2_iff_one {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔ ∃ C > 0, ∀ x : E, 1 < ‖x‖ → L ((2 : ℝ) • x) ≤ C * L x :=
  ⟨fun h ↦ let ⟨C, hC, h1⟩ := (hasDelta2_iff_one_le hL).mp h
    ⟨C, hC, fun x hx ↦ h1 x hx.le⟩,
   fun ⟨C, hC, h1⟩ ↦ ⟨C, hC, 1, zero_lt_one, h1⟩⟩

/-- `HasDelta2 L` holds if and only if the ratio set defining $R_L(2)$ is bounded above. -/
theorem hasDelta2_iff_bddAbove_two {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔ BddAbove ((fun x : E ↦ L ((2 : ℝ) • x) / L x) '' {x : E | 1 ≤ ‖x‖}) := by
  rw [hasDelta2_iff_one_le hL]
  constructor
  · rintro ⟨C, -, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (cost_pos_of_one_le_norm hL hx)).mpr (hC x hx)
  · rintro ⟨M, hM⟩
    refine ⟨max M 1, by positivity, fun x hx ↦ ?_⟩
    have hle : L ((2 : ℝ) • x) / L x ≤ max M 1 :=
      (hM ⟨x, hx, rfl⟩).trans (le_max_left M 1)
    exact (div_le_iff₀ (cost_pos_of_one_le_norm hL hx)).mp hle

/-- Equivalence between `HasDelta2 L` and finiteness of $R_L(r)$ for all $r \ge 0$ (line 585). -/
theorem hasDelta2_iff_bddAbove_deltaTwoRatio {L : E → ℝ}
    (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔
      ∀ r : ℝ, 0 ≤ r → BddAbove ((fun x : E ↦ L (r • x) / L x) '' {x : E | 1 ≤ ‖x‖}) := by
  refine ⟨fun hΔ r hr ↦ ?_, fun h ↦ (hasDelta2_iff_bddAbove_two hL).mpr (h 2 zero_le_two)⟩
  obtain ⟨C, hC, hC_bound⟩ := (hasDelta2_iff_one_le hL).mp hΔ
  set C₁ : ℝ := max C 1
  have hC₁_ge_one : 1 ≤ C₁ := le_max_right C 1
  have hpow : ∀ (k : ℕ) {x : E}, 1 ≤ ‖x‖ → L (((2 : ℝ) ^ k) • x) ≤ C₁ ^ k * L x := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      have hnorm : 1 ≤ ‖((2 : ℝ) ^ k) • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hx
      have hstep : L ((2 : ℝ) • (((2 : ℝ) ^ k) • x)) ≤ C₁ * L (((2 : ℝ) ^ k) • x) :=
        (hC_bound _ hnorm).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (hL.2.1 _))
      calc L (((2 : ℝ) ^ (k + 1)) • x)
          = L ((2 : ℝ) • (((2 : ℝ) ^ k) • x)) := by rw [pow_succ', mul_smul]
        _ ≤ C₁ * L (((2 : ℝ) ^ k) • x) := hstep
        _ ≤ C₁ * (C₁ ^ k * L x) := mul_le_mul_of_nonneg_left (ih hx) (by positivity)
        _ = C₁ ^ (k + 1) * L x := by rw [pow_succ']; ring
  set k : ℕ := Nat.ceil r
  have hr_le : r ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil r).trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨C₁ ^ k, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [div_le_iff₀ (cost_pos_of_one_le_norm hL hx)]
  exact (cost_smul_mono hL x hr hr_le).trans (hpow k hx)

end ThresholdAndFiniteness

/-! ### 2. Proposition 5.1: Properties of $R_L$ -/

section Proposition51

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proposition 5.1(a): $R_L(r) \ge 0$ for every $r \in \mathbb{R}$. -/
theorem deltaTwoRatio_nonneg {L : E → ℝ} (hL : IsRadialConvexCost L) (r : ℝ) :
    0 ≤ deltaTwoRatio L r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact div_nonneg (hL.2.1 _) (hL.2.1 _)

/-- Proposition 5.1(a): $R_L(0) = 0$. -/
theorem deltaTwoRatio_zero [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    deltaTwoRatio L 0 = 0 := by
  have himg : ((fun x : E ↦ L ((0 : ℝ) • x) / L x) '' {x : E | 1 ≤ ‖x‖}) = {(0 : ℝ)} := by
    ext y
    simp only [zero_smul, hL.2.2.1, zero_div, mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := one_le_norm_nonempty (E := E)
    exact ⟨x₀, hx₀, hy.symm⟩
  rw [deltaTwoRatio_def, himg, csSup_singleton]

/-- Proposition 5.1(b): $R_L(1) = 1$. -/
theorem deltaTwoRatio_one [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    deltaTwoRatio L 1 = 1 := by
  have himg : ((fun x : E ↦ L ((1 : ℝ) • x) / L x) '' {x : E | 1 ≤ ‖x‖}) = {(1 : ℝ)} := by
    ext y
    simp only [one_smul, mem_image, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [div_self (cost_pos_of_one_le_norm hL hx).ne'] at hy
      exact hy.symm
    · obtain ⟨x₀, hx₀⟩ := one_le_norm_nonempty (E := E)
      exact ⟨x₀, hx₀, by rw [div_self (cost_pos_of_one_le_norm hL hx₀).ne', hy]⟩
  rw [deltaTwoRatio_def, himg, csSup_singleton]

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Proposition 5.1(a): $R_L$ is non-decreasing on $[0, \infty)$. -/
theorem deltaTwoRatio_mono {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L) :
    MonotoneOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) := by
  intro r hr s hs hrs
  have hne : ((fun x : E ↦ L (r • x) / L x) '' {x : E | 1 ≤ ‖x‖}).Nonempty :=
    (one_le_norm_nonempty (E := E)).image _
  have hbdd := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ s hs
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hle : L (r • x) / L x ≤ L (s • x) / L x :=
    div_le_div_of_nonneg_right (cost_smul_mono hL x hr hrs) (cost_pos_of_one_le_norm hL hx).le
  exact hle.trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Proposition 5.1(a): $R_L$ is convex on $[0, \infty)$. -/
theorem convexOn_deltaTwoRatio {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (deltaTwoRatio L) := by
  refine ⟨convex_Ici 0, fun r hr s hs a b ha hb hab ↦ ?_⟩
  rw [mem_Ici] at hr hs
  have hars : 0 ≤ a * r + b * s := by positivity
  have hne : ((fun x : E ↦ L ((a * r + b * s) • x) / L x) '' {x : E | 1 ≤ ‖x‖}).Nonempty :=
    (one_le_norm_nonempty (E := E)).image _
  have hbdd_r := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ r hr
  have hbdd_s := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ s hs
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hLx : 0 < L x := cost_pos_of_one_le_norm hL hx
  have hcomb : (a * r + b * s) • x = a • (r • x) + b • (s • x) := by
    rw [add_smul, mul_smul, mul_smul]
  have hconv := hL.1.2 (mem_univ (r • x)) (mem_univ (s • x)) ha hb hab
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hdiv : L ((a * r + b * s) • x) / L x ≤
      a * (L (r • x) / L x) + b * (L (s • x) / L x) := by
    rw [div_le_iff₀ hLx]
    calc L ((a * r + b * s) • x) ≤ a * L (r • x) + b * L (s • x) := hconv
      _ = (a * (L (r • x) / L x) + b * (L (s • x) / L x)) * L x := by field_simp [hLx.ne']
  have h1 : L (r • x) / L x ≤ deltaTwoRatio L r := le_csSup hbdd_r ⟨x, hx, rfl⟩
  have h2 : L (s • x) / L x ≤ deltaTwoRatio L s := le_csSup hbdd_s ⟨x, hx, rfl⟩
  rw [smul_eq_mul, smul_eq_mul]
  calc L ((a * r + b * s) • x) / L x
      ≤ a * (L (r • x) / L x) + b * (L (s • x) / L x) := hdiv
    _ ≤ a * deltaTwoRatio L r + b * deltaTwoRatio L s := by gcongr

/-- Proposition 5.1(a): $R_L(r) > 0$ for every $r > 0$. -/
theorem deltaTwoRatio_pos {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L)
    {r : ℝ} (hr : 0 < r) : 0 < deltaTwoRatio L r := by
  obtain ⟨x₀, hx₀⟩ := one_le_norm_nonempty (E := E)
  have hbdd := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ r hr.le
  have hx₀_ne : x₀ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx₀)
  have hnum : 0 < L (r • x₀) := hL.2.2.2 (r • x₀) (smul_ne_zero hr.ne' hx₀_ne)
  exact (div_pos hnum (cost_pos_of_one_le_norm hL hx₀)).trans_le (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)

/-- Proposition 5.1(b): $1 \le R_L'(1-)$. -/
theorem one_le_leftDirDeriv_deltaTwoRatio {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasDelta2 L) :
    1 ≤ TauCeti.leftDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  have hconv := convexOn_deltaTwoRatio hL hΔ
  have hsec := TauCeti.secant_le_leftDirDerivOn hconv (x := (1 : ℝ)) (u := (1 : ℝ))
    ⟨1, zero_lt_one, by norm_num⟩ zero_lt_one (by norm_num)
  rw [smul_eq_mul, mul_one, sub_self, deltaTwoRatio_one hL, deltaTwoRatio_zero hL,
    sub_zero, div_one] at hsec
  exact hsec

/-- Proposition 5.1(b): $R_L'(1-) \le R_L'(1+)$. -/
theorem leftDirDeriv_le_rightDirDeriv_deltaTwoRatio {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasDelta2 L) :
    TauCeti.leftDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 ≤
      TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 :=
  TauCeti.leftDirDerivOn_le_rightDirDerivOn (convexOn_deltaTwoRatio hL hΔ)
    ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1, zero_lt_one, by norm_num⟩

/-- Proposition 5.1(c): $R_L(rs) \le R_L(r) R_L(s)$ for all $r \ge 0$ and $s \ge 1$. -/
theorem deltaTwoRatio_mul_le {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 1 ≤ s) :
    deltaTwoRatio L (r * s) ≤ deltaTwoRatio L r * deltaTwoRatio L s := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hne : ((fun x : E ↦ L ((r * s) • x) / L x) '' {x : E | 1 ≤ ‖x‖}).Nonempty :=
    (one_le_norm_nonempty (E := E)).image _
  have hbdd_r := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ r hr
  have hbdd_s := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ s hs_pos.le
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsx_norm : 1 ≤ ‖s • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact one_le_mul_of_one_le_of_one_le hs hx
  have hLsx : 0 < L (s • x) := cost_pos_of_one_le_norm hL hsx_norm
  have h1 : L (r • (s • x)) / L (s • x) ≤ deltaTwoRatio L r :=
    le_csSup hbdd_r ⟨s • x, hsx_norm, rfl⟩
  have h2 : L (s • x) / L x ≤ deltaTwoRatio L s := le_csSup hbdd_s ⟨x, hx, rfl⟩
  calc L ((r * s) • x) / L x
      = (L (r • (s • x)) / L (s • x)) * (L (s • x) / L x) := by
        rw [mul_smul, div_mul_div_cancel₀ hLsx.ne']
    _ ≤ deltaTwoRatio L r * deltaTwoRatio L s :=
        mul_le_mul h1 h2 (div_nonneg (hL.2.1 _) (cost_pos_of_one_le_norm hL hx).le)
          (deltaTwoRatio_nonneg hL r)

private lemma deltaTwoRatio_pow_le {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L)
    {a : ℝ} (ha : 1 ≤ a) (m : ℕ) :
    deltaTwoRatio L (a ^ m) ≤ deltaTwoRatio L a ^ m := by
  induction m with
  | zero => simp [deltaTwoRatio_one hL]
  | succ m ih =>
    rw [pow_succ', pow_succ']
    refine (deltaTwoRatio_mul_le hL hΔ (zero_le_one.trans ha) (one_le_pow₀ ha)).trans ?_
    exact mul_le_mul_of_nonneg_left ih (deltaTwoRatio_nonneg hL a)

private lemma tendsto_slope_nhdsGT_zero {f : ℝ → ℝ} {f' : ℝ} (hder : HasDerivAt f f' 0) :
    Tendsto (fun t : ℝ ↦ (f t - f 0) / t) (𝓝[>] 0) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht)
  refine (hslope.mono_left hle).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope, sub_zero, div_eq_inv_mul]

/-- Proposition 5.1(d) (eq. (5.4), $r \ge 1$): $R_L(r) \le r^p$ where $p = R_L'(1+)$. -/
theorem deltaTwoRatio_le_rpow_right {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L)
    {r : ℝ} (hr : 1 ≤ r) :
    deltaTwoRatio L r ≤ r ^ TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  set p : ℝ := TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1
  rcases hr.eq_or_lt with rfl | hr_gt
  · simp [deltaTwoRatio_one hL]
  · have hp_ge_one : 1 ≤ p :=
      (one_le_leftDirDeriv_deltaTwoRatio hL hΔ).trans
        (leftDirDeriv_le_rightDirDeriv_deltaTwoRatio hL hΔ)
    have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge_one
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt
    have hconv := convexOn_deltaTwoRatio hL hΔ
    have hR1 : deltaTwoRatio L 1 = 1 := deltaTwoRatio_one hL
    have htend_R : Tendsto (fun t : ℝ ↦ (deltaTwoRatio L (1 + t) - 1) / t) (𝓝[>] 0) (𝓝 p) := by
      have h := TauCeti.tendsto_rightDirDerivOn hconv (x := (1 : ℝ)) (u := (1 : ℝ))
        (by norm_num) ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
      simpa [smul_eq_mul, mul_one, hR1, p] using h
    have hlim1 : Tendsto (fun t : ℝ ↦ deltaTwoRatio L (1 + t)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ t * ((deltaTwoRatio L (1 + t) - 1) / t) + 1) (𝓝[>] 0)
          (𝓝 (0 * p + 1)) :=
        (((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul htend_R).add
          tendsto_const_nhds
      rw [zero_mul, zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [mul_div_cancel₀ _ ht.ne', sub_add_cancel]
    have htend_log1 : Tendsto (fun t : ℝ ↦ Real.log (1 + t) / t) (𝓝[>] 0) (𝓝 1) := by
      have hder : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have hcomp := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp 0 h1
        rw [add_zero, inv_one, mul_one] at hcomp
        exact hcomp
      simpa [Real.log_one] using tendsto_slope_nhdsGT_zero hder
    have htend_logR : Tendsto (fun t : ℝ ↦ Real.log (deltaTwoRatio L (1 + t)) / t)
        (𝓝[>] 0) (𝓝 p) := by
      have hgt1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < deltaTwoRatio L (1 + t) := by
        filter_upwards [htend_R.eventually (lt_mem_nhds (half_lt_self hp_pos)),
          self_mem_nhdsWithin] with t ht (hpos : 0 < t)
        rw [lt_div_iff₀ hpos] at ht
        have hpos_prod : 0 < p / 2 * t := mul_pos (half_pos hp_pos) hpos
        linarith
      have hlog_slope : Tendsto (fun u : ℝ ↦ Real.log u / (u - 1)) (𝓝[>] 1) (𝓝 1) := by
        have hder : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
        have hslope := hasDerivAt_iff_tendsto_slope.mp hder
        have hle : 𝓝[>] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) := nhdsWithin_mono 1 (fun _ hu ↦ ne_of_gt hu)
        refine (hslope.mono_left hle).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
        simp [slope, Real.log_one, div_eq_inv_mul]
      have hcomp : Tendsto (fun t : ℝ ↦ Real.log (deltaTwoRatio L (1 + t)) /
          (deltaTwoRatio L (1 + t) - 1)) (𝓝[>] 0) (𝓝 1) :=
        hlog_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim1, hgt1⟩)
      have hprod := hcomp.mul htend_R
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hgt1] with t ht
      rw [div_mul_div_cancel₀ (sub_ne_zero.mpr ht.ne')]
    have htend_exp : Tendsto (fun t : ℝ ↦ deltaTwoRatio L (1 + t) *
        Real.exp ((Real.log (deltaTwoRatio L (1 + t)) / Real.log (1 + t)) * Real.log r))
        (𝓝[>] 0) (𝓝 (r ^ p)) := by
      have hquot : Tendsto (fun t : ℝ ↦ (Real.log (deltaTwoRatio L (1 + t)) / t) /
          (Real.log (1 + t) / t)) (𝓝[>] 0) (𝓝 (p / 1)) :=
        htend_logR.div htend_log1 one_ne_zero
      rw [div_one] at hquot
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hquot.mul_const (Real.log r))
      have hmul := hlim1.mul hexp
      have htarget : (1 : ℝ) * Real.exp (p * Real.log r) = r ^ p := by
        rw [one_mul, Real.rpow_def_of_pos (zero_lt_one.trans hr_gt), mul_comm]
      rw [htarget] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      rw [div_div_div_cancel_right₀ ht.ne']
    refine ge_of_tendsto htend_exp ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    set a : ℝ := 1 + t
    have ha_gt : 1 < a := by linarith
    have hloga_pos : 0 < Real.log a := Real.log_pos ha_gt
    set m : ℕ := Nat.floor (Real.log r / Real.log a) + 1
    have hm_gt : Real.log r / Real.log a < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ Real.log r / Real.log a + 1 := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (div_nonneg hlogr_pos.le hloga_pos.le)]
    have hr_le_am : r ≤ a ^ m := by
      rw [← Real.log_le_log_iff (zero_lt_one.trans hr_gt) (pow_pos (zero_lt_one.trans ha_gt) m),
        Real.log_pow]
      exact (div_lt_iff₀ hloga_pos).mp hm_gt |>.le
    have hRa_ge_one : 1 ≤ deltaTwoRatio L a := by
      rw [← hR1]
      exact deltaTwoRatio_mono hL hΔ (mem_Ici.mpr zero_le_one)
        (mem_Ici.mpr (zero_le_one.trans ha_gt.le)) ha_gt.le
    have hRa_pos : 0 < deltaTwoRatio L a := zero_lt_one.trans_le hRa_ge_one
    have hlogRa_nonneg : 0 ≤ Real.log (deltaTwoRatio L a) := Real.log_nonneg hRa_ge_one
    calc deltaTwoRatio L r
        ≤ deltaTwoRatio L (a ^ m) :=
          deltaTwoRatio_mono hL hΔ (zero_le_one.trans hr) (pow_nonneg (by linarith) m) hr_le_am
      _ ≤ deltaTwoRatio L a ^ m := deltaTwoRatio_pow_le hL hΔ ha_gt.le m
      _ = Real.exp ((m : ℝ) * Real.log (deltaTwoRatio L a)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hRa_pos, mul_comm]
      _ ≤ Real.exp ((Real.log r / Real.log a + 1) * Real.log (deltaTwoRatio L a)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm_le hlogRa_nonneg)
      _ = deltaTwoRatio L a *
            Real.exp ((Real.log (deltaTwoRatio L a) / Real.log a) * Real.log r) := by
          have hexp_add : (Real.log r / Real.log a + 1) * Real.log (deltaTwoRatio L a) =
              Real.log (deltaTwoRatio L a) +
                (Real.log (deltaTwoRatio L a) / Real.log a) * Real.log r := by ring
          rw [hexp_add, Real.exp_add, Real.exp_log hRa_pos]

/-- Convexity upper bound on $[0, 1]$: $R_L(r) \le r$ for $0 \le r \le 1$. -/
theorem deltaTwoRatio_le_self_of_le_one {L : E → ℝ} (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : deltaTwoRatio L r ≤ r := by
  have hconv := (convexOn_deltaTwoRatio hL hΔ).2 (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr zero_le_one) (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
  have hcomb : (1 - r) * (0 : ℝ) + r * 1 = r := by ring
  rw [smul_eq_mul, smul_eq_mul, hcomb, deltaTwoRatio_zero hL, deltaTwoRatio_one hL,
    smul_eq_mul, smul_eq_mul] at hconv
  linarith

/-- Convexity tangent lower bound on $[0, 1]$: $1 - R_L'(1-)(1 - r) \le R_L(r)$ for
$0 \le r \le 1$. -/
theorem one_sub_leftDirDeriv_mul_le_deltaTwoRatio {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasDelta2 L) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    1 - TauCeti.leftDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 * (1 - r) ≤
      deltaTwoRatio L r := by
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simp [deltaTwoRatio_one hL]
  · have ht : 0 < 1 - r := sub_pos.mpr hr_lt
    have hsec := TauCeti.secant_le_leftDirDerivOn (convexOn_deltaTwoRatio hL hΔ) (x := (1 : ℝ))
      (u := (1 : ℝ)) ⟨1, zero_lt_one, by norm_num⟩ ht
      (by rw [smul_eq_mul, mul_one, sub_sub_cancel]; exact mem_Ici.mpr hr0)
    rw [smul_eq_mul, mul_one, sub_sub_cancel, deltaTwoRatio_one hL, div_le_iff₀ ht] at hsec
    linarith

/-- Polynomial growth corollary (lines 636–640): under `HasDelta2 L`,
$L(x) \le \left(\sup_{\|u\| = 1} L(u)\right) \|x\|^p$ for all $\|x\| \ge 1$,
where $p = R_L'(1+)$. -/
theorem le_const_mul_norm_rpow_of_hasDelta2 {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hΔ : HasDelta2 L) {x : E} (hx : 1 ≤ ‖x‖) :
    L x ≤ sSup (L '' Metric.sphere (0 : E) 1) *
      ‖x‖ ^ TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
  set u : E := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by simp [hu_norm]
  have hu_one : 1 ≤ ‖u‖ := by simp [hu_norm]
  have hLu_pos : 0 < L u := cost_pos_of_one_le_norm hL hu_one
  have hxu : ‖x‖ • u = x := by
    rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have hbdd_R := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ ‖x‖ hx_pos.le
  have hbdd_S : BddAbove (L '' Metric.sphere (0 : E) 1) :=
    ((isCompact_sphere (0 : E) 1).image (continuous_of_convexOn_univ hL.1)).bddAbove
  have hratio : L (‖x‖ • u) / L u ≤ deltaTwoRatio L ‖x‖ := le_csSup hbdd_R ⟨u, hu_one, rfl⟩
  have hR_le : deltaTwoRatio L ‖x‖ ≤
      ‖x‖ ^ TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 :=
    deltaTwoRatio_le_rpow_right hL hΔ hx
  have hLu_le : L u ≤ sSup (L '' Metric.sphere (0 : E) 1) := le_csSup hbdd_S ⟨u, hu_mem, rfl⟩
  calc L x = L (‖x‖ • u) := by rw [hxu]
    _ = (L (‖x‖ • u) / L u) * L u := (div_mul_cancel₀ _ hLu_pos.ne').symm
    _ ≤ (‖x‖ ^ TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1) *
          sSup (L '' Metric.sphere (0 : E) 1) :=
        mul_le_mul (hratio.trans hR_le) hLu_le hLu_pos.le (Real.rpow_nonneg hx_pos.le _)
    _ = sSup (L '' Metric.sphere (0 : E) 1) *
          ‖x‖ ^ TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 := mul_comm _ _

end Proposition51

/-! ### 3. Proposition 5.2: Directional Derivative, Subgradient, and Conjugate Criteria -/

section Proposition52

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma dirDeriv_self_eq_sSup_subdiff {L : E → ℝ} (hL : IsRadialConvexCost L) (x : E) :
    dirDeriv L x x = sSup ((fun y : E ↦ ⟪x, y⟫) '' subdiff L x) := by
  have hg := isGreatest_inner_subdiff_eq_dirDeriv hL.1 x x
  have himg : ((fun y : E ↦ ⟪y, x⟫) '' subdiff L x) = ((fun y : E ↦ ⟪x, y⟫) '' subdiff L x) := by
    ext r
    simp only [mem_image, real_inner_comm]
  rw [himg] at hg
  exact hg.csSup_eq.symm

private lemma dirDeriv_self_div_eq_sSup_subdiff {L : E → ℝ} (hL : IsRadialConvexCost L) {x : E}
    (hx : 1 ≤ ‖x‖) :
    dirDeriv L x x / L x = sSup ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x) := by
  have hLx : 0 < L x := cost_pos_of_one_le_norm hL hx
  have hg := isGreatest_inner_subdiff_eq_dirDeriv hL.1 x x
  have hg_div : IsGreatest ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x) (dirDeriv L x x / L x) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hg.1
      dsimp only at hyx
      exact ⟨y, hy, by dsimp only; rw [real_inner_comm, hyx]⟩
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [real_inner_comm]
      exact div_le_div_of_nonneg_right (hg.2 ⟨y, hy, rfl⟩) hLx.le
  exact hg_div.csSup_eq.symm

/-- Identity in Proposition 5.2 (5.7):
$\sup_{\|x\| \ge 1} \frac{L'(x, x)}{L(x)} =
\sup_{\|x\| \ge 1} \sup_{y \in \partial L(x)} \frac{\langle x, y \rangle}{L(x)}$. -/
theorem sSup_dirDeriv_div_eq_sSup_subdiff {L : E → ℝ} (hL : IsRadialConvexCost L) :
    sSup ((fun x : E ↦ dirDeriv L x x / L x) '' {x : E | 1 ≤ ‖x‖}) =
      sSup ((fun x : E ↦ sSup ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x)) ''
        {x : E | 1 ≤ ‖x‖}) := by
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, dirDeriv_self_div_eq_sSup_subdiff hL hx ▸ hr⟩,
    fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, (dirDeriv_self_div_eq_sSup_subdiff hL hx).symm ▸ hr⟩⟩

private lemma dirDeriv_div_le_rightDirDeriv_of_hasDelta2 [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L) {x : E} (hx : 1 ≤ ‖x‖) :
    dirDeriv L x x / L x ≤
      TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  set p : ℝ := TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1
  have hLx : 0 < L x := cost_pos_of_one_le_norm hL hx
  have htend_L : Tendsto (fun t : ℝ ↦ (L (x + t • x) - L x) / t) (𝓝[>] 0) (𝓝 (dirDeriv L x x)) := by
    rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
    exact TauCeti.tendsto_rightDirDerivOn hL.1 (mem_univ x) (u := x)
      ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
  have hder : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p * L x) (p * L x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := p)
        (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).comp 0 h1
      rw [add_zero, Real.one_rpow, mul_one, mul_one] at hcomp
      exact hcomp
    simpa using h2.mul_const (L x)
  have htend_R : Tendsto (fun t : ℝ ↦ ((1 + t) ^ p * L x - L x) / t) (𝓝[>] 0) (𝓝 (p * L x)) := by
    simpa using tendsto_slope_nhdsGT_zero hder
  have hle : dirDeriv L x x ≤ p * L x := by
    refine le_of_tendsto_of_tendsto htend_L htend_R ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1t : 1 ≤ 1 + t := by linarith
    have hbdd := (hasDelta2_iff_bddAbove_deltaTwoRatio hL).mp hΔ (1 + t) (by linarith)
    have hr_le : L ((1 + t) • x) / L x ≤ (1 + t) ^ p :=
      (le_csSup hbdd ⟨x, hx, rfl⟩).trans (deltaTwoRatio_le_rpow_right hL hΔ h1t)
    have hnum : L (x + t • x) ≤ (1 + t) ^ p * L x := by
      have hxt : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
      rw [hxt]
      exact (div_le_iff₀ hLx).mp hr_le
    exact div_le_div_of_nonneg_right (sub_le_sub_right hnum _) ht.le
  exact (div_le_iff₀ hLx).mpr hle

/-- Proposition 5.2 (upper bound in (5.7), line 651): under `HasDelta2 L`,
$\sup_{\|x\| \ge 1} \frac{L'(x, x)}{L(x)} \le p = R_L'(1+)$. -/
theorem sSup_dirDeriv_div_le_rightDirDeriv [Nontrivial E] {L : E → ℝ}
    (hL : IsRadialConvexCost L) (hΔ : HasDelta2 L) :
    sSup ((fun x : E ↦ dirDeriv L x x / L x) '' {x : E | 1 ≤ ‖x‖}) ≤
      TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1 := by
  have hne : ((fun x : E ↦ dirDeriv L x x / L x) '' {x : E | 1 ≤ ‖x‖}).Nonempty :=
    (one_le_norm_nonempty (E := E)).image _
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  exact dirDeriv_div_le_rightDirDeriv_of_hasDelta2 hL hΔ hx

/-- **Proposition 5.2** (eq. (5.7)): $L$ satisfies the $\Delta_2$-condition if and only if
$\sup_{\|x\| \ge 1} \frac{L'(x, x)}{L(x)} < \infty$. -/
theorem prop_5_2_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔ BddAbove ((fun x : E ↦ dirDeriv L x x / L x) '' {x : E | 1 ≤ ‖x‖}) := by
  refine ⟨fun hΔ ↦ ⟨TauCeti.rightDirDerivOn (deltaTwoRatio L) (Set.Ici (0 : ℝ)) 1 1, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact dirDeriv_div_le_rightDirDeriv_of_hasDelta2 hL hΔ hx
  · intro hbdd
    set c : ℝ := max (sSup ((fun x : E ↦ dirDeriv L x x / L x) '' {x : E | 1 ≤ ‖x‖})) 0
    have hc_nonneg : 0 ≤ c := le_max_right _ _
    have hc_bound : ∀ z : E, 1 ≤ ‖z‖ → dirDeriv L z z ≤ c * L z := by
      intro z hz
      have hle : dirDeriv L z z / L z ≤ c :=
        (le_csSup hbdd ⟨z, hz, rfl⟩).trans (le_max_left _ _)
      exact (div_le_iff₀ (cost_pos_of_one_le_norm hL hz)).mp hle
    refine (hasDelta2_iff_one_le hL).mpr ⟨(2 : ℝ) ^ c, by positivity, fun x hx ↦ ?_⟩
    have hcont_L : Continuous L := continuous_of_convexOn_univ hL.1
    have hlog2 : ∀ ε : ℝ, 0 < ε →
        Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2 ≤ Real.log (L x) := by
      intro ε hε
      let g : ℝ → ℝ := fun r ↦ Real.log (L (r • x)) - (c + ε) * Real.log r
      have hg_cont : ContinuousOn g (Set.Icc (1 : ℝ) 2) := by
        refine (ContinuousOn.log ?_ ?_).sub
          (continuousOn_const.mul (ContinuousOn.log continuousOn_id ?_))
        · exact (hcont_L.comp (continuous_id.smul continuous_const)).continuousOn
        · intro r hr
          have hr1 : 1 ≤ r := hr.1
          have hrx_norm : 1 ≤ ‖r • x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr1)]
            exact one_le_mul_of_one_le_of_one_le hr1 hx
          exact (cost_pos_of_one_le_norm hL hrx_norm).ne'
        · intro r hr; linarith [hr.1]
      let s : Set ℝ := {r : ℝ | g r ≤ g 1}
      have hs_closed : IsClosed (s ∩ Set.Icc (1 : ℝ) 2) := by
        have heq : s ∩ Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 ∩ g ⁻¹' Set.Iic (g 1) := by
          ext r; simp [s, and_comm]
        rw [heq]
        exact hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : Set.Icc (1 : ℝ) 2 ⊆ s := by
        refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hs_closed (le_rfl : g 1 ≤ g 1)
          fun r hr ↦ ?_
        have hr_g : g r ≤ g 1 := hr.1
        have hr1 : 1 ≤ r := hr.2.1
        have hr_pos : 0 < r := zero_lt_one.trans_le hr1
        have hrx_norm : 1 ≤ ‖r • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact one_le_mul_of_one_le_of_one_le hr1 hx
        have hLrx_pos : 0 < L (r • x) := cost_pos_of_one_le_norm hL hrx_norm
        have hdir_le : dirDeriv L (r • x) x ≤ (c / r) * L (r • x) := by
          have hhom : dirDeriv L (r • x) (r • x) = r * dirDeriv L (r • x) x := by
            rw [dirDeriv_def, dirDeriv_def, ← TauCeti.rightDirDerivOn_univ,
              ← TauCeti.rightDirDerivOn_univ]
            exact TauCeti.rightDirDerivOn_smul_of_pos L univ (r • x) x hr_pos
          have h1 : r * dirDeriv L (r • x) x ≤ c * L (r • x) := hhom ▸ hc_bound (r • x) hrx_norm
          rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
          linarith
        have htend_L : Tendsto (fun t : ℝ ↦ (L ((r + t) • x) - L (r • x)) / t) (𝓝[>] 0)
            (𝓝 (dirDeriv L (r • x) x)) := by
          rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
          have h := TauCeti.tendsto_rightDirDerivOn hL.1 (mem_univ (r • x)) (u := x)
            ⟨1, zero_lt_one, mem_univ _, mem_univ _⟩
          refine h.congr' (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [add_smul]
        have htend_logL :
            Tendsto (fun t : ℝ ↦ (Real.log (L ((r + t) • x)) - Real.log (L (r • x))) / t)
              (𝓝[>] 0) (𝓝 ((L (r • x))⁻¹ * dirDeriv L (r • x) x)) := by
          have hlim : Tendsto (fun t : ℝ ↦ L ((r + t) • x)) (𝓝[>] 0) (𝓝 (L (r • x))) := by
            have hcont : Continuous fun t : ℝ ↦ L ((r + t) • x) :=
              hcont_L.comp ((continuous_const.add continuous_id).smul continuous_const)
            have h0 : Tendsto (fun t : ℝ ↦ L ((r + t) • x)) (𝓝[>] 0) (𝓝 (L ((r + 0) • x))) :=
              (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
            simpa using h0
          have hlog_slope :
              Tendsto (fun u : ℝ ↦ (Real.log u - Real.log (L (r • x))) / (u - L (r • x)))
                (𝓝[≠] (L (r • x))) (𝓝 (L (r • x))⁻¹) := by
            have hder := Real.hasDerivAt_log hLrx_pos.ne'
            have hslope := hasDerivAt_iff_tendsto_slope.mp hder
            refine hslope.congr' (Eventually.of_forall fun u ↦ ?_)
            simp [slope, div_eq_inv_mul]
          have hlim_ne : Tendsto (fun t : ℝ ↦ L ((r + t) • x)) (𝓝[>] 0) (𝓝[≠] (L (r • x))) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨hlim, ?_⟩
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            have hdir_pos : 0 < dirDeriv L (r • x) x := by
              have hsub : 0 < L (r • x) - L (r • x - (r / 2) • x) := by
                have heq : r • x - (r / 2) • x = (r / 2) • x := by
                  rw [← sub_smul]; congr 1; ring
                rw [heq]
                have hlt : L ((r / 2) • x) < L (r • x) := by
                  have hcomb : (1 / 2 : ℝ) • (0 : E) + (1 / 2 : ℝ) • (r • x) = (r / 2) • x := by
                    rw [smul_zero, zero_add, smul_smul]; congr 1; ring
                  have hconv := hL.1.2 (mem_univ (0 : E)) (mem_univ (r • x))
                    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
                    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
                  rw [hcomb, hL.2.2.1, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
                  linarith
                linarith
              have hpos_back : 0 < (L (r • x) - L (r • x - (r / 2) • x)) / (r / 2) :=
                div_pos hsub (half_pos hr_pos)
              rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
              exact hpos_back.trans_le ((TauCeti.leftDirDerivOn_le_rightDirDerivOn hL.1
                ⟨r / 2, half_pos hr_pos, mem_univ _⟩ ⟨1, zero_lt_one, mem_univ _⟩).trans'
                (TauCeti.secant_le_leftDirDerivOn hL.1 ⟨1, zero_lt_one, mem_univ _⟩
                  (half_pos hr_pos) (mem_univ _)))
            have hsec : TauCeti.rightDirDerivOn L univ (r • x) x ≤
                (L (r • x + t • x) - L (r • x)) / t :=
              TauCeti.rightDirDerivOn_le_secant hL.1 (x := r • x) (u := x)
                ⟨1, zero_lt_one, mem_univ _⟩ ht (mem_univ _)
            rw [← add_smul] at hsec
            have hdir' : 0 < TauCeti.rightDirDerivOn L univ (r • x) x := by
              simpa [dirDeriv_def] using hdir_pos
            have hgt : L (r • x) < L ((r + t) • x) := by
              have := (div_pos_iff_of_pos_right ht).mp (hdir'.trans_le hsec)
              linarith
            exact hgt.ne'
          have hprod := (hlog_slope.comp hlim_ne).mul htend_L
          refine hprod.congr' ?_
          filter_upwards [(tendsto_nhdsWithin_iff.mp hlim_ne).2] with t hne
          dsimp only [Function.comp_apply]
          rw [div_mul_div_cancel₀ (sub_ne_zero.mpr hne)]
        have htend_logr : Tendsto (fun t : ℝ ↦ (Real.log (r + t) - Real.log r) / t) (𝓝[>] 0)
            (𝓝 r⁻¹) := by
          have hder : HasDerivAt (fun t : ℝ ↦ Real.log (r + t)) r⁻¹ 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ r + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add r
            have hlogr : HasDerivAt Real.log r⁻¹ (r + 0) := by
              simpa using Real.hasDerivAt_log hr_pos.ne'
            have hcomp := hlogr.comp 0 h1
            rw [mul_one] at hcomp
            exact hcomp
          simpa using tendsto_slope_nhdsGT_zero hder
        have htend_g : Tendsto (fun t : ℝ ↦ (g (r + t) - g r) / t) (𝓝[>] 0)
            (𝓝 ((L (r • x))⁻¹ * dirDeriv L (r • x) x - (c + ε) * r⁻¹)) := by
          have hsub := htend_logL.sub (htend_logr.const_mul (c + ε))
          refine hsub.congr' (Eventually.of_forall fun t ↦ ?_)
          dsimp only [g]
          ring
        have hlim_neg : (L (r • x))⁻¹ * dirDeriv L (r • x) x - (c + ε) * r⁻¹ < 0 := by
          have h1 : (L (r • x))⁻¹ * dirDeriv L (r • x) x ≤ c * r⁻¹ := by
            rw [inv_mul_eq_div, div_le_iff₀ hLrx_pos]
            calc dirDeriv L (r • x) x ≤ (c / r) * L (r • x) := hdir_le
              _ = c * r⁻¹ * L (r • x) := by ring
          have h2 : c * r⁻¹ < (c + ε) * r⁻¹ :=
            mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hr_pos)
          linarith
        have hneg_t : ∀ᶠ t : ℝ in 𝓝[>] 0, g (r + t) ≤ g r := by
          filter_upwards [htend_g.eventually (gt_mem_nhds hlim_neg), self_mem_nhdsWithin] with
            t ht (hpos : 0 < t)
          have := (div_neg_iff.mp ht).resolve_left (fun ⟨_, h⟩ ↦ by linarith)
          linarith [this.1]
        have hmap : Tendsto (fun y : ℝ ↦ y - r) (𝓝[>] r) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          have hcont_sub : Continuous fun y : ℝ ↦ y - r := continuous_id.sub continuous_const
          have h0 : Tendsto (fun y : ℝ ↦ y - r) (𝓝[>] r) (𝓝 (r - r)) :=
            (hcont_sub.continuousAt (x := r)).tendsto.mono_left nhdsWithin_le_nhds
          refine ⟨by simpa using h0, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with y (hy : r < y)
          exact sub_pos.mpr hy
        filter_upwards [hmap.eventually hneg_t] with y hy
        have hyr : g y ≤ g r := by simpa [add_sub_cancel] using hy
        exact hyr.trans hr_g
      have h21 : g 2 ≤ g 1 := hsub ⟨by norm_num, le_rfl⟩
      simpa [g, Real.log_one, one_smul] using h21
    have hlog_le : Real.log (L ((2 : ℝ) • x)) - c * Real.log 2 ≤ Real.log (L x) := by
      have hlim : Tendsto (fun ε : ℝ ↦ Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2)
          (𝓝[>] 0) (𝓝 (Real.log (L ((2 : ℝ) • x)) - c * Real.log 2)) := by
        have h : Tendsto (fun ε : ℝ ↦ Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2)
            (𝓝[>] 0) (𝓝 (Real.log (L ((2 : ℝ) • x)) - (c + 0) * Real.log 2)) :=
          (by fun_prop : Continuous fun ε : ℝ ↦
              Real.log (L ((2 : ℝ) • x)) - (c + ε) * Real.log 2).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using h
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hlog2 ε hε)
    have h2x_pos : 0 < L ((2 : ℝ) • x) := by
      refine cost_pos_of_one_le_norm hL ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    have hLx_pos : 0 < L x := cost_pos_of_one_le_norm hL hx
    rw [← Real.log_le_log_iff h2x_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two c) hLx_pos),
      Real.log_mul (Real.rpow_pos_of_pos zero_lt_two c).ne' hLx_pos.ne',
      Real.log_rpow zero_lt_two]
    linarith

/-- **Proposition 5.2** (eq. (5.7), subdifferential form): $L$ satisfies the $\Delta_2$-condition
if and only if $\sup_{\|x\| \ge 1} \sup_{y \in \partial L(x)} \frac{\langle x, y \rangle}{L(x)}
< \infty$. -/
theorem prop_5_2_subdiff_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔
      BddAbove ((fun x : E ↦ sSup ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x)) ''
        {x : E | 1 ≤ ‖x‖}) := by
  have himg : ((fun x : E ↦ dirDeriv L x x / L x) '' {x : E | 1 ≤ ‖x‖}) =
      ((fun x : E ↦ sSup ((fun y : E ↦ ⟪x, y⟫ / L x) '' subdiff L x)) ''
        {x : E | 1 ≤ ‖x‖}) := by
    ext r
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, dirDeriv_self_div_eq_sSup_subdiff hL hx ▸ hr⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨x, hx, (dirDeriv_self_div_eq_sSup_subdiff hL hx).symm ▸ hr⟩⟩
  rw [prop_5_2_iff hL, himg]

/-- **Proposition 5.2** (eq. (5.8)): when $L$ is differentiable, $L$ satisfies the
$\Delta_2$-condition if and only if
$\sup_{\|x\| \ge 1} \frac{\langle \nabla L(x), x \rangle}{L(x)} < \infty$. -/
theorem prop_5_2_differentiable_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L)
    (hdiff : Differentiable ℝ L) :
    HasDelta2 L ↔ BddAbove ((fun x : E ↦ ⟪gradient L x, x⟫ / L x) '' {x : E | 1 ≤ ‖x‖}) := by
  have heq : ∀ x : E, dirDeriv L x x = ⟪gradient L x, x⟫ := fun x ↦ by
    have hline : HasLineDerivAt ℝ L ⟪gradient L x, x⟫ x x := by
      simpa using ((hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt).hasLineDerivAt x)
    rw [dirDeriv_def, ← TauCeti.rightDirDerivOn_univ]
    exact (TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt (S := univ) hL.1
      (by simp) hline).2
  rw [prop_5_2_iff hL]
  simp only [heq]

/-- **Proposition 5.2** (lines 659–663): equivalent Legendre–Fenchel conjugate characterization
$\sup_{\|x\| \ge 1} \sup_{y \in \partial L(x)} \frac{L^*(y)}{L(x)} < \infty$. -/
theorem prop_5_2_legendre_iff [Nontrivial E] {L : E → ℝ} (hL : IsRadialConvexCost L) :
    HasDelta2 L ↔
      BddAbove ((fun x : E ↦ sSup ((fun y : E ↦ (legendre L y).toReal / L x) '' subdiff L x)) ''
        {x : E | 1 ≤ ‖x‖}) := by
  have hpoint : ∀ x : E, 1 ≤ ‖x‖ →
      sSup ((fun y : E ↦ (legendre L y).toReal / L x) '' subdiff L x) =
        dirDeriv L x x / L x - 1 := by
    intro x hx
    have hLx : 0 < L x := cost_pos_of_one_le_norm hL hx
    have hg := isGreatest_inner_subdiff_eq_dirDeriv hL.1 x x
    have hg_leg : IsGreatest ((fun y : E ↦ (legendre L y).toReal / L x) '' subdiff L x)
        (dirDeriv L x x / L x - 1) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := hg.1
        dsimp only at hyx
        refine ⟨y, hy, ?_⟩
        dsimp only
        have heq := prop_2_1_toReal_add_eq hy
        rw [real_inner_comm, hyx] at heq
        rw [show (legendre L y).toReal = dirDeriv L x x - L x by linarith, sub_div,
          div_self hLx.ne']
      · rintro _ ⟨y, hy, rfl⟩
        dsimp only
        have heq := prop_2_1_toReal_add_eq hy
        rw [real_inner_comm] at heq
        have hle : (legendre L y).toReal ≤ dirDeriv L x x - L x := by
          linarith [hg.2 ⟨y, hy, rfl⟩]
        calc (legendre L y).toReal / L x
            ≤ (dirDeriv L x x - L x) / L x := div_le_div_of_nonneg_right hle hLx.le
          _ = dirDeriv L x x / L x - 1 := by rw [sub_div, div_self hLx.ne']
    exact hg_leg.csSup_eq
  rw [prop_5_2_iff hL]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M - 1, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M + 1, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hpoint x hx]
    linarith [hM ⟨x, hx, rfl⟩]
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hM ⟨x, hx, rfl⟩
    dsimp only at h1 ⊢
    rw [hpoint x hx] at h1
    linarith

end Proposition52

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

/-- Non-vacuity witness for Section 5: the quadratic cost $L(x) = x^2$ on $\mathbb{R}$ is a
differentiable radial convex cost satisfying the $\Delta_2$-condition with $R_L(2) = 4$. -/
theorem quadCost_hasDelta2 :
    IsRadialConvexCost (fun x : ℝ ↦ x ^ 2) ∧
      HasDelta2 (fun x : ℝ ↦ x ^ 2) ∧
      Differentiable ℝ (fun x : ℝ ↦ x ^ 2) ∧
      deltaTwoRatio (fun x : ℝ ↦ x ^ 2) 2 = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
      fun x ↦ sq_nonneg x, by norm_num, fun x hx ↦ sq_pos_of_ne_zero hx⟩
    simp only [smul_eq_mul]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := by positivity
    nlinarith
  · refine ⟨4, by norm_num, 1, zero_lt_one, fun x _ ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  · exact differentiable_pow 2
  · have himg : ((fun x : ℝ ↦ ((2 : ℝ) • x) ^ 2 / x ^ 2) '' {x : ℝ | 1 ≤ ‖x‖}) = {(4 : ℝ)} := by
      ext y
      simp only [smul_eq_mul, mem_image, mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨x, hx, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
        rw [← hy, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hx0)]
        norm_num
      · refine ⟨1, by simp, ?_⟩
        rw [hy]
        norm_num
    rw [deltaTwoRatio_def, himg, csSup_singleton]

end NonVacuity

end Papers.arxiv_2512_00184
