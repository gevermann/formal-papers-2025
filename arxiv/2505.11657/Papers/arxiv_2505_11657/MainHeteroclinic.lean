module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Gomez, Cesar Guayasamin,
   "Heteroclinic Connection in a Nicholson's delayed model with Harvesting term",
   arXiv:2505.11657, https://arxiv.org/abs/2505.11657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11657.NicholsonBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Existence of Monotone Heteroclinic Solutions for the Delayed Nicholson Model

This module completes the formalization of Section 3.2, Theorem 1.1, and the iterative scheme of
Section 3.3 of Adrian Gomez and Cesar Guayasamin, *Heteroclinic Connection in a Nicholson's delayed
model with Harvesting term* (`arXiv:2505.11657`), combining the monotone iteration framework of
`Papers/arxiv_2505_11657/MonotoneIteration.lean` with the Nicholson bounds of
`Papers/arxiv_2505_11657/NicholsonBounds.lean` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_11657.nicholsonUpperSol_mem_profileSet`: verification that the upper
  solution $\bar{\varphi}$ belongs to the profile set $\Gamma$ when $\beta = \mu > 0$.
* `Papers.arxiv_2505_11657.nicholsonLowerSol_le_nicholsonUpperSol`,
  `Papers.arxiv_2505_11657.monotone_exp_mul_nicholsonUpperSol_sub_lower`,
  `Papers.arxiv_2505_11657.nicholsonLowerUpper_compatible`: ordering and exponential
  quasi-monotone compatibility `(C1)`–`(C3)` between $\underline{\varphi}$ and $\bar{\varphi}$.
* `Papers.arxiv_2505_11657.IsNicholsonHeteroclinicSolution`,
  `Papers.arxiv_2505_11657.isNicholsonHeteroclinicSolution_iff_isMonotoneHeteroclinicSolution`,
  `Papers.arxiv_2505_11657.exists_monotone_heteroclinic_nicholson`: explicit ODE definition of
  monotone heteroclinic solutions for the delayed Nicholson model with harvesting and the main
  existence theorem.
* `Papers.arxiv_2505_11657.nicholsonMonotoneOperator`,
  `Papers.arxiv_2505_11657.nicholsonIterateSeq`,
  `Papers.arxiv_2505_11657.nicholsonLimitSolution`,
  `Papers.arxiv_2505_11657.tendsto_nicholsonIterateSeq`,
  `Papers.arxiv_2505_11657.nicholsonLimitSolution_isNicholsonHeteroclinicSolution`: Section 3.3
  explicit monotone operator, integral iteration sequence, and convergence to the heteroclinic
  solution trapped between $\underline{\varphi}$ and $\bar{\varphi}$.

## Source correspondence

* Section 3.2, Lemma 3.6 (lines 886–937):
  `nicholsonUpperSol_mem_profileSet`.
* Section 3.2, Lemma 3.7 (lines 940–968):
  `nicholsonLowerSol_le_nicholsonUpperSol`, `monotone_exp_mul_nicholsonUpperSol_sub_lower`,
  `nicholsonLowerUpper_compatible`.
* Section 1, Theorem 1.1 and Section 3.2 Proof of Theorem 1.1 (lines 133–164, 981):
  `IsNicholsonHeteroclinicSolution`, `exists_monotone_heteroclinic_nicholson`.
* Section 3.3, Numerical Approximation iterative scheme, Eq. (20) (lines 984–1020):
  `nicholsonMonotoneOperator`, `nicholsonMonotoneOperator_apply`, `nicholsonIterateSeq`,
  `nicholsonIterateSeq_zero`, `nicholsonIterateSeq_succ_apply`, `nicholsonLimitSolution`,
  `tendsto_nicholsonIterateSeq`, `nicholsonLimitSolution_bounds`,
  `nicholsonLimitSolution_isNicholsonHeteroclinicSolution`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_11657

/-! ### Section 3.2 — Profile Membership of $\bar{\varphi}$ (Lemma 3.6) -/

private theorem monotoneOn_of_union_overlap {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h1 : MonotoneOn f (Set.Iic a)) (h2 : MonotoneOn f (Set.Icc a b))
    (h3 : MonotoneOn f (Set.Ici b)) : Monotone f := by
  intro x y hxy
  rcases le_total x a with hxa | hax
  · rcases le_total y a with hya | hay
    · exact h1 hxa hya hxy
    · rcases le_total y b with hyb | hby
      · exact (h1 hxa le_rfl hxa).trans (h2 ⟨le_rfl, hab⟩ ⟨hay, hyb⟩ hay)
      · exact (h1 hxa le_rfl hxa).trans
          ((h2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab).trans (h3 le_rfl hby hby))
  · rcases le_total x b with hxb | hbx
    · rcases le_total y b with hyb | hby
      · exact h2 ⟨hax, hxb⟩ ⟨hax.trans hxy, hyb⟩ hxy
      · exact (h2 ⟨hax, hxb⟩ ⟨hab, le_rfl⟩ hxb).trans (h3 le_rfl hby hby)
    · exact h3 hbx (hbx.trans hxy) hxy

/-- Membership of the upper solution $\bar{\varphi}$ in the profile set $\Gamma$ when
$\beta = \mu > 0$, $\kappa > 0$, and $\lambda > 0$. -/
theorem nicholsonUpperSol_mem_profileSet {κ lam β : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hβ : 0 < β) :
    nicholsonUpperSol κ lam β (add_pos hβ hlam).ne' ∈ profileSet κ β := by
  have hsum : β + lam ≠ 0 := (add_pos hβ hlam).ne'
  let φ := nicholsonUpperSol κ lam β hsum
  rw [mem_profileSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hlam tendsto_id)
    have hlim : Tendsto (fun t : ℝ ↦ β / (β + lam) * κ * Real.exp (lam * t)) atBot (𝓝 0) := by
      simpa only [mul_zero] using hexp_bot.const_mul (β / (β + lam) * κ)
    refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (nicholsonUpperSol_of_nonpos κ lam β hsum ht).symm
  · have harg_bot : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hβ tendsto_id)).congr
        fun t ↦ by simp [neg_mul]
    have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (-β * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg_bot
    have hlim : Tendsto (fun t : ℝ ↦ κ * (1 - lam / (β + lam) * Real.exp (-β * t)))
        atTop (𝓝 κ) := by
      have hsub : Tendsto (fun t : ℝ ↦ 1 - lam / (β + lam) * Real.exp (-β * t))
          atTop (𝓝 (1 - lam / (β + lam) * 0)) :=
        tendsto_const_nhds.sub (hexp_top.const_mul _)
      simpa only [mul_zero, sub_zero, mul_one] using hsub.const_mul κ
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (nicholsonUpperSol_of_pos κ lam β hsum ht).symm
  · refine monotone_of_deriv_nonneg
      (fun t ↦ (hasDerivAt_nicholsonUpperSol κ lam β hsum t).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_nicholsonUpperSol κ lam β hsum t).deriv]
    split_ifs <;> positivity
  · intro s hs
    let γ : ℝ → ℝ := fun t ↦ Real.exp (β * t) * (φ (t + s) - φ t)
    change Monotone γ
    refine monotoneOn_of_union_overlap (by linarith : -s ≤ 0) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ hle
      have ht₁s : t₁ + s ≤ 0 := by linarith [show t₁ ≤ -s from ht₁]
      have ht₂s : t₂ + s ≤ 0 := by linarith [show t₂ ≤ -s from ht₂]
      have ht₁0 : t₁ ≤ 0 := by linarith [show t₁ ≤ -s from ht₁]
      have ht₂0 : t₂ ≤ 0 := by linarith [show t₂ ≤ -s from ht₂]
      have hform : ∀ t : ℝ, t ≤ 0 → t + s ≤ 0 →
          γ t = κ * (β / (β + lam)) * (Real.exp (lam * s) - 1) * Real.exp ((β + lam) * t) := by
        intro t ht hts
        change Real.exp (β * t) * (φ (t + s) - φ t) = _
        rw [nicholsonUpperSol_of_nonpos κ lam β hsum hts,
          nicholsonUpperSol_of_nonpos κ lam β hsum ht]
        have hexp_s : Real.exp (lam * (t + s)) = Real.exp (lam * t) * Real.exp (lam * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp_bl : Real.exp (β * t) * Real.exp (lam * t) = Real.exp ((β + lam) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_s]
        calc Real.exp (β * t) * (β / (β + lam) * κ * (Real.exp (lam * t) * Real.exp (lam * s)) -
              β / (β + lam) * κ * Real.exp (lam * t))
            = κ * (β / (β + lam)) * (Real.exp (lam * s) - 1) *
                (Real.exp (β * t) * Real.exp (lam * t)) := by ring
          _ = κ * (β / (β + lam)) * (Real.exp (lam * s) - 1) * Real.exp ((β + lam) * t) := by
              rw [hexp_bl]
      rw [hform t₁ ht₁0 ht₁s, hform t₂ ht₂0 ht₂s]
      have hc : 0 ≤ κ * (β / (β + lam)) * (Real.exp (lam * s) - 1) := by
        have hexp1 : 1 ≤ Real.exp (lam * s) := Real.one_le_exp (mul_pos hlam hs).le
        exact mul_nonneg (by positivity) (sub_nonneg.2 hexp1)
      have hexp_le : Real.exp ((β + lam) * t₁) ≤ Real.exp ((β + lam) * t₂) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (add_pos hβ hlam).le)
      exact mul_le_mul_of_nonneg_left hexp_le hc
    · let g : ℝ → ℝ := fun t ↦ κ * Real.exp (β * t) -
          κ * (lam / (β + lam)) * Real.exp (-β * s) -
          κ * (β / (β + lam)) * Real.exp ((β + lam) * t)
      have hg_eq : EqOn γ g (Set.Icc (-s) 0) := by
        intro t ht
        have hts : 0 ≤ t + s := by linarith [ht.1]
        change Real.exp (β * t) * (φ (t + s) - φ t) = g t
        rw [nicholsonUpperSol_of_nonneg κ lam β hsum hts,
          nicholsonUpperSol_of_nonpos κ lam β hsum ht.2]
        have hexp1 : Real.exp (β * t) * Real.exp (-β * (t + s)) = Real.exp (-β * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (β * t) * Real.exp (lam * t) = Real.exp ((β + lam) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (β * t) * (κ * (1 - lam / (β + lam) * Real.exp (-β * (t + s))) -
              β / (β + lam) * κ * Real.exp (lam * t))
            = κ * Real.exp (β * t) -
                κ * (lam / (β + lam)) * (Real.exp (β * t) * Real.exp (-β * (t + s))) -
                κ * (β / (β + lam)) * (Real.exp (β * t) * Real.exp (lam * t)) := by ring
          _ = g t := by rw [hexp1, hexp2]
      have hg_mono : MonotoneOn g (Set.Icc (-s) 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun t ↦ κ * β * Real.exp (β * t) * (1 - Real.exp (lam * t)))
          (convex_Icc (-s) 0) ?_ ?_ ?_
        · exact ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).sub continuous_const |>.sub
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)))).continuousOn
        · intro t _
          have d1 := (((hasDerivAt_id t).const_mul β).exp).const_mul κ
          have d2 := (((hasDerivAt_id t).const_mul (β + lam)).exp).const_mul (κ * (β / (β + lam)))
          have hder : HasDerivAt g
              (κ * β * Real.exp (β * t) * (1 - Real.exp (lam * t))) t := by
            have hraw := (d1.sub_const (κ * (lam / (β + lam)) * Real.exp (-β * s))).sub d2
            refine (hraw.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
            simp only [id_eq]
            have hexp_split : Real.exp ((β + lam) * t) = Real.exp (β * t) * Real.exp (lam * t) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_split]
            field_simp [hsum]
          exact hder.hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hexp_le : Real.exp (lam * t) ≤ 1 :=
            Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hlam.le ht.2.le)
          exact mul_nonneg (by positivity) (sub_nonneg.2 hexp_le)
      exact hg_mono.congr hg_eq.symm
    · intro t₁ ht₁ t₂ ht₂ _
      have ht₁0 : 0 ≤ t₁ := ht₁
      have ht₂0 : 0 ≤ t₂ := ht₂
      have ht₁s : 0 ≤ t₁ + s := by linarith
      have ht₂s : 0 ≤ t₂ + s := by linarith
      have hform : ∀ t : ℝ, 0 ≤ t → 0 ≤ t + s →
          γ t = κ * (lam / (β + lam)) * (1 - Real.exp (-β * s)) := by
        intro t ht hts
        change Real.exp (β * t) * (φ (t + s) - φ t) = _
        rw [nicholsonUpperSol_of_nonneg κ lam β hsum hts,
          nicholsonUpperSol_of_nonneg κ lam β hsum ht]
        have hexp1 : Real.exp (β * t) * Real.exp (-β * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hexp2 : Real.exp (β * t) * Real.exp (-β * (t + s)) = Real.exp (-β * s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (β * t) * (κ * (1 - lam / (β + lam) * Real.exp (-β * (t + s))) -
              κ * (1 - lam / (β + lam) * Real.exp (-β * t)))
            = κ * (lam / (β + lam)) * (Real.exp (β * t) * Real.exp (-β * t) -
                Real.exp (β * t) * Real.exp (-β * (t + s))) := by ring
          _ = κ * (lam / (β + lam)) * (1 - Real.exp (-β * s)) := by rw [hexp1, hexp2]
      rw [hform t₁ ht₁0 ht₁s, hform t₂ ht₂0 ht₂s]

/-! ### Section 3.2 — Compatibility of Upper and Lower Solutions (Lemma 3.7) -/

/-- Pointwise ordering $\underline{\varphi}(t) \le \bar{\varphi}(t)$ for all $t \in \mathbb{R}$
when $\alpha \le \frac{\kappa \beta}{\lambda + \beta}$ and $t_0 < 0$. -/
theorem nicholsonLowerSol_le_nicholsonUpperSol {κ α ε lam β t₀ : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (hlam : 0 < lam) (hβ : 0 < β) (ht₀ : t₀ < 0) (hbound : α ≤ κ * β / (lam + β)) (t : ℝ) :
    nicholsonLowerSol α ε lam t₀ t ≤
      nicholsonUpperSol κ lam β (add_pos hβ hlam).ne' t := by
  have hsum : β + lam ≠ 0 := (add_pos hβ hlam).ne'
  by_cases ht : t ≤ t₀
  · have ht_nonpos : t ≤ 0 := ht.trans ht₀.le
    rw [nicholsonUpperSol_of_nonpos κ lam β hsum ht_nonpos]
    calc nicholsonLowerSol α ε lam t₀ t
        ≤ α * Real.exp (lam * t) := nicholsonLowerSol_le_mul_exp hα.le ht
      _ ≤ (κ * β / (lam + β)) * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ = β / (β + lam) * κ * Real.exp (lam * t) := by ring
  · push Not at ht
    rw [nicholsonLowerSol_of_gt α ε lam t₀ ht]
    exact (nicholsonUpperSol_bounds hκ hlam hβ t).1.le

/-- Exponential quasi-monotone ordering `(C3)`: $t \mapsto e^{\beta t}(\bar{\varphi}(t) -
\underline{\varphi}(t))$ is non-decreasing on $\mathbb{R}$ when
$\alpha \le \frac{\kappa \beta}{\lambda + \beta}$ and $t_0 < 0$. -/
theorem monotone_exp_mul_nicholsonUpperSol_sub_lower {κ α ε lam β t₀ : ℝ} (hκ : 0 < κ)
    (hα : 0 < α) (hε : 0 < ε) (hlam : 0 < lam) (hβ : 0 < β) (ht₀ : t₀ < 0)
    (hbound : α ≤ κ * β / (lam + β)) :
    Monotone fun t : ℝ ↦ Real.exp (β * t) *
      (nicholsonUpperSol κ lam β (add_pos hβ hlam).ne' t -
        nicholsonLowerSol α ε lam t₀ t) := by
  have hsum : β + lam ≠ 0 := (add_pos hβ hlam).ne'
  let u := nicholsonUpperSol κ lam β hsum
  let v := nicholsonLowerSol α ε lam t₀
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (β * t) * (u t - v t)
  change Monotone ψ
  have hleft : MonotoneOn ψ (Set.Iic t₀) := by
    have hform : ∀ t : ℝ, t ≤ t₀ →
        ψ t = (κ * β / (lam + β) - α) * Real.exp ((β + lam) * t) +
          α * Real.exp (-ε * t₀) * Real.exp ((β + lam + ε) * t) := by
      intro t ht
      have ht0 : t ≤ 0 := ht.trans ht₀.le
      change Real.exp (β * t) * (u t - v t) = _
      rw [nicholsonUpperSol_of_nonpos κ lam β hsum ht0, nicholsonLowerSol_of_le α ε lam t₀ ht]
      have hexp1 : Real.exp (β * t) * Real.exp (lam * t) = Real.exp ((β + lam) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (β * t) * (Real.exp (ε * (t - t₀)) * Real.exp (lam * t)) =
          Real.exp (-ε * t₀) * Real.exp ((β + lam + ε) * t) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (β * t) * (β / (β + lam) * κ * Real.exp (lam * t) -
            α * (1 - Real.exp (ε * (t - t₀))) * Real.exp (lam * t))
          = (κ * β / (lam + β) - α) * (Real.exp (β * t) * Real.exp (lam * t)) +
              α * (Real.exp (β * t) * (Real.exp (ε * (t - t₀)) * Real.exp (lam * t))) := by
            field_simp [hsum, show lam + β ≠ 0 by linarith]; ring
        _ = (κ * β / (lam + β) - α) * Real.exp ((β + lam) * t) +
              α * Real.exp (-ε * t₀) * Real.exp ((β + lam + ε) * t) := by
            rw [hexp1, hexp2]; ring
    intro t₁ ht₁ t₂ ht₂ hle
    rw [hform t₁ ht₁, hform t₂ ht₂]
    have hcoeff1 : 0 ≤ κ * β / (lam + β) - α := sub_nonneg.2 hbound
    have hcoeff2 : 0 ≤ α * Real.exp (-ε * t₀) := by positivity
    have hexp1 : Real.exp ((β + lam) * t₁) ≤ Real.exp ((β + lam) * t₂) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (add_pos hβ hlam).le)
    have hexp2 : Real.exp ((β + lam + ε) * t₁) ≤ Real.exp ((β + lam + ε) * t₂) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (by linarith))
    exact add_le_add (mul_le_mul_of_nonneg_left hexp1 hcoeff1)
      (mul_le_mul_of_nonneg_left hexp2 hcoeff2)
  have hright : MonotoneOn ψ (Set.Ici t₀) := by
    have hv_zero : ∀ t : ℝ, t₀ ≤ t → v t = 0 := by
      intro t ht
      rcases ht.eq_or_lt with rfl | hgt
      · change nicholsonLowerSol α ε lam t₀ t₀ = 0
        rw [nicholsonLowerSol_of_le α ε lam t₀ le_rfl, sub_self, mul_zero, Real.exp_zero,
          sub_self, mul_zero, zero_mul]
      · exact nicholsonLowerSol_of_gt α ε lam t₀ hgt
    have hu_mono : Monotone u :=
      (mem_profileSet_iff.1 (nicholsonUpperSol_mem_profileSet hκ hlam hβ)).2.2.1
    intro t₁ ht₁ t₂ ht₂ hle
    change Real.exp (β * t₁) * (u t₁ - v t₁) ≤ Real.exp (β * t₂) * (u t₂ - v t₂)
    rw [hv_zero t₁ ht₁, hv_zero t₂ ht₂, sub_zero, sub_zero]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hβ.le)) (hu_mono hle)
      (nicholsonUpperSol_bounds hκ hlam hβ t₁).1.le (Real.exp_pos _).le
  intro t₁ t₂ hle
  rcases le_total t₁ t₀ with h1 | h1
  · rcases le_total t₂ t₀ with h2 | h2
    · exact hleft h1 h2 hle
    · exact (hleft h1 le_rfl h1).trans (hright le_rfl h2 h2)
  · exact hright h1 (h1.trans hle) hle

/-- Bundled compatibility conditions `(C1)`–`(C3)` for the Nicholson upper and lower solutions. -/
theorem nicholsonLowerUpper_compatible {κ α ε lam β t₀ : ℝ} (hκ : 0 < κ) (hα : 0 < α)
    (hε : 0 < ε) (hlam : 0 < lam) (hβ : 0 < β) (ht₀ : t₀ < 0)
    (hbound : α ≤ κ * β / (lam + β)) :
    (∀ t : ℝ, 0 ≤ nicholsonLowerSol α ε lam t₀ t ∧
      nicholsonLowerSol α ε lam t₀ t ≤ nicholsonUpperSol κ lam β (add_pos hβ hlam).ne' t ∧
      nicholsonUpperSol κ lam β (add_pos hβ hlam).ne' t ≤ κ) ∧
    (∃ t : ℝ, nicholsonLowerSol α ε lam t₀ t ≠ 0) ∧
    Monotone fun t : ℝ ↦ Real.exp (β * t) *
      (nicholsonUpperSol κ lam β (add_pos hβ hlam).ne' t -
        nicholsonLowerSol α ε lam t₀ t) :=
  ⟨fun t ↦ ⟨nicholsonLowerSol_nonneg hα.le hε.le lam t₀ t,
      nicholsonLowerSol_le_nicholsonUpperSol hκ hα hlam hβ ht₀ hbound t,
      (nicholsonUpperSol_bounds hκ hlam hβ t).2.le⟩,
    exists_nicholsonLowerSol_ne_zero hα hε lam t₀,
    monotone_exp_mul_nicholsonUpperSol_sub_lower hκ hα hε hlam hβ ht₀ hbound⟩

/-! ### Section 3.3 and Main Existence Theorem (Theorem 1.1) -/

/-- A function $u : \mathbb{R} \to \mathbb{R}$ is a monotone heteroclinic solution of the delayed
Nicholson equation with linear harvesting
$u'(t) = \rho u(t - r) e^{-u(t - r)} - \delta u(t) - H u(t - \sigma)$ if $u \in C^1(\mathbb{R},
\mathbb{R})$, $u$ is non-decreasing, $u$ satisfies the differential equation everywhere on
$\mathbb{R}$, $\lim_{t \to -\infty} u(t) = 0$, and
$\lim_{t \to +\infty} u(t) = \ln(\rho / (\delta + H))$. -/
def IsNicholsonHeteroclinicSolution (δ H ρ σ r : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ Monotone u ∧
    (∀ t : ℝ, deriv u t = ρ * u (t - r) * Real.exp (-u (t - r)) - δ * u t - H * u (t - σ)) ∧
    Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 (Real.log (ρ / (δ + H))))

@[simp, grind =]
theorem isNicholsonHeteroclinicSolution_iff (δ H ρ σ r : ℝ) (u : ℝ → ℝ) :
    IsNicholsonHeteroclinicSolution δ H ρ σ r u ↔
      ContDiff ℝ 1 u ∧ Monotone u ∧
        (∀ t : ℝ,
          deriv u t = ρ * u (t - r) * Real.exp (-u (t - r)) - δ * u t - H * u (t - σ)) ∧
        Tendsto u atBot (𝓝 0) ∧ Tendsto u atTop (𝓝 (Real.log (ρ / (δ + H)))) := by
  rfl

/-- Equivalence between `IsNicholsonHeteroclinicSolution` and the abstract functional differential
equation predicate `IsMonotoneHeteroclinicSolution` instantiated at `nicholsonFunctional`. -/
theorem isNicholsonHeteroclinicSolution_iff_isMonotoneHeteroclinicSolution {δ H ρ σ r : ℝ}
    (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r) (hδH : 0 < δ + H) (hρ : 1 < ρ / (δ + H)) (u : ℝ → ℝ) :
    IsNicholsonHeteroclinicSolution δ H ρ σ r u ↔
      IsMonotoneHeteroclinicSolution r (nicholsonFunctional δ H ρ σ r hσ₀ hσr)
        (nicholsonEquilibrium δ H ρ) u := by
  have heq0 : nicholsonFunctional δ H ρ σ r hσ₀ hσr (constSegment r 0) = 0 :=
    (nicholsonFunctional_constSegment_eq_zero_iff hσ₀ hσr hδH hρ 0).2 (Or.inl rfl)
  have heqK :
      nicholsonFunctional δ H ρ σ r hσ₀ hσr (constSegment r (nicholsonEquilibrium δ H ρ)) = 0 :=
    (nicholsonFunctional_constSegment_eq_zero_iff hσ₀ hσr hδH hρ _).2 (Or.inr rfl)
  rw [isNicholsonHeteroclinicSolution_iff, isMonotoneHeteroclinicSolution_iff]
  constructor
  · rintro ⟨hu, hmono, hode, hbot, htop⟩
    refine ⟨heq0, heqK, hu, hmono, fun t ↦ ?_, hbot, ?_⟩
    · rw [nicholsonFunctional_historySegment_apply]
      change -deriv u t + (-δ * u t - H * u (t - σ) + ρ * u (t - r) * Real.exp (-u (t - r))) = 0
      linarith [hode t]
    · simpa only [nicholsonEquilibrium_def] using htop
  · rintro ⟨_, _, hu, hmono, hode, hbot, htop⟩
    refine ⟨hu, hmono, fun t ↦ ?_, hbot, ?_⟩
    · have ht := hode t
      rw [nicholsonFunctional_historySegment_apply] at ht
      change -deriv u t + (-δ * u t - H * u (t - σ) + ρ * u (t - r) * Real.exp (-u (t - r))) = 0
        at ht
      linarith
    · simpa only [nicholsonEquilibrium_def] using htop

/-- Explicit monotone operator $\mathbf{H}_\beta$ specialized to the Nicholson functional with
harvesting. -/
def nicholsonMonotoneOperator (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r) (β : ℝ)
    (φ : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  monotoneOperator r (hσ₀.trans hσr) (nicholsonFunctional δ H ρ σ r hσ₀ hσr)
    (continuous_nicholsonFunctional δ H ρ σ r hσ₀ hσr) β φ

theorem nicholsonMonotoneOperator_def (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r) (β : ℝ)
    (φ : C(ℝ, ℝ)) :
    nicholsonMonotoneOperator δ H ρ σ r hσ₀ hσr β φ =
      monotoneOperator r (hσ₀.trans hσr) (nicholsonFunctional δ H ρ σ r hσ₀ hσr)
        (continuous_nicholsonFunctional δ H ρ σ r hσ₀ hσr) β φ := by
  rfl

/-- Pointwise evaluation formula for $\mathbf{H}(\phi)(s)$ in Section 3.3:
$(\beta - \delta)\phi(s) - H \phi(s - \sigma) + \rho \phi(s - r) e^{-\phi(s - r)}$. -/
@[simp, grind =]
theorem nicholsonMonotoneOperator_apply (δ H ρ σ r : ℝ) (hσ₀ : 0 ≤ σ) (hσr : σ ≤ r) (β : ℝ)
    (φ : C(ℝ, ℝ)) (s : ℝ) :
    nicholsonMonotoneOperator δ H ρ σ r hσ₀ hσr β φ s =
      (β - δ) * φ s - H * φ (s - σ) + ρ * φ (s - r) * Real.exp (-φ (s - r)) := by
  rw [nicholsonMonotoneOperator_def, monotoneOperator_apply,
    nicholsonFunctional_historySegment_apply]
  ring

/-- Existence of a valid lower-solution amplitude $\alpha > 0$ satisfying both Lemma 3.5 `(B)` and
the Lemma 3.7 upper-solution compatibility bound $\alpha \le \frac{\kappa \mu_0}{\lambda + \mu_0}$
when $\sigma \in (0, \sigma_0]$ and condition `(A)` holds. -/
theorem exists_alpha_for_nicholson {δ H ρ σ r σ₀ lam ε : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hσ_pos : 0 < σ) (hσr : σ < r)
    (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀) (hlam : 0 < lam)
    (hchar : charZero δ H ρ σ r lam = 0) (hε_pos : 0 < ε) (hε_lt : ε < lam)
    (hA : 0 ≤ H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r)) :
    ∃ α > 0,
      α ≤ nicholsonEquilibrium δ H ρ * (1 / σ + δ) / (lam + (1 / σ + δ)) ∧
      α < (1 / ρ) * min
        (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
        ((-charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε)) /
          (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε))) := by
  have hσ₀_pos : 0 < σ₀ := hσ_pos.trans_le hσ_le
  have hσ₀' : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ) := by
    rw [mul_comm σ₀ H]; exact hσ₀.symm
  have hH : 0 < H := pos_H_of_sigma0_eq hσ₀_pos hσ₀'
  have hδH : 0 < δ + H := by linarith
  have hρ : 0 < ρ := hδH.trans ((one_lt_div hδH).1 hρ_gt)
  have hr : 0 < r := hσ_pos.trans hσr
  have hanti := strictAntiOn_charZero_of_le_sigma0 hδ hσ_pos hσ_le hσ₀ hρ_gt hr
  have hchi_neg : charZero δ H ρ σ r (lam + ε) < 0 := by
    have h1 : lam ∈ Set.Ici 0 := hlam.le
    have h2 : lam + ε ∈ Set.Ici 0 := show 0 ≤ lam + ε by linarith
    have hlt : lam < lam + ε := by linarith
    calc charZero δ H ρ σ r (lam + ε)
        < charZero δ H ρ σ r lam := hanti h1 h2 hlt
      _ = 0 := hchar
  have hneg_chi : 0 < -charZero δ H ρ σ r (lam + ε) := neg_pos.2 hchi_neg
  have hterm1_pos :
      0 < lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r) := by
    linarith
  have hnum_pos : 0 < -charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε) :=
    mul_pos hneg_chi (Real.rpow_pos_of_pos (add_pos hlam hε_pos) _)
  have hden_pos : 0 < 4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (sub_pos.2 hε_lt) _)
  let rhs : ℝ := (1 / ρ) * min
    (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
    ((-charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε)) /
      (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε)))
  have hrhs_pos : 0 < rhs :=
    mul_pos (one_div_pos.2 hρ) (lt_min hterm1_pos (div_pos hnum_pos hden_pos))
  let κ : ℝ := nicholsonEquilibrium δ H ρ
  let μ₀ : ℝ := 1 / σ + δ
  have hκ : 0 < κ := nicholsonEquilibrium_pos hρ_gt
  have hμ₀ : 0 < μ₀ := mu0_pos hδ hσ_pos
  have hcap_pos : 0 < κ * μ₀ / (lam + μ₀) := div_pos (mul_pos hκ hμ₀) (add_pos hlam hμ₀)
  refine ⟨min rhs (κ * μ₀ / (lam + μ₀)) / 2, half_pos (lt_min hrhs_pos hcap_pos), ?_, ?_⟩
  · exact (half_le_self (lt_min hrhs_pos hcap_pos).le).trans (min_le_right _ _)
  · exact (half_lt_self (lt_min hrhs_pos hcap_pos)).trans_le (min_le_left _ _)

/-- The inductive monotone iteration sequence `nicholsonIterateSeq` from Section 3.3 starting at
the upper solution $\bar{\varphi}$ with parameter $\beta = \mu_0 = 1/\sigma + \delta$. -/
def nicholsonIterateSeq {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ) (hρ_gt : 1 < ρ / (δ + H))
    (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ) (hσr : σ < r)
    (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀) (hlam : 0 < lam) (m : ℕ) :
    C(ℝ, ℝ) :=
  have hσ₀' : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ) := by rw [mul_comm σ₀ H]; exact hσ₀.symm
  have hH : 0 < H := pos_H_of_sigma0_eq (hσ_pos.trans_le hσ_le) hσ₀'
  have hδH : 0 < δ + H := by linarith
  have hH1 := hasNoIntermediateEquilibrium_nicholsonFunctional hσ_pos.le hσr.le hδH hρ_gt
  have hH2 := isExpQuasiMonotone_nicholsonFunctional_of_le hH.le hδH hρ_gt hρ_le hσ_pos.le hσr.le
    (mu0_pos hδ hσ_pos).le
    (by simpa only [mul_comm] using mu0_sub_delta_sub_exp_nonneg hδ ⟨hσ_pos, hσ_le⟩ hσ₀')
  let φ_sup := nicholsonUpperSol (nicholsonEquilibrium δ H ρ) lam (1 / σ + δ)
    (add_pos (mu0_pos hδ hσ_pos) hlam).ne'
  have hsup_mem := nicholsonUpperSol_mem_profileSet (nicholsonEquilibrium_pos hρ_gt) hlam
    (mu0_pos hδ hσ_pos)
  iterateSeq r (hσ_pos.le.trans hσr.le) (nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le)
    (continuous_nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le) hH1 hH2 φ_sup hsup_mem m

@[simp, grind =]
theorem nicholsonIterateSeq_zero {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ)
    (hσr : σ < r) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀)
    (hlam : 0 < lam) :
    nicholsonIterateSeq hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam 0 =
      nicholsonUpperSol (nicholsonEquilibrium δ H ρ) lam (1 / σ + δ)
        (add_pos (mu0_pos hδ hσ_pos) hlam).ne' := by
  simp only [nicholsonIterateSeq, iterateSeq_zero]

/-- Integral recursion Eq. (20) satisfied by `nicholsonIterateSeq`:
$x_{m+1}(t) = \int_{-\infty}^t e^{-\mu_0(t - s)} \mathbf{H}(x_m)(s)\, ds$. -/
theorem nicholsonIterateSeq_succ_apply {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ)
    (hσr : σ < r) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀)
    (hlam : 0 < lam) (m : ℕ) (t : ℝ) :
    nicholsonIterateSeq hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam (m + 1) t =
      ∫ s in Set.Iic t, Real.exp (-(1 / σ + δ) * (t - s)) *
        nicholsonMonotoneOperator δ H ρ σ r hσ_pos.le hσr.le (1 / σ + δ)
          (nicholsonIterateSeq hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam m) s := by
  simp only [nicholsonIterateSeq, iterateSeq_succ_apply, nicholsonMonotoneOperator_def]

/-- Pointwise limit `nicholsonLimitSolution` of the iterative scheme `nicholsonIterateSeq`. -/
def nicholsonLimitSolution {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ) (hρ_gt : 1 < ρ / (δ + H))
    (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ) (hσr : σ < r)
    (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀) (hlam : 0 < lam) (t : ℝ) :
    ℝ :=
  have hσ₀' : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ) := by rw [mul_comm σ₀ H]; exact hσ₀.symm
  have hH : 0 < H := pos_H_of_sigma0_eq (hσ_pos.trans_le hσ_le) hσ₀'
  have hδH : 0 < δ + H := by linarith
  have hH1 := hasNoIntermediateEquilibrium_nicholsonFunctional hσ_pos.le hσr.le hδH hρ_gt
  have hH2 := isExpQuasiMonotone_nicholsonFunctional_of_le hH.le hδH hρ_gt hρ_le hσ_pos.le hσr.le
    (mu0_pos hδ hσ_pos).le
    (by simpa only [mul_comm] using mu0_sub_delta_sub_exp_nonneg hδ ⟨hσ_pos, hσ_le⟩ hσ₀')
  let φ_sup := nicholsonUpperSol (nicholsonEquilibrium δ H ρ) lam (1 / σ + δ)
    (add_pos (mu0_pos hδ hσ_pos) hlam).ne'
  have hsup_mem := nicholsonUpperSol_mem_profileSet (nicholsonEquilibrium_pos hρ_gt) hlam
    (mu0_pos hδ hσ_pos)
  limitSolution r (hσ_pos.le.trans hσr.le) (nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le)
    (continuous_nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le) hH1 hH2 φ_sup hsup_mem t

/-- Pointwise convergence $x_m(t) \to x(t)$ of `nicholsonIterateSeq` to `nicholsonLimitSolution`.
-/
theorem tendsto_nicholsonIterateSeq {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ)
    (hσr : σ < r) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀)
    (hlam : 0 < lam) (hchar : charZero δ H ρ σ r lam = 0) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ nicholsonIterateSeq hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam m t)
      atTop (𝓝 (nicholsonLimitSolution hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam t)) := by
  have hσ₀' : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ) := by rw [mul_comm σ₀ H]; exact hσ₀.symm
  have hH : 0 < H := pos_H_of_sigma0_eq (hσ_pos.trans_le hσ_le) hσ₀'
  have hδH : 0 < δ + H := by linarith
  have hH1 := hasNoIntermediateEquilibrium_nicholsonFunctional hσ_pos.le hσr.le hδH hρ_gt
  have hH2 := isExpQuasiMonotone_nicholsonFunctional_of_le hH.le hδH hρ_gt hρ_le hσ_pos.le hσr.le
    (mu0_pos hδ hσ_pos).le
    (by simpa only [mul_comm] using mu0_sub_delta_sub_exp_nonneg hδ ⟨hσ_pos, hσ_le⟩ hσ₀')
  have hsup_sol := isUpperSolution_nicholsonUpperSol_mu0 hδ hρ_gt hρ_le ⟨hσ_pos, hσ_le⟩ hσr hσ₀'
    hlam hchar
  have hsup_mem := nicholsonUpperSol_mem_profileSet (nicholsonEquilibrium_pos hρ_gt) hlam
    (mu0_pos hδ hσ_pos)
  exact tendsto_iterateSeq (hσ_pos.le.trans hσr.le)
    (continuous_nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le) hH1 hH2 hsup_sol hsup_mem t

/-- Sandwich bounds $\underline{\varphi}(t) \le x(t) \le \bar{\varphi}(t)$ for
`nicholsonLimitSolution`. -/
theorem nicholsonLimitSolution_bounds {δ H ρ σ r σ₀ lam α ε t₀ : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ)
    (hσr : σ < r) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀)
    (hlam : 0 < lam) (hchar : charZero δ H ρ σ r lam = 0) (ht₀ : t₀ < 0) (hε_pos : 0 < ε)
    (hε_lt : ε < lam) (hα_pos : 0 < α)
    (hA : 0 ≤ H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
    (hB : α < (1 / ρ) * min
      (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
      ((-charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε)) /
        (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε))))
    (hbound : α ≤ nicholsonEquilibrium δ H ρ * (1 / σ + δ) / (lam + (1 / σ + δ))) (t : ℝ) :
    nicholsonLowerSol α ε lam t₀ t ≤
        nicholsonLimitSolution hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam t ∧
      nicholsonLimitSolution hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam t ≤
        nicholsonUpperSol (nicholsonEquilibrium δ H ρ) lam (1 / σ + δ)
          (add_pos (mu0_pos hδ hσ_pos) hlam).ne' t := by
  have hσ₀' : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ) := by rw [mul_comm σ₀ H]; exact hσ₀.symm
  have hH : 0 < H := pos_H_of_sigma0_eq (hσ_pos.trans_le hσ_le) hσ₀'
  have hδH : 0 < δ + H := by linarith
  have hρ : 0 < ρ := hδH.trans ((one_lt_div hδH).1 hρ_gt)
  have hH1 := hasNoIntermediateEquilibrium_nicholsonFunctional hσ_pos.le hσr.le hδH hρ_gt
  have hH2 := isExpQuasiMonotone_nicholsonFunctional_of_le hH.le hδH hρ_gt hρ_le hσ_pos.le hσr.le
    (mu0_pos hδ hσ_pos).le
    (by simpa only [mul_comm] using mu0_sub_delta_sub_exp_nonneg hδ ⟨hσ_pos, hσ_le⟩ hσ₀')
  have hsup_mem := nicholsonUpperSol_mem_profileSet (nicholsonEquilibrium_pos hρ_gt) hlam
    (mu0_pos hδ hσ_pos)
  have hsub_sol := isLowerSolution_nicholsonLowerSol hδ hρ hσ_pos hσr hlam hchar ht₀ hε_pos hε_lt
    hα_pos hA hB
  have hcomp := nicholsonLowerUpper_compatible (nicholsonEquilibrium_pos hρ_gt) hα_pos hε_pos hlam
    (mu0_pos hδ hσ_pos) ht₀ hbound
  exact limitSolution_bounds (hσ_pos.le.trans hσr.le)
    (continuous_nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le) hH1 hH2 hsup_mem hsub_sol hcomp.1
    hcomp.2.2 t

/-- Convergence of `nicholsonLimitSolution` to a monotone heteroclinic solution of the delayed
Nicholson equation with harvesting, trapped between $\underline{\varphi}$ and $\bar{\varphi}$. -/
theorem nicholsonLimitSolution_isNicholsonHeteroclinicSolution {δ H ρ σ r σ₀ lam α ε t₀ : ℝ}
    (hδ : 0 ≤ δ) (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1)
    (hσ_pos : 0 < σ) (hσr : σ < r) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1)
    (hσ_le : σ ≤ σ₀) (hlam : 0 < lam) (hchar : charZero δ H ρ σ r lam = 0) (ht₀ : t₀ < 0)
    (hε_pos : 0 < ε) (hε_lt : ε < lam) (hα_pos : 0 < α)
    (hA : 0 ≤ H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
    (hB : α < (1 / ρ) * min
      (lam + δ + H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r))
      ((-charZero δ H ρ σ r (lam + ε) * (lam + ε) ^ ((lam + ε) / ε)) /
        (4 * ε ^ 2 * (lam - ε) ^ ((lam - ε) / ε))))
    (hbound : α ≤ nicholsonEquilibrium δ H ρ * (1 / σ + δ) / (lam + (1 / σ + δ))) :
    IsNicholsonHeteroclinicSolution δ H ρ σ r
      (nicholsonLimitSolution hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam) := by
  have hσ₀' : 1 = σ₀ * H * Real.exp (1 + σ₀ * δ) := by rw [mul_comm σ₀ H]; exact hσ₀.symm
  have hH : 0 < H := pos_H_of_sigma0_eq (hσ_pos.trans_le hσ_le) hσ₀'
  have hδH : 0 < δ + H := by linarith
  have hρ : 0 < ρ := hδH.trans ((one_lt_div hδH).1 hρ_gt)
  have hH1 := hasNoIntermediateEquilibrium_nicholsonFunctional hσ_pos.le hσr.le hδH hρ_gt
  have hH2 := isExpQuasiMonotone_nicholsonFunctional_of_le hH.le hδH hρ_gt hρ_le hσ_pos.le hσr.le
    (mu0_pos hδ hσ_pos).le
    (by simpa only [mul_comm] using mu0_sub_delta_sub_exp_nonneg hδ ⟨hσ_pos, hσ_le⟩ hσ₀')
  have hsup_sol := isUpperSolution_nicholsonUpperSol_mu0 hδ hρ_gt hρ_le ⟨hσ_pos, hσ_le⟩ hσr hσ₀'
    hlam hchar
  have hsup_mem := nicholsonUpperSol_mem_profileSet (nicholsonEquilibrium_pos hρ_gt) hlam
    (mu0_pos hδ hσ_pos)
  have hsub_sol := isLowerSolution_nicholsonLowerSol hδ hρ hσ_pos hσr hlam hchar ht₀ hε_pos hε_lt
    hα_pos hA hB
  have hcomp := nicholsonLowerUpper_compatible (nicholsonEquilibrium_pos hρ_gt) hα_pos hε_pos hlam
    (mu0_pos hδ hσ_pos) ht₀ hbound
  have hlem := (limitSolution_lemalim (hσ_pos.le.trans hσr.le)
    (continuous_nicholsonFunctional δ H ρ σ r hσ_pos.le hσr.le) hH1 hH2 hsup_sol hsup_mem hsub_sol
    hcomp.1 hcomp.2.1 hcomp.2.2).1
  exact (isNicholsonHeteroclinicSolution_iff_isMonotoneHeteroclinicSolution hσ_pos.le hσr.le hδH
    hρ_gt _).2 hlem

/-- Main existence theorem: if $1 < \frac{\rho}{\delta + H} \le e$, $\lambda > 0$ is a root of
$-z - \delta - H e^{-\sigma z} + \rho e^{-r z} = 0$, $\sigma < r$, $\sigma \in (0, \sigma_0]$
with $H \sigma_0 e^{1 + \sigma_0 \delta} = 1$, and
$H e^{-(\lambda + \epsilon)\sigma} - \rho e^{-(\lambda + \epsilon)r} \ge 0$ for some
$0 < \epsilon < \lambda$, then the Nicholson delayed model with linear harvesting admits a
monotone heteroclinic solution connecting $0$ and $\ln(\rho / (\delta + H)) > 0$. -/
theorem exists_monotone_heteroclinic_nicholson {δ H ρ σ r σ₀ lam : ℝ} (hδ : 0 ≤ δ)
    (hρ_gt : 1 < ρ / (δ + H)) (hρ_le : ρ / (δ + H) ≤ Real.exp 1) (hσ_pos : 0 < σ)
    (hσr : σ < r) (hσ₀ : H * σ₀ * Real.exp (1 + σ₀ * δ) = 1) (hσ_le : σ ≤ σ₀)
    (hlam : 0 < lam) (hchar : charZero δ H ρ σ r lam = 0)
    (hcond3 : ∃ ε ∈ Set.Ioo 0 lam,
      0 ≤ H * Real.exp (-(lam + ε) * σ) - ρ * Real.exp (-(lam + ε) * r)) :
    0 < nicholsonEquilibrium δ H ρ ∧
      ∃ u : ℝ → ℝ, IsNicholsonHeteroclinicSolution δ H ρ σ r u := by
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hA⟩ := hcond3
  obtain ⟨α, hα_pos, hbound, hB⟩ := exists_alpha_for_nicholson hδ hρ_gt hσ_pos hσr hσ₀ hσ_le hlam
    hchar hε_pos hε_lt hA
  refine ⟨nicholsonEquilibrium_pos hρ_gt,
    nicholsonLimitSolution hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le hlam, ?_⟩
  exact nicholsonLimitSolution_isNicholsonHeteroclinicSolution hδ hρ_gt hρ_le hσ_pos hσr hσ₀ hσ_le
    hlam hchar (by norm_num : (-1 : ℝ) < 0) hε_pos hε_lt hα_pos hA hB hbound

end Papers.arxiv_2505_11657
