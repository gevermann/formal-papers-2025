module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.TacklindUniqueness
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2501_18721.Basic
public import Papers.arxiv_2501_18721.KelvinAndBessel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Black--Scholes Log-Drift Reduction, Täcklind Uniqueness, and Call Valuation Formula

Formalization of Section 6 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`), together with a
one-dimensional parabolic comparison principle, CEV barrier step lemma, and Täcklind step
iteration driver reused in `TacklindUniqueness.lean`.

## Main declarations

- `Papers.arxiv_2501_18721.parabolic_1d_le_of_sub_diff_le`,
  `Papers.arxiv_2501_18721.cev_abs_le_barrier`,
  `Papers.arxiv_2501_18721.tacklind_iter_abs_le`,
  `Papers.arxiv_2501_18721.tacklind_iter_abs_le_zero`: parabolic comparison and Täcklind step
  iteration machinery.
- `Papers.arxiv_2501_18721.bsToHeat`, `Papers.arxiv_2501_18721.heatToBS`,
  `Papers.arxiv_2501_18721.solvesCEVPDEOn_one_iff_solvesHeatPDEOn_bsToHeat`,
  `Papers.arxiv_2501_18721.isCEVCauchySol_one_iff_isHeatCauchySol_bsToHeat`: log-drift heat
  reduction for $\alpha = 1$.
- `Papers.arxiv_2501_18721.HasBSTacklindGrowthOn`,
  `Papers.arxiv_2501_18721.bs_eq_zero_of_hasBSTacklindGrowthOn`,
  `Papers.arxiv_2501_18721.bs_eq_of_hasBSTacklindGrowthOn`,
  `Papers.arxiv_2501_18721.callPayoff_mem_bsTacklind`,
  `Papers.arxiv_2501_18721.bsCallFormula`,
  `Papers.arxiv_2501_18721.bs_hasOptionBoundaryLimitsIoi_of_callPayoff`: Black--Scholes
  Täcklind uniqueness and call formula.

## Source correspondence

- **Section 6** (`main.tex` lines 440--450, Black--Scholes Täcklind class):
  log-drift heat reduction (`bsToHeat`, `heatToBS`, `bs_eq_of_hasBSTacklindGrowthOn_of_contDiff`),
  direct Täcklind uniqueness (`bs_eq_of_hasBSTacklindGrowthOn`), payoff membership
  (`callPayoff_mem_bsTacklind`), and the Black--Scholes call formula (`bsCallFormula`,
  `bs_hasOptionBoundaryLimitsIoi_of_callPayoff`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology ContDiff

namespace Papers.arxiv_2501_18721

open Filter ParabolicPDE ProbabilityTheory Set

/-! ### 1. One-Dimensional Parabolic Comparison and Shared Täcklind Iteration -/

/-- One-dimensional parabolic comparison principle on $[t_0, t_1] \times [x_0, x_1]$ requiring
only classical differentiability in time and twice pointwise differentiability in space on
$(t_0, t_1] \times (x_0, x_1)$. -/
theorem parabolic_1d_le_of_sub_diff_le {a : ℝ → ℝ} {t₀ t₁ x₀ x₁ : ℝ} {u : ℝ → ℝ → ℝ}
    (ht : t₀ < t₁) (_hx : x₀ < x₁) (ha : ∀ x ∈ Set.Ioo x₀ x₁, 0 ≤ a x)
    (hcont : ContinuousOn (Function.uncurry u) (Set.Icc t₀ t₁ ×ˢ Set.Icc x₀ x₁))
    (hdiff_t : ∀ t ∈ Set.Ioc t₀ t₁, ∀ x ∈ Set.Ioo x₀ x₁, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (_hdiff_x : ∀ t ∈ Set.Ioc t₀ t₁, ∀ x ∈ Set.Ioo x₀ x₁, DifferentiableAt ℝ (u t) x)
    (hdiff2_x : ∀ t ∈ Set.Ioc t₀ t₁, ∀ x ∈ Set.Ioo x₀ x₁, DifferentiableAt ℝ (deriv (u t)) x)
    (hpde : ∀ t ∈ Set.Ioc t₀ t₁, ∀ x ∈ Set.Ioo x₀ x₁,
      deriv (fun s ↦ u s x) t ≤ a x * deriv (deriv (u t)) x)
    (hbot : ∀ x ∈ Set.Icc x₀ x₁, u t₀ x ≤ 0)
    (hleft : ∀ t ∈ Set.Icc t₀ t₁, u t x₀ ≤ 0)
    (hright : ∀ t ∈ Set.Icc t₀ t₁, u t x₁ ≤ 0) :
    ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Set.Icc x₀ x₁, u t x ≤ 0 := by
  intro t_in ht_in x_in hx_in
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set ε : ℝ := δ / (t₁ - t₀)
  have hε : 0 < ε := div_pos hδ (sub_pos.mpr ht)
  have hwcont : ContinuousOn (fun p : ℝ × ℝ ↦ Function.uncurry u p - ε * (p.1 - t₀))
      (Set.Icc t₀ t₁ ×ˢ Set.Icc x₀ x₁) :=
    hcont.sub (continuousOn_const.mul (continuousOn_fst.sub continuousOn_const))
  obtain ⟨⟨t, x⟩, hmem, hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨(t_in, x_in), ht_in, hx_in⟩ hwcont
  have hmax' : ∀ s ∈ Set.Icc t₀ t₁, ∀ y ∈ Set.Icc x₀ x₁,
      u s y - ε * (s - t₀) ≤ u t x - ε * (t - t₀) :=
    fun s hs y hy ↦ isMaxOn_iff.mp hmax (s, y) ⟨hs, hy⟩
  have hw_le : u t x - ε * (t - t₀) ≤ 0 := by
    by_contra! hw_pos
    have h0 : 0 ≤ ε * (t - t₀) := mul_nonneg hε.le (sub_nonneg.mpr hmem.1.1)
    have ht_gt : t₀ < t := by
      by_contra hle
      have hteq : t = t₀ := le_antisymm (not_lt.mp hle) hmem.1.1
      rw [hteq, sub_self, mul_zero, sub_zero] at hw_pos; linarith [hbot x hmem.2]
    have hx_gt : x₀ < x := by
      by_contra hle; have hxeq : x = x₀ := le_antisymm (not_lt.mp hle) hmem.2.1
      linarith [hleft t hmem.1, hxeq ▸ hw_pos]
    have hx_lt : x < x₁ := by
      by_contra hle; have hxeq : x = x₁ := le_antisymm hmem.2.2 (not_lt.mp hle)
      linarith [hright t hmem.1, hxeq ▸ hw_pos]
    have ht_ioc : t ∈ Set.Ioc t₀ t₁ := ⟨ht_gt, hmem.1.2⟩
    have hx_ioo : x ∈ Set.Ioo x₀ x₁ := ⟨hx_gt, hx_lt⟩
    have hg : HasDerivAt (fun s ↦ u s x - ε * (s - t₀)) (deriv (fun s ↦ u s x) t - ε) t :=
      (hdiff_t t ht_ioc x hx_ioo).hasDerivAt.fun_sub
        (by simpa using ((hasDerivAt_id' t).sub_const t₀).const_mul ε)
    have hleft_t : IsLocalMaxOn (fun s ↦ u s x - ε * (s - t₀)) (Set.Iic t) t :=
      Filter.mem_of_superset (Icc_mem_nhdsLE ht_gt) fun s hs ↦
        hmax' s ⟨hs.1, hs.2.trans hmem.1.2⟩ x hmem.2
    have ht_ge : ε ≤ deriv (fun s ↦ u s x) t := by
      linarith [hleft_t.hasDerivWithinAt_Iic_nonneg hg.hasDerivWithinAt]
    have hdx0 : deriv (u t) x = 0 := by
      refine IsLocalMax.deriv_eq_zero ?_
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_ioo) fun y hy ↦ by
        linarith [hmax' t hmem.1 y (Ioo_subset_Icc_self hy)]
    have hd2_le : deriv (deriv (u t)) x ≤ 0 := by
      by_contra! hd2_pos
      have hpos_ev : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < deriv (u t) (x + d) := by
        filter_upwards [(hdiff2_x t ht_ioc x hx_ioo).hasDerivAt.tendsto_slope_zero_right.eventually
          (lt_mem_nhds hd2_pos), self_mem_nhdsWithin] with d hd hd0
        rw [smul_eq_mul, hdx0, sub_zero] at hd
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr hd0)).mp hd
      have hlt_ev : ∀ᶠ d in 𝓝[>] (0 : ℝ), x + d < x₁ :=
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hx_lt)) fun d hd ↦ by linarith [hd.2]
      obtain ⟨b, hb_pos, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hpos_ev.and hlt_ev)
      have hb0 : 0 < b := hb_pos
      have hxb_mem : x + b < x₁ := (hb ⟨hb_pos, le_rfl⟩).2
      have hcont_x : ContinuousOn (u t) (Set.Icc x (x + b)) :=
        hcont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦
          ⟨hmem.1, ⟨hx_gt.le.trans hy.1, hy.2.trans hxb_mem.le⟩⟩
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc x (x + b)) hcont_x fun y hy ↦ by
        rw [interior_Icc, Set.mem_Ioo] at hy
        simpa [add_sub_cancel] using (hb ⟨sub_pos.mpr hy.1, sub_le_iff_le_add'.mpr hy.2.le⟩).1
      have hlt_u : u t x < u t (x + b) :=
        hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      linarith [hmax' t hmem.1 (x + b) ⟨hx_gt.le.trans (by linarith), hxb_mem.le⟩]
    linarith [hpde t ht_ioc x hx_ioo, mul_nonpos_of_nonneg_of_nonpos (ha x hx_ioo) hd2_le]
  have htle : ε * (t_in - t₀) ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right ht_in.2 t₀) hε.le
    simpa [ε, div_mul_cancel₀ _ (sub_pos.mpr ht).ne'] using hmul
  linarith [hmax' t_in ht_in x_in hx_in]

/-- Symmetric barrier comparison step for CEV solutions on $[t_0, t_0 + \Delta s] \times [x_0, x_1]$
with $0 \le x_0 < x_1$. -/
theorem cev_abs_le_barrier {σ α T t₀ Δs x₀ x₁ C M₀ : ℝ} {w B_bar : ℝ → ℝ → ℝ}
    (hΔs : 0 < Δs) (hx : x₀ < x₁) (hx₀ : 0 ≤ x₀) (hC : 0 ≤ C) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ + Δs < T)
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.Icc x₀ x₁))
    (hw_pde : SolvesCEVPDEOn σ α (Set.Ioo 0 T) w)
    (hb_cont : ContinuousOn (Function.uncurry B_bar) (Set.Icc 0 Δs ×ˢ Set.Icc x₀ x₁))
    (hb_dt : ∀ s ∈ Set.Ioc 0 Δs, ∀ x ∈ Set.Ioo x₀ x₁, DifferentiableAt ℝ (fun τ ↦ B_bar τ x) s)
    (hb_dx : ∀ s ∈ Set.Ioc 0 Δs, ∀ x ∈ Set.Ioo x₀ x₁, DifferentiableAt ℝ (B_bar s) x)
    (hb_dxx : ∀ s ∈ Set.Ioc 0 Δs, ∀ x ∈ Set.Ioo x₀ x₁, DifferentiableAt ℝ (deriv (B_bar s)) x)
    (hb_pde : ∀ s ∈ Set.Ioc 0 Δs, ∀ x ∈ Set.Ioo x₀ x₁,
      (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * α) * deriv (deriv (B_bar s)) x ≤
        deriv (fun τ ↦ B_bar τ x) s)
    (hinit : ∀ x ∈ Set.Icc x₀ x₁, |w t₀ x| ≤ M₀)
    (hb_nonneg : ∀ x ∈ Set.Icc x₀ x₁, 0 ≤ B_bar 0 x)
    (hleft : ∀ s ∈ Set.Icc 0 Δs, |w (t₀ + s) x₀| ≤ C * B_bar s x₀ + M₀)
    (hright : ∀ s ∈ Set.Icc 0 Δs, |w (t₀ + s) x₁| ≤ C * B_bar s x₁ + M₀) :
    ∀ s ∈ Set.Icc 0 Δs, ∀ x ∈ Set.Icc x₀ x₁, |w (t₀ + s) x| ≤ C * B_bar s x + M₀ := by
  have hw_shift : ContinuousOn (Function.uncurry fun s x ↦ w (t₀ + s) x)
      (Set.Icc 0 Δs ×ˢ Set.Icc x₀ x₁) :=
    hw_cont.comp
      (Continuous.prodMk (continuous_const.add continuous_fst) continuous_snd).continuousOn
      fun p ⟨hs, hx_m⟩ ↦ by
        change (t₀ + p.1, p.2) ∈ Set.Icc 0 T ×ˢ Set.Icc x₀ x₁
        exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx_m⟩
  rw [solvesCEVPDEOn_iff] at hw_pde
  have hside : ∀ sign : ℝ, |sign| = 1 → ∀ s ∈ Set.Icc 0 Δs, ∀ x ∈ Set.Icc x₀ x₁,
      sign * w (t₀ + s) x - C * B_bar s x - M₀ ≤ 0 := by
    intro sign hsign
    have hEq_sp : ∀ s ∈ Set.Ioc 0 Δs, ∀ x ∈ Set.Ioo x₀ x₁,
        deriv (fun y ↦ sign * w (t₀ + s) y - C * B_bar s y - M₀) =ᶠ[𝓝 x]
          fun y ↦ sign * deriv (w (t₀ + s)) y - C * deriv (B_bar s) y := fun s hs x hx_m ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds hx_m] with y hy
      have hts : t₀ + s ∈ Set.Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [deriv_sub_const, deriv_fun_sub ((hw_pde _ hts y (hx₀.trans_lt hy.1)).2.1.const_mul sign)
        ((hb_dx s hs y hy).const_mul C), deriv_const_mul_field, deriv_const_mul_field]
    have hsign_bd : ∀ a : ℝ, sign * a ≤ |a| := fun a ↦ by
      rcases eq_or_eq_neg_of_abs_eq hsign with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    refine parabolic_1d_le_of_sub_diff_le (a := fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * α))
      hΔs hx (fun x hx_m ↦ by have : 0 < x := hx₀.trans_lt hx_m.1; positivity)
      (((continuousOn_const.mul hw_shift).sub (continuousOn_const.mul hb_cont)).sub
        continuousOn_const)
      (fun s hs x hx_m ↦ (((hw_pde _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
        (hx₀.trans_lt hx_m.1)).1.comp s
        ((hasDerivAt_id' s).const_add t₀).differentiableAt).const_mul sign |>.sub
        ((hb_dt s hs x hx_m).const_mul C)).sub_const M₀)
      (fun s hs x hx_m ↦ (((hw_pde _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
        (hx₀.trans_lt hx_m.1)).2.1.const_mul sign).sub
          ((hb_dx s hs x hx_m).const_mul C)).sub_const M₀)
      (fun s hs x hx_m ↦ (((hw_pde _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ x
        (hx₀.trans_lt hx_m.1)).2.2.1.const_mul sign).sub
        ((hb_dxx s hs x hx_m).const_mul C)).congr_of_eventuallyEq (hEq_sp s hs x hx_m))
      (fun s hs x hx_m ↦ by
        have hts : t₀ + s ∈ Set.Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hx_p : 0 < x := hx₀.trans_lt hx_m.1
        have hwt := (hw_pde _ hts x hx_p).1
        have hdt_w : HasDerivAt (fun τ ↦ w (t₀ + τ) x) (deriv (fun τ ↦ w τ x) (t₀ + s)) s := by
          simpa [Function.comp_def] using hwt.hasDerivAt.comp s ((hasDerivAt_id' s).const_add t₀)
        have hdt_eq : deriv (fun τ ↦ sign * w (t₀ + τ) x - C * B_bar τ x - M₀) s =
            sign * deriv (fun τ ↦ w τ x) (t₀ + s) - C * deriv (fun τ ↦ B_bar τ x) s := by
          rw [deriv_sub_const, deriv_fun_sub (hdt_w.differentiableAt.const_mul sign)
            ((hb_dt s hs x hx_m).const_mul C), deriv_const_mul_field, deriv_const_mul_field,
            hdt_w.deriv]
        have hd2_eq : deriv (deriv (fun y ↦ sign * w (t₀ + s) y - C * B_bar s y - M₀)) x =
            sign * deriv (deriv (w (t₀ + s))) x - C * deriv (deriv (B_bar s)) x := by
          rw [(hEq_sp s hs x hx_m).deriv_eq,
            deriv_fun_sub ((hw_pde _ hts x hx_p).2.2.1.const_mul sign)
              ((hb_dxx s hs x hx_m).const_mul C),
            deriv_const_mul_field, deriv_const_mul_field]
        have hpde_w := (hw_pde _ hts x hx_p).2.2.2; rw [cevOp_def] at hpde_w
        have hbar := hb_pde s hs x hx_m
        rw [hdt_eq, hd2_eq, hpde_w]; nlinarith [hC])
      (fun x hx_m ↦ by
        rw [add_zero]; linarith [hsign_bd (w t₀ x), hinit x hx_m, mul_nonneg hC (hb_nonneg x hx_m)])
      (fun s hs ↦ by linarith [hsign_bd (w (t₀ + s) x₀), hleft s hs])
      (fun s hs ↦ by linarith [hsign_bd (w (t₀ + s) x₁), hright s hs])
  intro s hs x hx_m
  have hp := hside 1 (by norm_num) s hs x hx_m
  have hm := hside (-1) (by norm_num) s hs x hx_m
  simp only [one_mul, neg_one_mul] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reusable Täcklind step-iteration driver: if `|w 0 y| ≤ M_init` on every `I r`, `|w|`
propagates inward across a nested family `I r` over time steps `δ ≤ c * (r / max (h (2 * r)) 1)`
with exponential step error `2 * B * exp (-a * r)`, then `|w t₀ x| ≤ M_init`. -/
theorem tacklind_iter_abs_le {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {I : ℝ → Set ℝ}
    {t₀ rMin c a B M_init x : ℝ} (hh : IsTacklindFunction h) (ht₀ : 0 < t₀) (hrMin : 1 ≤ rMin)
    (hc : 0 < c) (ha : 0 < a) (hB : 0 ≤ B)
    (hmono : ∀ ⦃r₁ r₂ : ℝ⦄, r₁ ≤ r₂ → I r₁ ⊆ I r₂)
    (hinit : ∀ r > 0, ∀ y ∈ I r, |w 0 y| ≤ M_init)
    (hx_in : ∃ R₁ : ℝ, rMin ≤ R₁ ∧ x ∈ I R₁)
    (hstep : ∀ ⦃r M₀ t_k δ : ℝ⦄, rMin ≤ r → M_init ≤ M₀ → 0 ≤ t_k → 0 < δ →
      δ ≤ c * (r / max (h (2 * r)) 1) → t_k + δ ≤ t₀ →
      (∀ y ∈ I (2 * r), |w t_k y| ≤ M₀) →
      ∀ y ∈ I r, |w (t_k + δ) y| ≤ M₀ + 2 * B * Real.exp (-a * r)) :
    |w t₀ x| ≤ M_init := by
  obtain ⟨R₁, hR₁, hx_mem⟩ := hx_in
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hgeom : Summable (fun j : ℕ ↦ 2 * B * Real.exp (-a * (2 : ℝ) ^ j)) := by
    have hsum : Summable (fun n : ℕ ↦ (Real.exp (-a)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    refine ((hsum.comp_injective (Nat.pow_right_injective le_rfl)).mul_left (2 * B)).congr
      fun j ↦ by
        dsimp only [Function.comp_def]
        rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]; ring_nf
  have htail_tend : Tendsto (fun K : ℕ ↦
      ∑' m : ℕ, 2 * B * Real.exp (-a * (2 : ℝ) ^ (m + (K + 1)))) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun K : ℕ ↦ (∑' m : ℕ, 2 * B * Real.exp (-a * (2 : ℝ) ^ m)) -
        ∑ m ∈ Finset.range (K + 1), 2 * B * Real.exp (-a * (2 : ℝ) ^ m)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ∑' m : ℕ, 2 * B * Real.exp (-a * (2 : ℝ) ^ m))).sub
        (hgeom.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      simpa only [sub_self, Function.comp_def] using h1
    refine hsub0.congr fun K ↦ ?_
    rw [← hgeom.sum_add_tsum_nat_add (K + 1)]; ring
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_tend (ε / 2) (by positivity)
  set r₀ : ℝ := max R₁ ((2 : ℝ) ^ K₀)
  have hr₀_pos : 0 < r₀ := (zero_lt_one.trans_le hrMin).trans_le (hR₁.trans (le_max_left _ _))
  let r : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * r₀
  let M : ℕ → ℝ := fun j ↦ max (h (r (j + 1))) 1
  let Δs : ℕ → ℝ := fun j ↦ c * (r j / M j)
  have hr_ge : ∀ j : ℕ, rMin ≤ r j := fun j ↦
    le_mul_of_one_le_left (zero_lt_one.trans_le hrMin).le (one_le_pow₀ one_le_two) |>.trans
      (mul_le_mul_of_nonneg_left (hR₁.trans (le_max_left _ _)) (by positivity))
  have hΔs_pos : ∀ j : ℕ, 0 < Δs j := fun j ↦ by
    have : 0 < r j := (zero_lt_one.trans_le hrMin).trans_le (hr_ge j)
    have : 1 ≤ M j := le_max_right _ _
    simp only [Δs]; positivity
  have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, Δs j) atTop atTop :=
    ((hh.div_sum_tendsto_atTop one_lt_two zero_lt_two hr₀_pos).const_mul_atTop hc).congr fun N ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Δs, M, r, pow_succ]; ring_nf
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hsum_tend t₀)
  set N : ℕ := max N₀ 1
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc (N + 1 - k) N, Δs j
  have hS_step : ∀ k < N, S (k + 1) = S k + Δs (N - k) := fun k hk ↦ by
    simp only [S]
    rw [show N + 1 - (k + 1) = N - k by omega, show N + 1 - k = N - k + 1 by omega,
      ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : N - k ≤ N), Finset.sum_insert (by simp),
      add_comm]
  let tGrid : ℕ → ℝ := fun k ↦ min (S k) t₀
  have htGrid_step : ∀ k < N, ∃ δ ∈ Set.Icc 0 (Δs (N - k)),
      tGrid (k + 1) = tGrid k + δ := fun k hk ↦
    ⟨tGrid (k + 1) - tGrid k,
      ⟨sub_nonneg.mpr (min_le_min (by rw [hS_step k hk]; linarith [(hΔs_pos (N - k)).le]) le_rfl),
        by simp only [tGrid, hS_step k hk]; rcases le_total (S k) t₀ with hSk | hSk
           · rw [min_eq_left hSk]; linarith [min_le_left (S k + Δs (N - k)) t₀]
           · rw [min_eq_right hSk, min_eq_right (by linarith [(hΔs_pos (N - k)).le])]
             linarith [(hΔs_pos (N - k)).le]⟩, by ring⟩
  have htGrid_le : ∀ k ≤ N, tGrid k ∈ Set.Icc 0 t₀ := fun k _ ↦
    ⟨le_min (Finset.sum_nonneg fun j _ ↦ (hΔs_pos j).le) ht₀.le, min_le_right _ _⟩
  let stepErr : ℕ → ℝ := fun j ↦ 2 * B * Real.exp (-a * r j)
  have hbound_ind : ∀ k ≤ N, ∀ y ∈ I (r (N + 1 - k)),
      |w (tGrid k) y| ≤ M_init + ∑ j ∈ Finset.Icc (N + 1 - k) N, stepErr j := by
    intro k hk
    induction k with
    | zero =>
      intro y hy
      simp only [tGrid, S, Nat.sub_zero, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self N),
        Finset.sum_empty, add_zero, min_eq_left ht₀.le]
      exact hinit (r (N + 1)) ((zero_lt_one.trans_le hrMin).trans_le (hr_ge _)) y hy
    | succ k ih =>
      intro y hy
      have hkN : k < N := Nat.lt_of_succ_le hk
      set j : ℕ := N - k
      have hr_next : r (j + 1) = 2 * r j := by simp only [r, pow_succ]; ring
      rw [show N + 1 - (k + 1) = j by omega] at hy
      obtain ⟨δ, hδ_mem, hδ_eq⟩ := htGrid_step k hkN
      rw [hδ_eq, show N + 1 - (k + 1) = j by omega, show j = N - k from rfl,
        ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : N - k ≤ N),
        Finset.sum_insert (by simp), add_comm (stepErr (N - k)), ← add_assoc,
        show N - k + 1 = N + 1 - k by omega]
      rcases hδ_mem.1.eq_or_lt with rfl | hδ_pos
      · rw [add_zero]
        have hr_le : r j ≤ r (j + 1) := by
          rw [hr_next]; linarith [(zero_lt_one.trans_le hrMin).le.trans (hr_ge j)]
        linarith [ih hkN.le y ((show N + 1 - k = j + 1 by omega) ▸ hmono hr_le hy),
          show 0 ≤ stepErr (N - k) by simp only [stepErr]; positivity]
      · have hδ_le : δ ≤ c * (r j / max (h (2 * r j)) 1) := by
          simpa only [Δs, M, j, hr_next] using hδ_mem.2
        have hM₀_ge : M_init ≤ M_init + ∑ m ∈ Finset.Icc (N + 1 - k) N, stepErr m :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by simp only [stepErr]; positivity)
        exact hstep (hr_ge j) hM₀_ge (htGrid_le k hkN.le).1 hδ_pos hδ_le
          (by rw [← hδ_eq]; exact (htGrid_le (k + 1) hk).2)
          (fun z hz ↦ ih hkN.le z (by rw [show N + 1 - k = j + 1 by omega, hr_next]; exact hz)) y hy
  have hfinal := hbound_ind N le_rfl x (by
    rw [Nat.add_sub_cancel_left]
    exact hmono (by have : R₁ ≤ r₀ := le_max_left _ _; simp only [r, pow_one]; linarith) hx_mem)
  rw [Nat.add_sub_cancel_left, show tGrid N = t₀ from min_eq_right
    ((by simp only [S, Nat.add_sub_cancel_left] : S N = ∑ j ∈ Finset.Icc 1 N, Δs j) ▸
      hN₀ N (le_max_left N₀ 1))] at hfinal
  have hsum_le : ∑ j ∈ Finset.Icc 1 N, stepErr j ≤
      ∑ m ∈ Finset.Ico (K₀ + 1) (N + (K₀ + 1)), 2 * B * Real.exp (-a * (2 : ℝ) ^ m) := by
    have hshift : ∑ j ∈ Finset.Icc 1 N, 2 * B * Real.exp (-a * (2 : ℝ) ^ (j + K₀)) =
        ∑ m ∈ Finset.Ico (K₀ + 1) (N + (K₀ + 1)), 2 * B * Real.exp (-a * (2 : ℝ) ^ m) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
      have hadd := Finset.sum_Ico_add (fun m ↦ 2 * B * Real.exp (-a * (2 : ℝ) ^ m)) 1 (N + 1) K₀
      rw [show 1 + K₀ = K₀ + 1 by omega, show N + 1 + K₀ = N + (K₀ + 1) by omega] at hadd
      rw [← hadd]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm j K₀]
    rw [← hshift]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hr_b : (2 : ℝ) ^ (j + K₀) ≤ r j := by
      rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    nlinarith
  have htail_le : ∑ m ∈ Finset.Ico (K₀ + 1) (N + (K₀ + 1)), 2 * B * Real.exp (-a * (2 : ℝ) ^ m) ≤
      ∑' m : ℕ, 2 * B * Real.exp (-a * (2 : ℝ) ^ (m + (K₀ + 1))) := by
    have hadd := Finset.sum_Ico_add (fun m ↦ 2 * B * Real.exp (-a * (2 : ℝ) ^ m)) 0 N (K₀ + 1)
    rw [zero_add, add_comm N (K₀ + 1)] at hadd
    have heq : ∑ m ∈ Finset.Ico (K₀ + 1) (K₀ + 1 + N), 2 * B * Real.exp (-a * (2 : ℝ) ^ m) =
        ∑ m ∈ Finset.Ico 0 N, 2 * B * Real.exp (-a * (2 : ℝ) ^ (m + (K₀ + 1))) := by
      rw [← hadd]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [add_comm m (K₀ + 1)]
    rw [add_comm N (K₀ + 1), heq]
    exact ((summable_nat_add_iff (K₀ + 1)).mpr hgeom).sum_le_tsum (Finset.Ico 0 N) fun _ _ ↦ by
      positivity
  have htsum_lt : ∑' m : ℕ, 2 * B * Real.exp (-a * (2 : ℝ) ^ (m + (K₀ + 1))) < ε := by
    have habs0 := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at habs0
    linarith
  linarith

/-- Reusable Täcklind step-iteration driver: if `|w|` propagates inward across a nested family
`I r` over time steps `δ ≤ c * (r / max (h (2 * r)) 1)` with exponential step error
`2 * B * exp (-a * r)`, and `w 0 = 0`, then `w t₀ x = 0`. -/
theorem tacklind_iter_abs_le_zero {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {I : ℝ → Set ℝ}
    {t₀ rMin c a B x : ℝ} (hh : IsTacklindFunction h) (ht₀ : 0 < t₀) (hrMin : 1 ≤ rMin)
    (hc : 0 < c) (ha : 0 < a) (hB : 0 ≤ B)
    (hmono : ∀ ⦃r₁ r₂ : ℝ⦄, r₁ ≤ r₂ → I r₁ ⊆ I r₂)
    (hinit : ∀ r > 0, ∀ y ∈ I r, w 0 y = 0)
    (hx_in : ∃ R₁ : ℝ, rMin ≤ R₁ ∧ x ∈ I R₁)
    (hstep : ∀ ⦃r M₀ t_k δ : ℝ⦄, rMin ≤ r → 0 ≤ M₀ → 0 ≤ t_k → 0 < δ →
      δ ≤ c * (r / max (h (2 * r)) 1) → t_k + δ ≤ t₀ →
      (∀ y ∈ I (2 * r), |w t_k y| ≤ M₀) →
      ∀ y ∈ I r, |w (t_k + δ) y| ≤ M₀ + 2 * B * Real.exp (-a * r)) :
    w t₀ x = 0 :=
  abs_eq_zero.mp (le_antisymm (tacklind_iter_abs_le hh ht₀ hrMin hc ha hB hmono
    (fun r hr y hy ↦ by rw [hinit r hr y hy, abs_zero]) hx_in hstep) (abs_nonneg _))

/-! ### 2. Log-Drift Heat Reduction for the Black--Scholes Equation ($\alpha = 1$) -/

/-- Log-drift coordinate change $\bar{U}(t, y) = U(t, \exp(y + \frac{1}{2}\sigma^2 t))$
reducing the Black--Scholes equation ($\alpha = 1$) to the whole-line heat equation. -/
def bsToHeat (σ : ℝ) (U : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  U t (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t))

/-- Unfolding formula for `bsToHeat`. -/
theorem bsToHeat_def (σ : ℝ) (U : ℝ → ℝ → ℝ) (t y : ℝ) :
    bsToHeat σ U t y = U t (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) := by rfl

/-- Simp/grind unfolding formula for `bsToHeat`. -/
@[simp, grind =]
theorem bsToHeat_apply (σ : ℝ) (U : ℝ → ℝ → ℝ) (t y : ℝ) :
    bsToHeat σ U t y = U t (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) := by rfl

/-- Inverse log-drift substitution $U(t, x) = W(t, \ln x - \frac{1}{2}\sigma^2 t)$ recovering a
Black--Scholes solution on $(0, \infty)$ from a whole-line heat solution. -/
def heatToBS (σ : ℝ) (W : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  W t (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t)

/-- Unfolding formula for `heatToBS`. -/
theorem heatToBS_def (σ : ℝ) (W : ℝ → ℝ → ℝ) (t x : ℝ) :
    heatToBS σ W t x = W t (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t) := by rfl

/-- Simp/grind unfolding formula for `heatToBS`. -/
@[simp, grind =]
theorem heatToBS_apply (σ : ℝ) (W : ℝ → ℝ → ℝ) (t x : ℝ) :
    heatToBS σ W t x = W t (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t) := by rfl

/-- Evaluating `heatToBS` on `bsToHeat` along the exponential curve recovers `bsToHeat`. -/
theorem heatToBS_bsToHeat (σ : ℝ) (U : ℝ → ℝ → ℝ) (t y : ℝ) :
    heatToBS σ (bsToHeat σ U) t (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) = bsToHeat σ U t y := by
  simp [heatToBS, bsToHeat, Real.log_exp]

/-- For $x > 0$, `heatToBS σ (bsToHeat σ U) t x = U t x`. -/
theorem heatToBS_bsToHeat_of_pos (σ : ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    heatToBS σ (bsToHeat σ U) t x = U t x := by
  simp only [heatToBS, bsToHeat, sub_add_cancel, Real.exp_log hx]

/-- For all $t, y \in \mathbb{R}$, `bsToHeat σ (heatToBS σ W) t y = W t y`. -/
theorem bsToHeat_heatToBS (σ : ℝ) (W : ℝ → ℝ → ℝ) (t y : ℝ) :
    bsToHeat σ (heatToBS σ W) t y = W t y := by
  simp [bsToHeat, heatToBS, Real.log_exp]

private lemma hasDerivAt_uncurry_time {F : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {t dφ : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (t, φ t)) (hφ : HasDerivAt φ dφ t) :
    HasDerivAt (fun s ↦ F s (φ s))
      (deriv (fun s ↦ F s (φ t)) t + dφ * deriv (F t) (φ t)) t := by
  have hcomp : HasDerivAt (fun s ↦ F s (φ s))
      (fderiv ℝ (Function.uncurry F) (t, φ t) (1, dφ)) t := by
    simpa [Function.comp_def] using hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hφ)
  have hfst : deriv (fun s ↦ F s (φ t)) t = fderiv ℝ (Function.uncurry F) (t, φ t) (1, 0) := by
    simpa [Function.comp_def] using (hF.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (φ t)))).deriv
  have hsnd : deriv (F t) (φ t) = fderiv ℝ (Function.uncurry F) (t, φ t) (0, 1) := by
    simpa [Function.comp_def] using (hF.hasFDerivAt.comp_hasDerivAt (φ t)
      ((hasDerivAt_const (φ t) t).prodMk (hasDerivAt_id' (φ t)))).deriv
  have hsplit : (1, dφ) = ((1 : ℝ), (0 : ℝ)) + dφ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hsplit, map_add, map_smul, smul_eq_mul, hfst, hsnd]

private lemma hasDerivAt_bsToHeat_space {σ : ℝ} {U : ℝ → ℝ → ℝ} {t y : ℝ}
    (hdx : DifferentiableAt ℝ (U t) (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t))) :
    HasDerivAt (bsToHeat σ U t)
      (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t) *
        deriv (U t) (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t))) y := by
  rw [show bsToHeat σ U t = fun z ↦ U t (Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t)) from
    funext fun _ ↦ bsToHeat_apply ..]
  have hexp : HasDerivAt (fun z ↦ Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t))
      (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) y := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)).comp y ((hasDerivAt_id' y).add_const _)
  simpa [Function.comp_def, mul_comm] using hdx.hasDerivAt.comp y hexp

private lemma hasDerivAt_deriv_bsToHeat_space {σ : ℝ} {U : ℝ → ℝ → ℝ} {t y : ℝ}
    (hU : ∀ x > 0, DifferentiableAt ℝ (U t) x)
    (hdxx : DifferentiableAt ℝ (deriv (U t)) (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t))) :
    HasDerivAt (deriv (bsToHeat σ U t))
      (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t) *
          deriv (U t) (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) +
        Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t) ^ 2 *
          deriv (deriv (U t)) (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t))) y := by
  rw [show deriv (bsToHeat σ U t) = fun z ↦
      Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t) *
        deriv (U t) (Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t)) from
    funext fun z ↦ (hasDerivAt_bsToHeat_space (hU _ (Real.exp_pos _))).deriv]
  have hexp : HasDerivAt (fun z ↦ Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t))
      (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) y := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)).comp y ((hasDerivAt_id' y).add_const _)
  have hcomp : HasDerivAt
      (fun z ↦ deriv (U t) (Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t)))
      (deriv (deriv (U t)) (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) *
        Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) y :=
    HasDerivAt.comp (h₂ := deriv (U t)) y hdxx.hasDerivAt hexp
  refine (hexp.mul hcomp).congr_deriv ?_
  ring

private lemma hasDerivAt_heatToBS_space {σ : ℝ} {W : ℝ → ℝ → ℝ} {t x : ℝ} (hx : 0 < x)
    (hdy : DifferentiableAt ℝ (W t) (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t)) :
    HasDerivAt (heatToBS σ W t)
      (x⁻¹ * deriv (W t) (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t)) x := by
  rw [show heatToBS σ W t = fun z ↦ W t (Real.log z - (1 / 2 : ℝ) * σ ^ 2 * t) from
    funext fun _ ↦ heatToBS_apply ..]
  simpa [Function.comp_def, mul_comm] using
    hdy.hasDerivAt.comp x ((Real.hasDerivAt_log hx.ne').sub_const _)

private lemma hasDerivAt_deriv_heatToBS_space {σ : ℝ} {W : ℝ → ℝ → ℝ} {t x : ℝ} (hx : 0 < x)
    (hW : ∀ y : ℝ, DifferentiableAt ℝ (W t) y)
    (hdyy : DifferentiableAt ℝ (deriv (W t)) (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t)) :
    HasDerivAt (deriv (heatToBS σ W t))
      (-(x ^ 2)⁻¹ * deriv (W t) (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t) +
        (x ^ 2)⁻¹ * deriv (deriv (W t)) (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t)) x := by
  have heq : deriv (heatToBS σ W t) =ᶠ[𝓝 x] fun z ↦
      z⁻¹ * deriv (W t) (Real.log z - (1 / 2 : ℝ) * σ ^ 2 * t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦
      (hasDerivAt_heatToBS_space hz (hW _)).deriv
  have hcomp : HasDerivAt (fun z ↦ deriv (W t) (Real.log z - (1 / 2 : ℝ) * σ ^ 2 * t))
      (deriv (deriv (W t)) (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t) * x⁻¹) x := by
    simpa [Function.comp_def] using
      hdyy.hasDerivAt.comp x ((Real.hasDerivAt_log hx.ne').sub_const _)
  refine (((hasDerivAt_inv hx.ne').mul hcomp).congr_deriv ?_).congr_of_eventuallyEq heq
  have hxne : x ≠ 0 := hx.ne'; field_simp

/-- Under joint Fréchet differentiability on $I \times (0, \infty)$, `bsToHeat σ` establishes an
exact equivalence between `SolvesCEVPDEOn σ 1 I U` and
`SolvesHeatPDEOn ((1 / 2) * σ ^ 2) I (bsToHeat σ U)`. -/
theorem solvesCEVPDEOn_one_iff_solvesHeatPDEOn_bsToHeat {σ : ℝ} {I : Set ℝ} {U : ℝ → ℝ → ℝ}
    (hU : ∀ t ∈ I, ∀ x > 0, DifferentiableAt ℝ (Function.uncurry U) (t, x)) :
    SolvesCEVPDEOn σ 1 I U ↔ SolvesHeatPDEOn ((1 / 2 : ℝ) * σ ^ 2) I (bsToHeat σ U) := by
  rw [solvesCEVPDEOn_iff, solvesHeatPDEOn_iff]
  constructor
  · intro hsol t ht y
    set x := Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)
    obtain ⟨_, hdx, hdxx, hpde⟩ := hsol t ht x (Real.exp_pos _)
    have hφ : HasDerivAt (fun s ↦ Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * s))
        ((1 / 2 : ℝ) * σ ^ 2 * x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ y + (1 / 2 : ℝ) * σ ^ 2 * s) ((1 / 2 : ℝ) * σ ^ 2) t := by
        simpa using ((hasDerivAt_id' t).const_mul ((1 / 2 : ℝ) * σ ^ 2)).const_add y
      simpa [Function.comp_def, x, mul_comm] using (Real.hasDerivAt_exp _).comp t h1
    have hdt' := hasDerivAt_uncurry_time (hU t ht x (Real.exp_pos _)) hφ
    have hdx' := hasDerivAt_bsToHeat_space hdx
    have hdxx' := hasDerivAt_deriv_bsToHeat_space (fun z hz ↦ (hsol t ht z hz).2.1) hdxx
    refine ⟨hdt'.differentiableAt, hdx'.differentiableAt, hdxx'.differentiableAt, ?_⟩
    rw [show (fun s ↦ bsToHeat σ U s y) =
        fun s ↦ U s (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * s)) from rfl,
      hdt'.deriv, hdxx'.deriv, hpde, cevOp_def, show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  · intro hsol t ht x hx
    set y := Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t
    have hW_diff : DifferentiableAt ℝ (Function.uncurry (bsToHeat σ U)) (t, y) := by
      have hmap : DifferentiableAt ℝ
          (fun p : ℝ × ℝ ↦ (p.1, Real.exp (p.2 + (1 / 2 : ℝ) * σ ^ 2 * p.1))) (t, y) :=
        differentiableAt_fst.prodMk
          (DifferentiableAt.exp (differentiableAt_snd.add (differentiableAt_fst.const_mul _)))
      have heq_c : Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t) = x := by simp [y, Real.exp_log hx]
      rw [show Function.uncurry (bsToHeat σ U) = Function.uncurry U ∘
          fun p : ℝ × ℝ ↦ (p.1, Real.exp (p.2 + (1 / 2 : ℝ) * σ ^ 2 * p.1)) from
        funext fun _ ↦ bsToHeat_apply ..]
      exact (heq_c ▸ hU t ht x hx).comp (t, y) hmap
    have hEq_s : heatToBS σ (bsToHeat σ U) t =ᶠ[𝓝 x] U t :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦ heatToBS_bsToHeat_of_pos σ U t hz
    obtain ⟨_, hdy, hdyy, hpde⟩ := hsol t ht y
    have hψ : HasDerivAt (fun s ↦ Real.log x - (1 / 2 : ℝ) * σ ^ 2 * s)
        (-((1 / 2 : ℝ) * σ ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * σ ^ 2 * s) ((1 / 2 : ℝ) * σ ^ 2) t := by
        simpa using (hasDerivAt_id' t).const_mul ((1 / 2 : ℝ) * σ ^ 2)
      exact ((hasDerivAt_const t (Real.log x)).sub h1).congr_deriv (by ring)
    have hdt' := hasDerivAt_uncurry_time hW_diff hψ
    have hdx' := hasDerivAt_heatToBS_space hx hdy
    have hdxx' := hasDerivAt_deriv_heatToBS_space hx (fun z ↦ (hsol t ht z).2.1) hdyy
    refine ⟨hdt'.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      (heatToBS_bsToHeat_of_pos σ U s hx).symm),
      hdx'.differentiableAt.congr_of_eventuallyEq hEq_s.symm,
      hdxx'.differentiableAt.congr_of_eventuallyEq hEq_s.deriv.symm, ?_⟩
    rw [show (fun s ↦ U s x) = fun s ↦ heatToBS σ (bsToHeat σ U) s x from
        funext fun s ↦ (heatToBS_bsToHeat_of_pos σ U s hx).symm,
      show (fun s ↦ heatToBS σ (bsToHeat σ U) s x) =
        fun s ↦ bsToHeat σ U s (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * s) from rfl,
      hdt'.deriv, cevOp_def, ← hEq_s.deriv.deriv_eq, hdxx'.deriv, hpde,
      show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [y]; have hxne : x ≠ 0 := hx.ne'; field_simp; ring

/-- Under interior joint Fréchet differentiability, `bsToHeat σ` establishes an exact equivalence
between `IsCEVCauchySol σ 1 T Φ U` and
`IsHeatCauchySol ((1 / 2) * σ ^ 2) T (fun y ↦ Φ (Real.exp y)) (bsToHeat σ U)`. -/
theorem isCEVCauchySol_one_iff_isHeatCauchySol_bsToHeat {σ T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : ∀ t ∈ Set.Ioo 0 T, ∀ x > 0, DifferentiableAt ℝ (Function.uncurry U) (t, x)) :
    IsCEVCauchySol σ 1 T Φ U ↔
      IsHeatCauchySol ((1 / 2 : ℝ) * σ ^ 2) T (fun y ↦ Φ (Real.exp y)) (bsToHeat σ U) := by
  rw [isCEVCauchySol_iff, isHeatCauchySol_iff]
  constructor
  · rintro ⟨hcont, hpde, hinit⟩
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, Real.exp (p.2 + (1 / 2 : ℝ) * σ ^ 2 * p.1))) :=
      continuous_fst.prodMk (Real.continuous_exp.comp (continuous_snd.add
        (continuous_const.mul continuous_fst)))
    exact ⟨hcont.comp hmap.continuousOn fun ⟨t, _⟩ ht ↦ ⟨ht.1, Real.exp_pos _⟩,
      (solvesCEVPDEOn_one_iff_solvesHeatPDEOn_bsToHeat hU).mp hpde,
      fun y ↦ by simp [bsToHeat, hinit _ (Real.exp_pos _)]⟩
  · rintro ⟨hcont, hpde, hinit⟩
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, Real.log p.2 - (1 / 2 : ℝ) * σ ^ 2 * p.1))
        (Set.Icc 0 T ×ˢ Set.Ioi 0) :=
      continuousOn_fst.prodMk ((continuousOn_snd.log
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Ioi 0) ↦ hp.2.ne').sub
        (continuousOn_const.mul continuousOn_fst))
    exact ⟨(hcont.comp hmap fun ⟨_, _⟩ ht ↦ ⟨ht.1, mem_univ _⟩).congr
        fun ⟨t, x⟩ ⟨_, hx⟩ ↦ (heatToBS_bsToHeat_of_pos σ U t hx).symm,
      (solvesCEVPDEOn_one_iff_solvesHeatPDEOn_bsToHeat hU).mpr hpde,
      fun x hx ↦ by simpa [bsToHeat, Real.exp_log hx] using hinit (Real.log x)⟩

/-- Logarithmic Täcklind growth class on $[0, T] \times (0, \infty)$ for the Black--Scholes
equation ($\alpha = 1$). -/
def HasBSTacklindGrowthOn (U : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x > 0,
    |U t x| ≤ B * Real.exp (|Real.log x| * h |Real.log x|)

/-- Unfolding formula for `HasBSTacklindGrowthOn`. -/
theorem hasBSTacklindGrowthOn_def (U : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasBSTacklindGrowthOn U T h =
      (∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x > 0,
        |U t x| ≤ B * Real.exp (|Real.log x| * h |Real.log x|)) := by rfl

/-- Characterization of `HasBSTacklindGrowthOn`. -/
@[simp, grind =]
theorem hasBSTacklindGrowthOn_iff {U : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ} :
    HasBSTacklindGrowthOn U T h ↔
      ∃ B, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ∀ x > 0,
        |U t x| ≤ B * Real.exp (|Real.log x| * h |Real.log x|) := Iff.rfl

/-- Difference of two functions with Black--Scholes Täcklind growth lies in the same class. -/
theorem HasBSTacklindGrowthOn.sub {U V : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hU : HasBSTacklindGrowthOn U T h) (hV : HasBSTacklindGrowthOn V T h) :
    HasBSTacklindGrowthOn (fun t x ↦ U t x - V t x) T h := by
  obtain ⟨B₁, hB₁, h1⟩ := hU; obtain ⟨B₂, hB₂, h2⟩ := hV
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun t ht x hx ↦ ?_⟩
  rw [add_mul]
  exact (abs_sub (U t x) (V t x)).trans (add_le_add (h1 t ht x hx) (h2 t ht x hx))

private lemma isTacklindFunction_const_mul_comp_add {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {c : ℝ} (hc : 0 ≤ c) :
    IsTacklindFunction (fun r ↦ (1 + c) * h (r + c)) := by
  obtain ⟨hh_nonneg, hh_mono, hh_tend⟩ := isTacklindFunction_iff.mp hh
  have hnonneg : ∀ r, 0 ≤ r → 0 ≤ (1 + c) * h (r + c) := fun r hr ↦
    mul_nonneg (by positivity) (hh_nonneg _ (by linarith))
  have hmono : MonotoneOn (fun r ↦ (1 + c) * h (r + c)) (Set.Ici 0) := fun x hx y hy hxy ↦
    mul_le_mul_of_nonneg_left (hh_mono (show 0 ≤ x + c by linarith [Set.mem_Ici.mp hx])
      (show 0 ≤ y + c by linarith [Set.mem_Ici.mp hy]) (by linarith)) (by positivity)
  refine isTacklindFunction_of_tendsto_integral hnonneg hmono zero_le_one ?_
  set g : ℝ → ℝ := fun u ↦ (max (h u) 1)⁻¹
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    inv_anti₀ (by positivity : 0 < max (h x) 1) (max_le_max (hh_mono hx hy hxy) le_rfl)
  have ht_shift : Tendsto (fun R ↦ ∫ u in (1 + c)..(R + c), g u) atTop atTop := by
    have h1c_int : IntervalIntegrable g MeasureTheory.volume (1 + c) 1 :=
      (hg_anti.mono fun u hu ↦ by
        rw [uIcc_of_ge (by linarith : (1 : ℝ) ≤ 1 + c)] at hu
        exact zero_le_one.trans hu.1).intervalIntegrable
    refine tendsto_atTop.mpr fun M ↦ ?_
    have ht_comp :=
      (hh_tend.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).eventually_ge_atTop
        (M - ∫ u in (1 + c)..1, g u)
    filter_upwards [ht_comp, eventually_ge_atTop (1 : ℝ)] with R hRM hR
    dsimp only [Function.comp_def, id_eq] at hRM
    have hR'_int : IntervalIntegrable g MeasureTheory.volume 1 (R + c) :=
      (hg_anti.mono fun u hu ↦ by
        rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ R + c)] at hu
        exact zero_le_one.trans hu.1).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1c_int hR'_int
    change M ≤ ∫ u in (1 + c)..(R + c), g u; linarith
  refine tendsto_atTop_mono' atTop ?_
    (ht_shift.const_mul_atTop (inv_pos.mpr (by linarith : 0 < 1 + c)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hg_int : IntervalIntegrable g MeasureTheory.volume (1 + c) (R + c) :=
    (hg_anti.mono fun u hu ↦ by
      rw [uIcc_of_le (by linarith : 1 + c ≤ R + c)] at hu
      exact (by linarith : (0 : ℝ) ≤ 1 + c).trans hu.1).intervalIntegrable
  have hint_lhs : IntervalIntegrable (fun r ↦ (1 + c)⁻¹ * g (r + c)) MeasureTheory.volume 1 R := by
    have hcomp := hg_int.comp_add_right c
    rw [show 1 + c - c = 1 by ring, show R + c - c = R by ring] at hcomp
    exact hcomp.const_mul _
  have hanti_rhs : AntitoneOn (fun r ↦ (max ((1 + c) * h (r + c)) 1)⁻¹) (Set.Ici 0) :=
    fun x hx y hy hxy ↦ inv_anti₀ (by positivity : 0 < max ((1 + c) * h (x + c)) 1)
      (max_le_max (hmono hx hy hxy) le_rfl)
  have hint_rhs :
      IntervalIntegrable (fun r ↦ (max ((1 + c) * h (r + c)) 1)⁻¹) MeasureTheory.volume 1 R :=
    (hanti_rhs.mono fun r hr ↦ by
      rw [uIcc_of_le hR] at hr; exact zero_le_one.trans hr.1).intervalIntegrable
  have hmono_int : ∫ r in (1 : ℝ)..R, (1 + c)⁻¹ * g (r + c) ≤
      ∫ r in (1 : ℝ)..R, (max ((1 + c) * h (r + c)) 1)⁻¹ := by
    refine intervalIntegral.integral_mono_on hR hint_lhs hint_rhs fun r _ ↦ ?_
    have hmax_le : max ((1 + c) * h (r + c)) 1 ≤ (1 + c) * max (h (r + c)) 1 :=
      max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
        (by nlinarith [le_max_right (h (r + c)) 1])
    rw [← mul_inv]; exact inv_anti₀ (by positivity : 0 < max ((1 + c) * h (r + c)) 1) hmax_le
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right] at hmono_int

/-- Bridge theorem for Section 6: when $U, V$ are jointly $C^2$ in $(t, x)$ on
$(0, T) \times (0, \infty)$ and lie in `HasBSTacklindGrowthOn`, reducing via `bsToHeat σ` to
`ParabolicPDE.eq_of_hasTacklindGrowthOnReal` yields uniqueness on $[0, T] \times (0, \infty)$. -/
theorem bs_eq_of_hasBSTacklindGrowthOn_of_contDiff {σ T : ℝ} {Φ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    {h : ℝ → ℝ} (hσ : 0 < σ) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ 1 T Φ U) (hV : IsCEVCauchySol σ 1 T Φ V)
    (hUcd : ∀ t ∈ Set.Ioo 0 T, ∀ x > 0, ContDiffAt ℝ 2 (Function.uncurry U) (t, x))
    (hVcd : ∀ t ∈ Set.Ioo 0 T, ∀ x > 0, ContDiffAt ℝ 2 (Function.uncurry V) (t, x))
    (hUg : HasBSTacklindGrowthOn U T h) (hVg : HasBSTacklindGrowthOn V T h) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  rcases lt_or_ge T 0 with hT | hT
  · intro t ht; linarith [ht.1, ht.2]
  have hWU := isHeatCauchySol_iff.mp ((isCEVCauchySol_one_iff_isHeatCauchySol_bsToHeat
    fun t ht x hx ↦ (hUcd t ht x hx).differentiableAt (by norm_num)).mp hU)
  have hWV := isHeatCauchySol_iff.mp ((isCEVCauchySol_one_iff_isHeatCauchySol_bsToHeat
    fun t ht x hx ↦ (hVcd t ht x hx).differentiableAt (by norm_num)).mp hV)
  set c : ℝ := (1 / 2 : ℝ) * σ ^ 2 * T
  have hc : 0 ≤ c := by positivity
  set h₁ : ℝ → ℝ := fun r ↦ (1 + c) * h (r + c)
  have hh₁ : IsTacklindFunction h₁ := isTacklindFunction_const_mul_comp_add hh hc
  have hgrowth : ∀ {W : ℝ → ℝ → ℝ}, HasBSTacklindGrowthOn W T h →
      HasTacklindGrowthOnReal (bsToHeat σ W) T h₁ := by
    intro W ⟨B, hB, hWb⟩
    obtain ⟨hh_nonneg, hh_mono, _⟩ := isTacklindFunction_iff.mp hh
    refine hasTacklindGrowthOnReal_iff.mpr ⟨B * Real.exp ((1 + c) * h (1 + c)), by positivity, ?_⟩
    intro t ht y
    have hbd := hWb t ht (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) (Real.exp_pos _)
    simp only [bsToHeat_apply, Real.log_exp] at hbd ⊢
    have hsub_le : |(1 / 2 : ℝ) * σ ^ 2 * t| ≤ c := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have habs_le : |y + (1 / 2 : ℝ) * σ ^ 2 * t| ≤ |y| + c :=
      (abs_add_le _ _).trans (add_le_add le_rfl hsub_le)
    have hmon : |y + (1 / 2 : ℝ) * σ ^ 2 * t| * h |y + (1 / 2 : ℝ) * σ ^ 2 * t| ≤
        (|y| + c) * h (|y| + c) :=
      mul_le_mul habs_le
        (hh_mono (abs_nonneg _) (add_nonneg (abs_nonneg y) hc) habs_le)
        (hh_nonneg _ (abs_nonneg _)) (add_nonneg (abs_nonneg y) hc)
    have hexp_le : (|y| + c) * h (|y| + c) ≤ (1 + c) * h (1 + c) + |y| * h₁ |y| := by
      rcases le_or_gt 1 |y| with hy | hy
      · have hc_le : c ≤ c * |y| := le_mul_of_one_le_right hc hy
        have h1 : (|y| + c) * h (|y| + c) ≤ |y| * h₁ |y| := by
          dsimp only [h₁]; nlinarith [hh_nonneg (|y| + c) (add_nonneg (abs_nonneg y) hc)]
        linarith [mul_nonneg (add_nonneg zero_le_one hc)
          (hh_nonneg (1 + c) (add_nonneg zero_le_one hc))]
      · have h2 : (|y| + c) * h (|y| + c) ≤ (1 + c) * h (1 + c) :=
          mul_le_mul (by linarith)
            (hh_mono (add_nonneg (abs_nonneg y) hc) (add_nonneg zero_le_one hc) (by linarith))
            (hh_nonneg _ (add_nonneg (abs_nonneg y) hc)) (add_nonneg zero_le_one hc)
        linarith [mul_nonneg (abs_nonneg y) ((isTacklindFunction_iff.mp hh₁).1 |y| (abs_nonneg y))]
    calc |W t (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t))|
        ≤ B * Real.exp ((|y| + c) * h (|y| + c)) :=
          hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmon) hB)
      _ ≤ B * Real.exp ((1 + c) * h (1 + c) + |y| * h₁ |y|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hB
      _ = B * Real.exp ((1 + c) * h (1 + c)) * Real.exp (|y| * h₁ |y|) := by
          rw [Real.exp_add, mul_assoc]
  have hcd_heat : ∀ {W : ℝ → ℝ → ℝ},
      (∀ t ∈ Set.Ioo 0 T, ∀ x > 0, ContDiffAt ℝ 2 (Function.uncurry W) (t, x)) →
      ∀ ⦃t⦄, t ∈ Set.Ioo 0 T → ∀ y : ℝ, ContDiffAt ℝ 2 (bsToHeat σ W t) y := by
    intro W hWcd t ht y
    have hcomp : ContDiffAt ℝ 2
        ((Function.uncurry W) ∘ (fun z ↦ (t, Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t)))) y :=
      (hWcd t ht (Real.exp (y + (1 / 2 : ℝ) * σ ^ 2 * t)) (Real.exp_pos _)).comp y
        ((contDiff_const (c := t)).prodMk (ContDiff.exp (contDiff_id.add
          (contDiff_const (c := (1 / 2 : ℝ) * σ ^ 2 * t))))).contDiffAt
    have heq : bsToHeat σ W t =
        (Function.uncurry W) ∘ (fun z ↦ (t, Real.exp (z + (1 / 2 : ℝ) * σ ^ 2 * t))) :=
      funext fun _ ↦ bsToHeat_apply ..
    rwa [heq]
  have hWU_pde := solvesHeatPDEOn_iff.mp hWU.2.1
  have hWV_pde := solvesHeatPDEOn_iff.mp hWV.2.1
  have heq_heat := eq_of_hasTacklindGrowthOnReal (by positivity : 0 < (1 / 2 : ℝ) * σ ^ 2) hh₁
    hWU.1 hWV.1 (hcd_heat hUcd) (hcd_heat hVcd)
    (fun t ht y ↦ (hWU_pde t ht y).1) (fun t ht y ↦ (hWV_pde t ht y).1)
    (fun t ht y ↦ (hWU_pde t ht y).2.2.2) (fun t ht y ↦ (hWV_pde t ht y).2.2.2)
    (hgrowth hUg) (hgrowth hVg) (fun y ↦ by rw [hWU.2.2 y, hWV.2.2 y])
  intro t ht x hx
  have hres := heq_heat ht (Real.log x - (1 / 2 : ℝ) * σ ^ 2 * t)
  rwa [bsToHeat_apply, bsToHeat_apply, sub_add_cancel, Real.exp_log hx] at hres

/-! ### 3. Direct Black--Scholes Täcklind Uniqueness and Call Payoff Membership -/

private def bsCoshBarrier (σ lam s x : ℝ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) * Real.cosh (lam * Real.log x)

private lemma hasDerivAt_bsCoshBarrier_time (σ lam s x : ℝ) :
    HasDerivAt (fun τ ↦ bsCoshBarrier σ lam τ x)
      ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * bsCoshBarrier σ lam s x) s :=
  (((Real.hasDerivAt_exp _).comp s (by
    simpa using (hasDerivAt_id' s).const_mul ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam)))).mul_const
    _).congr_deriv (by simp only [bsCoshBarrier]; ring)

private lemma hasDerivAt_bsCoshBarrier_space {σ lam s x : ℝ} (hx : 0 < x) :
    HasDerivAt (bsCoshBarrier σ lam s)
      (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) *
        (lam * Real.sinh (lam * Real.log x) * x⁻¹)) x :=
  (((Real.hasDerivAt_cosh _).comp x
    ((Real.hasDerivAt_log hx.ne').const_mul lam)).const_mul _).congr_deriv (by ring)

private lemma hasDerivAt_deriv_bsCoshBarrier_space {σ lam s x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (bsCoshBarrier σ lam s))
      (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) *
        (lam ^ 2 * Real.cosh (lam * Real.log x) - lam * Real.sinh (lam * Real.log x)) *
        (x ^ 2)⁻¹) x := by
  set E : ℝ := Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s)
  have heq : deriv (bsCoshBarrier σ lam s) =ᶠ[𝓝 x]
      fun y ↦ E * lam * (Real.sinh (lam * Real.log y) * y⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      rw [(hasDerivAt_bsCoshBarrier_space hy).deriv]; ring
  have hsinh : HasDerivAt (fun y ↦ Real.sinh (lam * Real.log y))
      (Real.cosh (lam * Real.log x) * (lam * x⁻¹)) x :=
    (Real.hasDerivAt_sinh _).comp x ((Real.hasDerivAt_log hx.ne').const_mul lam)
  refine (((hsinh.mul (hasDerivAt_inv hx.ne')).const_mul (E * lam)).congr_deriv
    ?_).congr_of_eventuallyEq heq
  have hxne : x ≠ 0 := hx.ne'; field_simp; ring

private lemma bsCoshBarrier_pde_le {σ lam s x : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x) :
    (1 / 2 : ℝ) * σ ^ 2 * x ^ (2 * (1 : ℝ)) * deriv (deriv (bsCoshBarrier σ lam s)) x ≤
      deriv (fun τ ↦ bsCoshBarrier σ lam τ x) s := by
  rw [(hasDerivAt_bsCoshBarrier_time σ lam s x).deriv,
    (hasDerivAt_deriv_bsCoshBarrier_space hx).deriv,
    show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hxne : x ≠ 0 := hx.ne'
  have hsum_nn : 0 ≤ Real.cosh (lam * Real.log x) + Real.sinh (lam * Real.log x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; linarith [Real.exp_pos (lam * Real.log x)]
  have hdiff_nn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 *
      Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) *
      (lam * (Real.cosh (lam * Real.log x) + Real.sinh (lam * Real.log x))) := by positivity
  have hid : (1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * bsCoshBarrier σ lam s x -
      (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 *
        (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) *
          (lam ^ 2 * Real.cosh (lam * Real.log x) - lam * Real.sinh (lam * Real.log x)) *
          (x ^ 2)⁻¹) =
      (1 / 2 : ℝ) * σ ^ 2 * Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) *
        (lam * (Real.cosh (lam * Real.log x) + Real.sinh (lam * Real.log x))) := by
    simp only [bsCoshBarrier]; field_simp; ring
  linarith

private lemma bs_abs_le_step {σ T : ℝ} {w : ℝ → ℝ → ℝ} {t₀ Δs R B M₀ lam : ℝ}
    (hR : 0 < R) (hΔs : 0 < Δs) (hB : 0 ≤ B) (hlam : 1 ≤ lam) (ht₀ : 0 ≤ t₀) (ht₀_lt : t₀ + Δs < T)
    (hw : IsCEVCauchySol σ 1 T (fun _ ↦ 0) w)
    (hinit : ∀ x ∈ Set.Icc (Real.exp (-(2 * R))) (Real.exp (2 * R)), |w t₀ x| ≤ M₀)
    (hlat : ∀ s ∈ Set.Icc 0 Δs, ∀ x ∈ ({Real.exp (-(2 * R)), Real.exp (2 * R)} : Set ℝ),
      |w (t₀ + s) x| ≤ B * Real.exp ((1 / 4 : ℝ) * lam * (2 * R)))
    (hstep : σ ^ 2 * lam ^ 2 * Δs ≤ (1 / 16 : ℝ) * lam * (2 * R)) :
    ∀ s ∈ Set.Icc 0 Δs, ∀ x ∈ Set.Icc (Real.exp (-R)) (Real.exp R),
      |w (t₀ + s) x| ≤ M₀ + 2 * B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * R)) := by
  obtain ⟨hw_cont_base, hw_pde, _⟩ := isCEVCauchySol_iff.mp hw
  set r' : ℝ := 2 * R
  set C : ℝ := 2 * B * Real.exp (-(3 / 4 : ℝ) * lam * r')
  have hC : 0 ≤ C := by positivity
  have hbdry : ∀ s ∈ Set.Icc 0 Δs, ∀ z : ℝ, z = Real.exp (-r') ∨ z = Real.exp r' →
      |w (t₀ + s) z| ≤ C * bsCoshBarrier σ lam s z + M₀ := fun s hs z hz ↦ by
    have hcb : (1 / 2 : ℝ) * Real.exp (lam * r') ≤ bsCoshBarrier σ lam s z := by
      have he1 : 1 ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) :=
        Real.one_le_exp (mul_nonneg (by positivity) hs.1)
      have hcosh_z : Real.cosh (lam * Real.log z) = Real.cosh (lam * r') := by
        rcases hz with rfl | rfl <;> simp [Real.log_exp]
      have hcosh : (1 / 2 : ℝ) * Real.exp (lam * r') ≤ Real.cosh (lam * r') := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(lam * r'))]
      rw [bsCoshBarrier, hcosh_z]
      exact hcosh.trans (le_mul_of_one_le_left (Real.cosh_pos _).le he1)
    have hCcb : B * Real.exp ((1 / 4 : ℝ) * lam * r') ≤ C * bsCoshBarrier σ lam s z := by
      have hid : B * Real.exp ((1 / 4 : ℝ) * lam * r') =
          C * ((1 / 2 : ℝ) * Real.exp (lam * r')) := by
        simp only [C]
        rw [show 2 * B * Real.exp (-(3 / 4 : ℝ) * lam * r') * ((1 / 2 : ℝ) * Real.exp (lam * r')) =
            B * (Real.exp (-(3 / 4 : ℝ) * lam * r') * Real.exp (lam * r')) by ring, ← Real.exp_add]
        ring_nf
      exact hid ▸ mul_le_mul_of_nonneg_left hcb hC
    have hM₀ : 0 ≤ M₀ := (abs_nonneg (w t₀ 1)).trans (hinit 1
      ⟨by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith),
       by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)⟩)
    linarith [hlat s hs z (by rcases hz with rfl | rfl <;> simp)]
  have hside := cev_abs_le_barrier (w := w) (B_bar := bsCoshBarrier σ lam)
    hΔs (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_pos (-r')).le hC ht₀ ht₀_lt
    (hw_cont_base.mono (prod_mono le_rfl fun _ hx ↦ (Real.exp_pos (-r')).trans_le hx.1)) hw_pde
    (ContinuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
      (Real.continuous_cosh.continuousOn.comp (continuousOn_const.mul (continuousOn_snd.log
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 Δs ×ˢ Set.Icc (Real.exp (-r')) (Real.exp r')) ↦
          ((Real.exp_pos (-r')).trans_le hp.2.1).ne')) (mapsTo_univ _ _)))
    (fun s _ x _ ↦ (hasDerivAt_bsCoshBarrier_time σ lam s x).differentiableAt)
    (fun s _ x hx ↦
      (hasDerivAt_bsCoshBarrier_space ((Real.exp_pos (-r')).trans hx.1)).differentiableAt)
    (fun s _ x hx ↦
      (hasDerivAt_deriv_bsCoshBarrier_space ((Real.exp_pos (-r')).trans hx.1)).differentiableAt)
    (fun _ _ x hx ↦ bsCoshBarrier_pde_le (by linarith) ((Real.exp_pos (-r')).trans hx.1))
    hinit (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
    (fun s hs ↦ hbdry s hs _ (Or.inl rfl)) (fun s hs ↦ hbdry s hs _ (Or.inr rfl))
  intro s hs x hx
  have hx' : x ∈ Set.Icc (Real.exp (-r')) (Real.exp r') :=
    ⟨(Real.exp_le_exp.mpr (by linarith)).trans hx.1, hx.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have habs_log : |Real.log x| ≤ R := abs_le.mpr
    ⟨by rw [← Real.log_exp (-R)]; exact Real.log_le_log (Real.exp_pos _) hx.1,
      by rw [← Real.log_exp R]; exact Real.log_le_log ((Real.exp_pos (-R)).trans_le hx.1) hx.2⟩
  have hcosh_le : Real.cosh (lam * Real.log x) ≤ Real.exp (lam * R) := by
    rw [← Real.cosh_abs, Real.cosh_eq, abs_mul, abs_of_nonneg (by linarith)]
    have h1 : Real.exp (lam * |Real.log x|) ≤ Real.exp (lam * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs_log (by linarith : 0 ≤ lam))
    have h2 : Real.exp (-(lam * |Real.log x|)) ≤ Real.exp (lam * |Real.log x|) :=
      Real.exp_le_exp.mpr
        (by linarith [mul_nonneg (by linarith : 0 ≤ lam) (abs_nonneg (Real.log x))])
    linarith
  have hexp_t : (1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s ≤ (1 / 16 : ℝ) * lam * r' := by
    have hlam2 : lam ^ 2 + lam ≤ 2 * lam ^ 2 := by nlinarith
    calc (1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s
        ≤ (1 / 2 : ℝ) * σ ^ 2 * (2 * lam ^ 2) * Δs :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam2 (by positivity)) hs.2 hs.1 (by positivity)
      _ = σ ^ 2 * lam ^ 2 * Δs := by ring
      _ ≤ (1 / 16 : ℝ) * lam * r' := hstep
  have hCcb : C * bsCoshBarrier σ lam s x ≤ 2 * B * Real.exp (-(3 / 16 : ℝ) * lam * r') := by
    rw [bsCoshBarrier]
    calc C * (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * (lam ^ 2 + lam) * s) * Real.cosh (lam * Real.log x))
        ≤ C * (Real.exp ((1 / 16 : ℝ) * lam * r') * Real.exp (lam * R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hexp_t) hcosh_le
            (Real.cosh_pos _).le (Real.exp_pos _).le) hC
      _ = 2 * B * Real.exp (-(3 / 16 : ℝ) * lam * r') := by
          simp only [C, r', mul_assoc, ← Real.exp_add]; ring_nf
  linarith [hside s hs x hx']

/-- Direct Black--Scholes Täcklind uniqueness theorem (`u = 0` form): any classical Cauchy
solution of the Black--Scholes equation ($\alpha = 1$) satisfying `HasBSTacklindGrowthOn` with a
Täcklind function `h` and zero initial data vanishes identically on $[0, T] \times (0, \infty)$. -/
theorem bs_eq_zero_of_hasBSTacklindGrowthOn {σ T : ℝ} {w : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hh : IsTacklindFunction h) (hw : IsCEVCauchySol σ 1 T (fun _ ↦ 0) w)
    (hgrowth : HasBSTacklindGrowthOn w T h) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, w t x = 0 := by
  have hlt : ∀ t ∈ Set.Ico 0 T, ∀ x > 0, w t x = 0 := by
    intro t₀ ht₀ x hx
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · exact (isCEVCauchySol_iff.mp hw).2.2 x hx
    obtain ⟨B, hB, hwb⟩ := hgrowth
    refine tacklind_iter_abs_le_zero (I := fun r ↦ Set.Icc (Real.exp (-r)) (Real.exp r))
      hh ht₀_pos le_rfl (by positivity : 0 < 1 / (32 * σ ^ 2)) (by norm_num : (0 : ℝ) < 3 / 2) hB
      (fun _ _ hr ↦ Set.Icc_subset_Icc
        (Real.exp_le_exp.mpr (neg_le_neg hr)) (Real.exp_le_exp.mpr hr))
      (fun _ _ y hy ↦ (isCEVCauchySol_iff.mp hw).2.2 y ((Real.exp_pos _).trans_le hy.1))
      ⟨max 1 |Real.log x|, le_max_left _ _, by
        have hle := abs_le.mp (le_max_right (1 : ℝ) |Real.log x|)
        exact ⟨(Real.exp_le_exp.mpr hle.1).trans (Real.exp_log hx).le,
          (Real.exp_log hx).symm.le.trans (Real.exp_le_exp.mpr hle.2)⟩⟩
      (fun r M₀ t_k δ hr _ ht_k hδ_pos hδ_le htk_le hinit y hy ↦ by
        set lam : ℝ := 4 * max (h (2 * r)) 1
        have hM_ge : 1 ≤ max (h (2 * r)) 1 := le_max_right _ _
        have hstep_ineq : σ ^ 2 * lam ^ 2 * δ ≤ (1 / 16 : ℝ) * lam * (2 * r) := by
          calc σ ^ 2 * lam ^ 2 * δ
              ≤ σ ^ 2 * lam ^ 2 * (1 / (32 * σ ^ 2) * (r / max (h (2 * r)) 1)) :=
                mul_le_mul_of_nonneg_left hδ_le (by positivity)
            _ = (1 / 16 : ℝ) * lam * (2 * r) := by
                simp only [lam]; field_simp [hσ.ne', (zero_lt_one.trans_le hM_ge).ne']; ring
        have hlat : ∀ s ∈ Set.Icc 0 δ,
            ∀ z ∈ ({Real.exp (-(2 * r)), Real.exp (2 * r)} : Set ℝ),
              |w (t_k + s) z| ≤ B * Real.exp ((1 / 4 : ℝ) * lam * (2 * r)) := fun s hs z hz ↦ by
          have hs_mem : t_k + s ∈ Set.Icc 0 T :=
            ⟨by linarith [hs.1], (by linarith [hs.2] : t_k + s ≤ t₀).trans ht₀.2.le⟩
          have hz_pos : 0 < z := by rcases hz with rfl | rfl <;> exact Real.exp_pos _
          have hlog_eq : |Real.log z| = 2 * r := by
            rcases hz with rfl | rfl <;>
              simp [Real.log_exp, abs_of_nonneg (by linarith : 0 ≤ 2 * r)]
          have harg_le : |Real.log z| * h |Real.log z| ≤ (1 / 4 : ℝ) * lam * (2 * r) := by
            rw [hlog_eq, mul_comm ((1 / 4 : ℝ) * lam) (2 * r),
              show (1 / 4 : ℝ) * lam = max (h (2 * r)) 1 by simp only [lam]; ring]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          exact (hwb _ hs_mem z hz_pos).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) hB)
        have hres := bs_abs_le_step (zero_lt_one.trans_le hr) hδ_pos hB (by linarith : 1 ≤ lam)
          ht_k (htk_le.trans_lt ht₀.2) hw hinit hlat hstep_ineq δ ⟨hδ_pos.le, le_rfl⟩ y hy
        have hexp_b : -(3 / 16 : ℝ) * lam * (2 * r) ≤ -(3 / 2 : ℝ) * r := by
          have : 4 ≤ lam := by simp only [lam]; linarith
          nlinarith
        exact hres.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_b)
          (by positivity : 0 ≤ 2 * B))))
  intro t ht x hx
  rcases ht.2.lt_or_eq with ht_lt | rfl
  · exact hlt t ⟨ht.1, ht_lt⟩ x hx
  · rcases ht.1.eq_or_lt with h0 | hT
    · rw [← h0]; exact (isCEVCauchySol_iff.mp hw).2.2 x hx
    have hcw : ContinuousWithinAt (fun s ↦ w s x) (Set.Ico 0 t) t :=
      (((isCEVCauchySol_iff.mp hw).1.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, hx⟩) t ht).mono Ico_subset_Icc_self
    have hle0 : w t x ≤ 0 := hcw.closure_le (by rw [closure_Ico hT.ne]; exact ht)
      continuousWithinAt_const fun s hs ↦ (hlt s hs x hx).le
    have hge0 : 0 ≤ w t x := (continuousWithinAt_const (x := t) (s := Set.Ico 0 t)
      (b := (0 : ℝ))).closure_le (by rw [closure_Ico hT.ne]; exact ht) hcw
      fun s hs ↦ (hlt s hs x hx).ge
    linarith

/-- Direct Black--Scholes Täcklind uniqueness theorem: two classical Cauchy solutions
`IsCEVCauchySol σ 1 T Φ` satisfying `HasBSTacklindGrowthOn · T h` with a Täcklind function `h`
coincide everywhere on $[0, T] \times (0, \infty)$. -/
theorem bs_eq_of_hasBSTacklindGrowthOn {σ T : ℝ} {Φ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ 1 T Φ U) (hV : IsCEVCauchySol σ 1 T Φ V)
    (hUg : HasBSTacklindGrowthOn U T h) (hVg : HasBSTacklindGrowthOn V T h) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  have hdiff : IsCEVCauchySol σ 1 T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
    simpa only [sub_self] using hU.sub hV
  exact fun t ht x hx ↦ sub_eq_zero.mp (bs_eq_zero_of_hasBSTacklindGrowthOn hσ hh hdiff
    (hUg.sub hVg) t ht x hx)

/-- The European call option payoff $\Phi(x) = \max(0, x - K)$ ($K \ge 0$) belongs to the
Black--Scholes Täcklind growth class with constant Täcklind function $h(r) = 1$. -/
theorem callPayoff_mem_bsTacklind {K : ℝ} (hK : 0 ≤ K) (T : ℝ) :
    HasBSTacklindGrowthOn (fun _ x ↦ callPayoff K x) T (fun _ ↦ (1 : ℝ)) := by
  refine ⟨1, zero_le_one, fun _ _ x hx ↦ ?_⟩
  rw [one_mul, mul_one]
  calc |callPayoff K x| ≤ x := abs_callPayoff_le_self hK hx.le
    _ = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp |Real.log x| := Real.exp_le_exp.mpr (le_abs_self _)

/-! ### 4. The Black--Scholes Call Option Formula and Inherited Boundary Limits -/

/-- Exact Black--Scholes European call option valuation formula at zero risk-free rate, expressed
via the standard Gaussian upper tail `ProbabilityTheory.gaussianQ`. -/
def bsCallFormula (σ K t x : ℝ) : ℝ :=
  if 0 < t then
    let d1 := (Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)
    let d2 := d1 - σ * Real.sqrt t
    x * (1 - gaussianQ d1) - K * (1 - gaussianQ d2)
  else callPayoff K x

/-- Evaluation of `bsCallFormula` for strictly positive remaining time $t > 0$. -/
theorem bsCallFormula_of_pos {σ K t x : ℝ} (ht : 0 < t) :
    bsCallFormula σ K t x =
      let d1 := (Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)
      let d2 := d1 - σ * Real.sqrt t
      x * (1 - gaussianQ d1) - K * (1 - gaussianQ d2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `bsCallFormula` for nonpositive remaining time $t \le 0$. -/
theorem bsCallFormula_of_nonpos {σ K t x : ℝ} (ht : t ≤ 0) :
    bsCallFormula σ K t x = callPayoff K x :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht (not_le.mpr h)

/-- At $t = 0$, `bsCallFormula` reduces to `callPayoff K x`. -/
@[simp]
theorem bsCallFormula_zero (σ K x : ℝ) : bsCallFormula σ K 0 x = callPayoff K x :=
  bsCallFormula_of_nonpos le_rfl

private lemma bsCall_pdf_balance {σ K t x : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : 0 < t) (hx : 0 < x) :
    x * gaussianPDFReal 0 1
        ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)) =
      K * gaussianPDFReal 0 1
        ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t) - σ * Real.sqrt t) := by
  set s : ℝ := σ * Real.sqrt t
  set d1 : ℝ := (Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / s
  set d2 : ℝ := d1 - s
  have hs_ne : s ≠ 0 := mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr ht).ne'
  have hs_sq : s ^ 2 = σ ^ 2 * t := by simp only [s, mul_pow, Real.sq_sqrt ht.le]
  have hexp_eq : -d2 ^ 2 / 2 = -d1 ^ 2 / 2 + Real.log (x / K) := by
    have hd12 : d1 ^ 2 - d2 ^ 2 = 2 * Real.log (x / K) := by
      calc d1 ^ 2 - d2 ^ 2 = s * (2 * d1 - s) := by simp only [d2]; ring
        _ = s * (2 * (Real.log (x / K) + (1 / 2 : ℝ) * s ^ 2) / s - s) := by
            simp only [d1, hs_sq]; ring
        _ = 2 * Real.log (x / K) := by field_simp; ring
    linarith
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  change x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(d1 ^ 2 / 2))) =
    K * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(d2 ^ 2 / 2)))
  rw [show -(d2 ^ 2 / 2) = -d2 ^ 2 / 2 by ring, hexp_eq, show -(d1 ^ 2 / 2) = -d1 ^ 2 / 2 by ring,
    Real.exp_add, Real.exp_log (div_pos hx hK)]
  field_simp [hK.ne']

private lemma hasDerivAt_bsD1_space {σ K t x : ℝ} (_hσ : 0 < σ) (hK : 0 < K) (_ht : 0 < t)
    (hx : 0 < x) :
    HasDerivAt (fun y ↦ (Real.log (y / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t))
      ((x * (σ * Real.sqrt t))⁻¹) x := by
  have hlog : HasDerivAt (fun y ↦ Real.log (y / K)) x⁻¹ x := by
    refine ((Real.hasDerivAt_log (div_pos hx hK).ne').comp x
      ((hasDerivAt_id' x).div_const K)).congr_deriv ?_
    have hxne : x ≠ 0 := hx.ne'; have hKne : K ≠ 0 := hK.ne'; field_simp
  simpa only [div_eq_mul_inv, mul_inv] using
    ((hlog.add_const _).mul_const (σ * Real.sqrt t)⁻¹).congr_deriv (by ring)

private lemma hasDerivAt_bsCallFormula_space {σ K t x : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (bsCallFormula σ K t)
      (1 - gaussianQ ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t))) x := by
  let d1 : ℝ → ℝ := fun y ↦ (Real.log (y / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)
  let d2 : ℝ → ℝ := fun y ↦ d1 y - σ * Real.sqrt t
  have hd1 := hasDerivAt_bsD1_space (σ := σ) (K := K) (t := t) hσ hK ht hx
  have hQ1 : HasDerivAt (fun y ↦ 1 - gaussianQ (d1 y))
      (gaussianPDFReal 0 1 (d1 x) * (x * (σ * Real.sqrt t))⁻¹) x := by
    simpa [Function.comp_def] using ((hasDerivAt_gaussianQ (d1 x)).comp x hd1).const_sub 1
  have hQ2 : HasDerivAt (fun y ↦ 1 - gaussianQ (d2 y))
      (gaussianPDFReal 0 1 (d2 x) * (x * (σ * Real.sqrt t))⁻¹) x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_gaussianQ (d2 x)).comp x (hd1.sub_const _)).const_sub 1
  rw [show bsCallFormula σ K t =
      fun y ↦ y * (1 - gaussianQ (d1 y)) - K * (1 - gaussianQ (d2 y)) from
    funext fun _ ↦ bsCallFormula_of_pos ht]
  refine (((hasDerivAt_id' x).mul hQ1).sub (hQ2.const_mul K)).congr_deriv ?_
  have hbal := bsCall_pdf_balance hσ hK ht hx
  change _ = 1 - gaussianQ (d1 x)
  linear_combination (x * (σ * Real.sqrt t))⁻¹ * hbal

private lemma hasDerivAt_deriv_bsCallFormula_space {σ K t x : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (deriv (bsCallFormula σ K t))
      (gaussianPDFReal 0 1 ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)) /
        (x * σ * Real.sqrt t)) x := by
  let d1 : ℝ → ℝ := fun y ↦ (Real.log (y / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)
  have heq : deriv (bsCallFormula σ K t) =ᶠ[𝓝 x] fun y ↦ 1 - gaussianQ (d1 y) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
      (hasDerivAt_bsCallFormula_space hσ hK ht hy).deriv
  have hQ1 : HasDerivAt (fun y ↦ 1 - gaussianQ (d1 y))
      (gaussianPDFReal 0 1 (d1 x) * (x * (σ * Real.sqrt t))⁻¹) x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_gaussianQ (d1 x)).comp x (hasDerivAt_bsD1_space hσ hK ht hx)).const_sub 1
  refine (hQ1.congr_deriv ?_).congr_of_eventuallyEq heq
  simp only [d1, div_eq_mul_inv, mul_assoc]

private lemma hasDerivAt_bsCallFormula_time {σ K t x : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun τ ↦ bsCallFormula σ K τ x)
      ((1 / 2 : ℝ) * σ * x / Real.sqrt t * gaussianPDFReal 0 1
        ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t))) t := by
  let s : ℝ → ℝ := fun τ ↦ σ * Real.sqrt τ
  let d1 : ℝ → ℝ := fun τ ↦ (Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * τ) / s τ
  let d2 : ℝ → ℝ := fun τ ↦ d1 τ - s τ
  have hs_d : HasDerivAt s (σ / (2 * Real.sqrt t)) t :=
    ((Real.hasDerivAt_sqrt ht.ne').const_mul σ).congr_deriv (by ring)
  have hd1_diff : DifferentiableAt ℝ d1 t :=
    ((differentiableAt_const _).add (differentiableAt_id.const_mul _)).div hs_d.differentiableAt
      (mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr ht).ne')
  have hQ1 : HasDerivAt (fun τ ↦ 1 - gaussianQ (d1 τ))
      (gaussianPDFReal 0 1 (d1 t) * deriv d1 t) t := by
    simpa [Function.comp_def] using
      ((hasDerivAt_gaussianQ (d1 t)).comp t hd1_diff.hasDerivAt).const_sub 1
  have hQ2 : HasDerivAt (fun τ ↦ 1 - gaussianQ (d2 τ))
      (gaussianPDFReal 0 1 (d2 t) * (deriv d1 t - σ / (2 * Real.sqrt t))) t := by
    simpa [Function.comp_def] using
      ((hasDerivAt_gaussianQ (d2 t)).comp t (hd1_diff.hasDerivAt.sub hs_d)).const_sub 1
  have hev : (fun τ ↦ bsCallFormula σ K τ x) =ᶠ[𝓝 t]
      fun τ ↦ x * (1 - gaussianQ (d1 τ)) - K * (1 - gaussianQ (d2 τ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hτ ↦ bsCallFormula_of_pos hτ
  refine (((hQ1.const_mul x).sub (hQ2.const_mul K)).congr_deriv ?_).congr_of_eventuallyEq hev
  have hbal := bsCall_pdf_balance hσ hK ht hx
  change x * (gaussianPDFReal 0 1 (d1 t) * deriv d1 t) -
      K * (gaussianPDFReal 0 1 (d2 t) * (deriv d1 t - σ / (2 * Real.sqrt t))) =
      1 / 2 * σ * x / Real.sqrt t * gaussianPDFReal 0 1 (d1 t)
  linear_combination (deriv d1 t - σ / (2 * Real.sqrt t)) * hbal

private lemma continuousOn_bsCallFormula_Ici_Ioi {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) :
    ContinuousOn (Function.uncurry (bsCallFormula σ K)) (Set.Ici 0 ×ˢ Set.Ioi 0) := by
  let expr : ℝ × ℝ → ℝ := fun p ↦
    p.2 * (1 - gaussianQ ((Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1))) -
      K * (1 - gaussianQ ((Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) /
        (σ * Real.sqrt p.1) - σ * Real.sqrt p.1))
  intro ⟨t, x⟩ ⟨ht, hx⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hbot : ContinuousWithinAt (Function.uncurry (bsCallFormula σ K))
        ({(0 : ℝ)} ×ˢ Set.Ioi 0) (0, x) :=
      ((continuous_callPayoff K).comp continuous_snd).continuousAt.continuousWithinAt.congr
        (fun p hp ↦ by
          dsimp only [Function.comp_def, Function.uncurry]
          rw [Set.mem_singleton_iff.mp hp.1]
          exact bsCallFormula_zero σ K p.2)
        (by simp)
    have htop : ContinuousWithinAt (Function.uncurry (bsCallFormula σ K))
        (Set.Ioi 0 ×ˢ Set.Ioi 0) (0, x) := by
      rw [ContinuousWithinAt]; dsimp only [Function.uncurry]; rw [bsCallFormula_zero]
      refine Tendsto.congr' (eventually_nhdsWithin_of_forall
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ (bsCallFormula_of_pos hp.1).symm) ?_
      have hden_gt : Tendsto (fun p : ℝ × ℝ ↦ σ * Real.sqrt p.1)
          (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : ContinuousAt (fun p : ℝ × ℝ ↦ σ * Real.sqrt p.1) (0, x) :=
            continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp continuousAt_fst)
          simpa using hc.continuousWithinAt.tendsto,
          eventually_nhdsWithin_of_forall fun p hp ↦ mul_pos hσ (Real.sqrt_pos.mpr hp.1)⟩
      have hinv := tendsto_inv_nhdsGT_zero.comp hden_gt
      have hnum1 : Tendsto (fun p : ℝ × ℝ ↦ Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1)
          (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) (𝓝 (Real.log (x / K))) := by
        have hc : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1)
            (0, x) := ((continuousAt_snd.div_const K).log (div_pos hx hK).ne').add
              (continuousAt_const.mul continuousAt_fst)
        simpa using hc.continuousWithinAt.tendsto
      have hnum2 : Tendsto (fun p : ℝ × ℝ ↦
          Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1 - σ ^ 2 * p.1)
          (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) (𝓝 (Real.log (x / K))) := by
        have hc0 : ContinuousAt (fun p : ℝ × ℝ ↦ σ ^ 2 * p.1) (0, x) :=
          continuousAt_const.mul continuousAt_fst
        simpa using hnum1.sub hc0.continuousWithinAt.tendsto
      have hd2_eq : ∀ᶠ p : ℝ × ℝ in 𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x),
          (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1 - σ ^ 2 * p.1) / (σ * Real.sqrt p.1) =
            (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1) -
              σ * Real.sqrt p.1 :=
        eventually_nhdsWithin_of_forall fun p hp ↦ by
          have hs_ne : σ * Real.sqrt p.1 ≠ 0 := mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr hp.1).ne'
          field_simp [hs_ne]; rw [Real.sq_sqrt hp.1.le]
      rcases lt_trichotomy x K with hxK | hxK | hxK
      · have hL : Real.log (x / K) < 0 := Real.log_neg (div_pos hx hK) ((div_lt_one hK).mpr hxK)
        have hd1_bot : Tendsto (fun p : ℝ × ℝ ↦
            (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1))
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) atBot :=
          (hnum1.neg_mul_atTop hL hinv).congr fun p ↦ (div_eq_mul_inv _ _).symm
        have hd2_bot : Tendsto (fun p : ℝ × ℝ ↦
            (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1) -
              σ * Real.sqrt p.1)
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) atBot :=
          ((hnum2.neg_mul_atTop hL hinv).congr fun p ↦ (div_eq_mul_inv _ _).symm).congr' hd2_eq
        have hQ1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_atBot.comp hd1_bot)
        have hQ2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_atBot.comp hd2_bot)
        rw [callPayoff_of_le hxK.le]
        simpa [expr] using
          (continuousAt_snd.continuousWithinAt.tendsto.mul hQ1).sub
            ((tendsto_const_nhds (x := K)).mul hQ2)
      · rw [hxK, callPayoff_of_le le_rfl]
        refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
        set C : ℝ := K * (Real.sqrt (2 * Real.pi))⁻¹ * σ
        refine ⟨min (ε / 2) ((ε / (2 * (C + 1))) ^ 2), lt_min (by positivity) (by positivity),
          fun ⟨s, y⟩ ⟨hs, _⟩ hdist ↦ ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hdist
        have hdy : |y - K| < ε / 2 := hdist.2.trans_le (min_le_left _ _)
        have hds : s < (ε / (2 * (C + 1))) ^ 2 :=
          (abs_lt.mp (hdist.1.trans_le (min_le_right _ _))).2
        set d1 : ℝ := (Real.log (y / K) + (1 / 2 : ℝ) * σ ^ 2 * s) / (σ * Real.sqrt s)
        set d2 : ℝ := d1 - σ * Real.sqrt s
        have hmvt : |gaussianQ d2 - gaussianQ d1| ≤
            (Real.sqrt (2 * Real.pi))⁻¹ * (σ * Real.sqrt s) := by
          have hbd : ∀ z ∈ Set.univ, ‖deriv gaussianQ z‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
            fun z _ ↦ by
              rw [deriv_gaussianQ, norm_neg, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
                TauCeti.Probability.gaussianPDFReal_zero_one]
              exact mul_le_of_le_one_right (by positivity)
                (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
          simpa [Real.norm_eq_abs, d2, abs_of_nonneg hσ.le,
            abs_of_nonneg (Real.sqrt_nonneg s)] using
            convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ differentiable_gaussianQ z)
              hbd (mem_univ d1) (mem_univ d2)
        have hQ_bound : 0 ≤ 1 - gaussianQ d1 ∧ 1 - gaussianQ d1 ≤ 1 :=
          ⟨sub_nonneg.mpr (gaussianQ_lt_one d1).le, sub_le_self _ (gaussianQ_nonneg d1)⟩
        have hsqrt : Real.sqrt s < ε / (2 * (C + 1)) := (Real.sqrt_lt' (by positivity)).mpr hds
        have hterm1 : |(y - K) * (1 - gaussianQ d1)| < ε / 2 := by
          rw [abs_mul, abs_of_nonneg hQ_bound.1]
          exact (mul_le_of_le_one_right (abs_nonneg _) hQ_bound.2).trans_lt hdy
        have hterm2 : |K * (gaussianQ d2 - gaussianQ d1)| < ε / 2 := by
          rw [abs_mul, abs_of_pos hK]
          calc K * |gaussianQ d2 - gaussianQ d1|
              ≤ K * ((Real.sqrt (2 * Real.pi))⁻¹ * (σ * Real.sqrt s)) :=
                mul_le_mul_of_nonneg_left hmvt hK.le
            _ = C * Real.sqrt s := by simp only [C]; ring
            _ < (C + 1) * (ε / (2 * (C + 1))) := by
                nlinarith [Real.sqrt_nonneg s, show 0 ≤ C by positivity]
            _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
        rw [Real.dist_eq, sub_zero, show y * (1 - gaussianQ d1) - K * (1 - gaussianQ d2) =
          (y - K) * (1 - gaussianQ d1) + K * (gaussianQ d2 - gaussianQ d1) by ring]
        exact (abs_add_le _ _).trans_lt (by linarith)
      · have hL : 0 < Real.log (x / K) := Real.log_pos ((one_lt_div hK).mpr hxK)
        have hd1_top : Tendsto (fun p : ℝ × ℝ ↦
            (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1))
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) atTop :=
          (hnum1.pos_mul_atTop hL hinv).congr fun p ↦ (div_eq_mul_inv _ _).symm
        have hd2_top : Tendsto (fun p : ℝ × ℝ ↦
            (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1) -
              σ * Real.sqrt p.1)
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) atTop :=
          ((hnum2.pos_mul_atTop hL hinv).congr fun p ↦ (div_eq_mul_inv _ _).symm).congr' hd2_eq
        have hQ1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_atTop.comp hd1_top)
        have hQ2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_atTop.comp hd2_top)
        rw [callPayoff_of_ge hxK.le]
        simpa [expr] using
          (continuousAt_snd.continuousWithinAt.tendsto.mul hQ1).sub
            ((tendsto_const_nhds (x := K)).mul hQ2)
    have hunion : Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) =
        ({(0 : ℝ)} ×ˢ Set.Ioi 0) ∪ (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
      ext p; simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Ioi, Set.mem_union,
        Set.mem_singleton_iff]; constructor
      · rintro ⟨h1, h2⟩
        rcases h1.eq_or_lt with h1eq | hlt
        · exact Or.inl ⟨h1eq.symm, h2⟩
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (⟨h1eq, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1eq.ge, h2⟩
        · exact ⟨h1.le, h2⟩
    rw [hunion]; exact hbot.union htop
  · have hd1 : ContinuousAt (fun p : ℝ × ℝ ↦
        (Real.log (p.2 / K) + (1 / 2 : ℝ) * σ ^ 2 * p.1) / (σ * Real.sqrt p.1)) (t, x) :=
      (((continuousAt_snd.div_const K).log (div_pos hx hK).ne').add
        (continuousAt_const.mul continuousAt_fst)).div
        (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp continuousAt_fst))
        (mul_ne_zero hσ.ne' (Real.sqrt_pos.mpr ht_pos).ne')
    have hsq : ContinuousAt (fun p : ℝ × ℝ ↦ σ * Real.sqrt p.1) (t, x) :=
      continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp continuousAt_fst)
    have hcontAt : ContinuousAt expr (t, x) :=
      (continuousAt_snd.mul
        (continuousAt_const.sub (continuous_gaussianQ.continuousAt.comp hd1))).sub
        (continuousAt_const.mul (continuousAt_const.sub
          (continuous_gaussianQ.continuousAt.comp (hd1.sub hsq))))
    have heq : (Function.uncurry (bsCallFormula σ K)) =ᶠ[𝓝 (t, x)] expr :=
      Filter.eventually_of_mem ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ht_pos, hx⟩)
        fun _ hp ↦ bsCallFormula_of_pos hp.1
    exact (hcontAt.congr heq.symm).continuousWithinAt

/-- The Black--Scholes European call option formula `bsCallFormula σ K` is a classical CEV Cauchy
solution for $\alpha = 1$ with initial data `callPayoff K` on any horizon $[0, T]$. -/
theorem bsCallFormula_isCEVCauchySol {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (T : ℝ) :
    IsCEVCauchySol σ 1 T (callPayoff K) (bsCallFormula σ K) := by
  rw [isCEVCauchySol_iff, solvesCEVPDEOn_iff]
  refine ⟨(continuousOn_bsCallFormula_Ici_Ioi hσ hK).mono (prod_mono Icc_subset_Ici_self le_rfl),
    fun t ht x hx ↦ ?_, fun x _ ↦ bsCallFormula_zero σ K x⟩
  have hdt := hasDerivAt_bsCallFormula_time hσ hK ht.1 hx
  have hdx := hasDerivAt_bsCallFormula_space hσ hK ht.1 hx
  have hdxx := hasDerivAt_deriv_bsCallFormula_space hσ hK ht.1 hx
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, hdxx.differentiableAt, ?_⟩
  rw [hdt.deriv, cevOp_def, hdxx.deriv, show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  field_simp [hσ.ne', hs_ne, hx_ne]

/-- For $\sigma > 0$, $K > 0$, $t \ge 0$, and $x > 0$, the Black--Scholes call value dominates the
intrinsic call payoff: $\max(0, x - K) \le \mathrm{bsCallFormula}(\sigma, K, t, x)$. -/
theorem callPayoff_le_bsCallFormula {σ K t x : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    (ht : 0 ≤ t) (hx : 0 < x) :
    callPayoff K x ≤ bsCallFormula σ K t x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bsCallFormula_zero]
  have hcont : ContinuousOn (fun s ↦ bsCallFormula σ K s x) (Set.Ici 0) :=
    (continuousOn_bsCallFormula_Ici_Ioi hσ hK).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hs ↦ ⟨hs, hx⟩
  have hmono : StrictMonoOn (fun s ↦ bsCallFormula σ K s x) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hasDerivAt_bsCallFormula_time hσ hK hs hx).deriv]
    have hpdf := gaussianPDFReal_pos 0 1
      ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * s) / (σ * Real.sqrt s)) one_ne_zero
    have hs_pos := Real.sqrt_pos.mpr hs
    positivity
  rw [← bsCallFormula_zero σ K x]; exact (hmono le_rfl ht ht_pos).le

/-- Nonnegativity of `bsCallFormula σ K t x` for $\sigma > 0$, $K > 0$, $t \ge 0$, and $x > 0$. -/
theorem bsCallFormula_nonneg {σ K t x : ℝ} (hσ : 0 < σ) (hK : 0 < K) (ht : 0 ≤ t) (hx : 0 < x) :
    0 ≤ bsCallFormula σ K t x :=
  (callPayoff_nonneg K x).trans (callPayoff_le_bsCallFormula hσ hK ht hx)

/-- Upper bound `bsCallFormula σ K t x ≤ x` for $K > 0$, $t \ge 0$, and $x > 0$. -/
theorem bsCallFormula_le_self {σ K t x : ℝ} (_hσ : 0 < σ) (hK : 0 < K) (ht : 0 ≤ t) (hx : 0 < x) :
    bsCallFormula σ K t x ≤ x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bsCallFormula_zero]; exact callPayoff_le_self hK.le hx.le
  rw [bsCallFormula_of_pos ht_pos]
  have h1 : 1 - gaussianQ ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t)) ≤ 1 :=
    sub_le_self _ (gaussianQ_nonneg _)
  have h2 : 0 ≤ K * (1 - gaussianQ
      ((Real.log (x / K) + (1 / 2 : ℝ) * σ ^ 2 * t) / (σ * Real.sqrt t) - σ * Real.sqrt t)) :=
    mul_nonneg hK.le (sub_nonneg.mpr (gaussianQ_lt_one _).le)
  nlinarith

/-- Membership of `bsCallFormula σ K` in `HasBSTacklindGrowthOn` with $h(r) = 1$. -/
theorem bsCallFormula_hasBSTacklindGrowthOn {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) (T : ℝ) :
    HasBSTacklindGrowthOn (bsCallFormula σ K) T (fun _ ↦ (1 : ℝ)) := by
  refine ⟨1, zero_le_one, fun t ht x hx ↦ ?_⟩
  rw [one_mul, mul_one, abs_of_nonneg (bsCallFormula_nonneg hσ hK ht.1 hx)]
  calc bsCallFormula σ K t x ≤ x := bsCallFormula_le_self hσ hK ht.1 hx
    _ = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ Real.exp |Real.log x| := Real.exp_le_exp.mpr (le_abs_self _)

/-- The Black--Scholes call formula automatically satisfies $U(t, 0^+) = 0$ and
$U(t, +\infty) = +\infty$ for all $t > 0$. -/
theorem bsCallFormula_hasOptionBoundaryLimitsIoi {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K) :
    HasOptionBoundaryLimitsIoi (bsCallFormula σ K) := by
  rw [hasOptionBoundaryLimitsIoi_iff]
  intro t ht
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ bsCallFormula_nonneg hσ hK ht.le hx)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ bsCallFormula_le_self hσ hK ht.le hx),
    tendsto_atTop_mono' atTop (Filter.eventually_of_mem (eventually_gt_atTop (0 : ℝ))
      fun _ hx ↦ callPayoff_le_bsCallFormula hσ hK ht.le hx) (tendsto_callPayoff_atTop K)⟩

/-- Any classical Black--Scholes Cauchy solution with call payoff and Täcklind growth coincides
everywhere on $[0, T] \times (0, \infty)$ with `bsCallFormula σ K`. -/
theorem bs_eq_bsCallFormula_of_hasBSTacklindGrowthOn {σ K T : ℝ} {U : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hK : 0 < K) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ 1 T (callPayoff K) U) (hUg : HasBSTacklindGrowthOn U T h) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = bsCallFormula σ K t x := by
  have hh' : IsTacklindFunction (fun r ↦ max (h r) 1) := by
    obtain ⟨_, h2, h3⟩ := isTacklindFunction_iff.mp hh
    refine isTacklindFunction_iff.mpr ⟨fun _ _ ↦ by positivity,
      fun _ hx _ hy hxy ↦ max_le_max (h2 hx hy hxy) le_rfl, by simpa [max_assoc] using h3⟩
  have hUg' : HasBSTacklindGrowthOn U T (fun r ↦ max (h r) 1) := by
    obtain ⟨B, hB, hub⟩ := hUg
    exact ⟨B, hB, fun t ht x hx ↦ (hub t ht x hx).trans (by gcongr; exact le_max_left _ _)⟩
  have hCg' : HasBSTacklindGrowthOn (bsCallFormula σ K) T (fun r ↦ max (h r) 1) := by
    obtain ⟨B, hB, hCb⟩ := bsCallFormula_hasBSTacklindGrowthOn hσ hK T
    exact ⟨B, hB, fun t ht x hx ↦ (hCb t ht x hx).trans (by gcongr; exact le_max_right _ _)⟩
  exact bs_eq_of_hasBSTacklindGrowthOn hσ hh' hU (bsCallFormula_isCEVCauchySol hσ hK T) hUg' hCg'

/-- Automatic inheritance of option boundary limits (Section 6 of `arXiv:2501.18721v1`): any
classical Black--Scholes Cauchy solution with call payoff lying in a logarithmic Täcklind class
automatically satisfies `HasOptionBoundaryLimits T U` without prescribing boundary conditions. -/
theorem bs_hasOptionBoundaryLimitsIoi_of_callPayoff {σ K T : ℝ} {U : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hK : 0 < K) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ 1 T (callPayoff K) U) (hUg : HasBSTacklindGrowthOn U T h) :
    HasOptionBoundaryLimits T U := by
  have heq := bs_eq_bsCallFormula_of_hasBSTacklindGrowthOn hσ hK hh hU hUg
  have hlim := (bsCallFormula_hasOptionBoundaryLimitsIoi hσ hK).hasOptionBoundaryLimits T
  rw [hasOptionBoundaryLimits_iff] at hlim ⊢
  intro t ht
  obtain ⟨h0, hinf⟩ := hlim t ht
  exact ⟨h0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ hx ↦ (heq t ⟨ht.1.le, ht.2.le⟩ _ hx).symm),
    hinf.congr' (Filter.eventually_of_mem (eventually_gt_atTop (0 : ℝ))
      fun _ hx ↦ (heq t ⟨ht.1.le, ht.2.le⟩ _ hx).symm)⟩

end Papers.arxiv_2501_18721

end
