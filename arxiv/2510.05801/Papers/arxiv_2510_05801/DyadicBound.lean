module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import PaperLib.Probability.FunctionalLimit.Modulus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Multiscale Dyadic Oscillation Bounds and Limiting Integral-Hölder Seminorms

Multiscale dyadic oscillation bounds on `C(Set.Icc a b, ℝ)`, specialized integral-Hölder
supremum-norm estimates on compact intervals `[0, T]`, and limiting `β → ∞` classical Hölder
constants and seminorm convergence under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_05801.dyadicConst`, `Papers.arxiv_2510_05801.dyadicConst_def`,
  `Papers.arxiv_2510_05801.dyadicConst_pos`, `Papers.arxiv_2510_05801.holderDyadicConst`,
  `Papers.arxiv_2510_05801.holderDyadicConst_def`,
  `Papers.arxiv_2510_05801.holderDyadicConst_pos`,
  `Papers.arxiv_2510_05801.dyadicConst_eq_holderDyadicConst`,
  `Papers.arxiv_2510_05801.tendsto_holderDyadicConst_atTop`: dyadic and integral-Hölder constants
  and the `β → ∞` limit `(2 ^ α - 1)⁻¹`.
* `Papers.arxiv_2510_05801.abs_sub_le_dyadicConst_mul`,
  `Papers.arxiv_2510_05801.abs_sub_le_dyadicConst_mul_of_le`,
  `Papers.arxiv_2510_05801.abs_sub_le_dyadic_delta_one`,
  `Papers.arxiv_2510_05801.abs_sub_eval_left_le_dyadic`,
  `Papers.arxiv_2510_05801.norm_le_dyadic_of_eval_left_eq_zero`,
  `Papers.arxiv_2510_05801.norm_le_holderDyadic_of_eval_zero`: dyadic oscillation and
  supremum-norm bounds on `C(Set.Icc a b, ℝ)` and `C(Set.Icc 0 T, ℝ)`.
* `Papers.arxiv_2510_05801.abs_sub_le_holderInfty_mul`,
  `Papers.arxiv_2510_05801.norm_le_holderInfty_of_eval_zero`,
  `Papers.arxiv_2510_05801.continuousOn_modulusOfContinuity`,
  `Papers.arxiv_2510_05801.tendsto_integralHolderSemiNormOn_atTop`: direct `β = ∞` Hölder bounds,
  continuity of the modulus of continuity on `[0, ∞)`, and convergence of the integral-Hölder
  seminorm as `β → ∞`.

## Source correspondence

* `main.tex` (`arXiv:2510.05801v1`):
  * Remark 2 (lines 147–157): `Papers.arxiv_2510_05801.tendsto_integralHolderSemiNormOn_atTop`.
  * Lemma 2 (`\eqref{eqn:FundamentalEstimate}`, lines 399–447):
    `Papers.arxiv_2510_05801.dyadicConst`, `Papers.arxiv_2510_05801.abs_sub_le_dyadicConst_mul`,
    `Papers.arxiv_2510_05801.abs_sub_le_dyadic_delta_one`,
    `Papers.arxiv_2510_05801.abs_sub_eval_left_le_dyadic`,
    `Papers.arxiv_2510_05801.norm_le_dyadic_of_eval_left_eq_zero`.
  * Corollary 1 (`\label{cor:LInftyJBound}`, `\eqref{eqn:LInftyJBound}`,
    `\eqref{eqn:LInftyJBoundInfty}`, lines 449–473):
    `Papers.arxiv_2510_05801.holderDyadicConst`,
    `Papers.arxiv_2510_05801.tendsto_holderDyadicConst_atTop`,
    `Papers.arxiv_2510_05801.norm_le_holderDyadic_of_eval_zero`,
    `Papers.arxiv_2510_05801.norm_le_holderInfty_of_eval_zero`.

## Formalization Notes

* In `arXiv:2510.05801v1`, Lemma 2 (`\eqref{eqn:FundamentalEstimate}`) omits `x(a) = 0` (and writes
  `∫_a^b` rather than `∫_0^{b - a}`), and Corollary 1 (`\eqref{eqn:LInftyJBound}`,
  `\eqref{eqn:LInftyJBoundInfty}`) omits `x(0) = 0` while allowing `α = β`; see
  `Papers.arxiv_2510_05801.LinearInterpolation` for nonzero-basepoint counterexamples.
-/

public section

namespace Papers.arxiv_2510_05801

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

/-! ### Dyadic and Integral-Hölder Constants -/

section Constants

/-- Dyadic oscillation constant
`((γ - 1) / (2 ^ (γ - 1) - 1)) ^ (1 / δ) * (1 / (1 - 2 ^ (-((γ - 1) / (δ - 1))))) ^ ((δ - 1) / δ)`
for `γ > 1` and `δ > 1`. -/
noncomputable def dyadicConst (γ δ : ℝ) : ℝ :=
  ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) ^ (1 / δ) *
    (1 / (1 - (2 : ℝ) ^ (-((γ - 1) / (δ - 1))))) ^ ((δ - 1) / δ)

/-- Definitional expansion of `dyadicConst`. -/
theorem dyadicConst_def (γ δ : ℝ) : dyadicConst γ δ =
    ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) ^ (1 / δ) *
      (1 / (1 - (2 : ℝ) ^ (-((γ - 1) / (δ - 1))))) ^ ((δ - 1) / δ) := by rfl

/-- Integral-Hölder dyadic constant
`(β / (2 ^ β - 1)) ^ (α / β) * (1 - 2 ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β))`
for `0 < α < β`. -/
noncomputable def holderDyadicConst (α β : ℝ) : ℝ :=
  (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) *
    (1 - (2 : ℝ) ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β))

/-- Definitional expansion of `holderDyadicConst`. -/
theorem holderDyadicConst_def (α β : ℝ) : holderDyadicConst α β =
    (β / ((2 : ℝ) ^ β - 1)) ^ (α / β) *
      (1 - (2 : ℝ) ^ (-(β / (β / α - 1)))) ^ (-((β - α) / β)) := by rfl

/-- Positivity of `dyadicConst γ δ` for `1 < γ` and `1 < δ`. -/
theorem dyadicConst_pos {γ δ : ℝ} (hγ : 1 < γ) (hδ : 1 < δ) : 0 < dyadicConst γ δ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rw [dyadicConst_def]
  exact mul_pos (Real.rpow_pos_of_pos
    (div_pos hγ1 (sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ1))) _)
    (Real.rpow_pos_of_pos (one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      one_lt_two (neg_lt_zero.mpr (div_pos hγ1 (sub_pos.mpr hδ)))))) _)

/-- Specialization identity `dyadicConst (β + 1) (β / α) = holderDyadicConst α β` for
`0 < α < β`. -/
theorem dyadicConst_eq_holderDyadicConst {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    dyadicConst (β + 1) (β / α) = holderDyadicConst α β := by
  have hx : 0 < 1 - (2 : ℝ) ^ (-(β / (β / α - 1))) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_lt_zero.mpr (div_pos (hα.trans hαβ) (sub_pos.mpr ((one_lt_div hα).mpr hαβ)))))
  rw [dyadicConst_def, holderDyadicConst_def, show β + 1 - 1 = β by ring,
    show 1 / (β / α) = α / β by field_simp,
    show (β / α - 1) / (β / α) = (β - α) / β by field_simp,
    one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]

/-- Positivity of `holderDyadicConst α β` for `0 < α < β`. -/
theorem holderDyadicConst_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 < holderDyadicConst α β := by
  rw [← dyadicConst_eq_holderDyadicConst hα hαβ]
  exact dyadicConst_pos (by linarith [hα.trans hαβ]) ((one_lt_div hα).mpr hαβ)

/-- As `β → ∞` for fixed `α > 0`, `holderDyadicConst α β` converges to `1 / (2 ^ α - 1)`. -/
theorem tendsto_holderDyadicConst_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun β ↦ holderDyadicConst α β) atTop (𝓝 (1 / ((2 : ℝ) ^ α - 1))) := by
  have h_inv : Tendsto (fun β : ℝ ↦ α / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h_neg_pow : Tendsto (fun β : ℝ ↦ (2 : ℝ) ^ (-β)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (Real.log_pos one_lt_two)))).congr'
      (by filter_upwards with β; simp [Real.rpow_def_of_pos zero_lt_two, mul_comm])
  have h_log_sub : Tendsto (fun β : ℝ ↦ (α / β) * Real.log (1 - (2 : ℝ) ^ (-β))) atTop (𝓝 0) := by
    simpa [Real.log_one] using h_inv.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using tendsto_const_nhds.sub h_neg_pow :
        Tendsto (fun β : ℝ ↦ 1 - (2 : ℝ) ^ (-β)) atTop (𝓝 1)))
  have h_exp_arg : Tendsto (fun β : ℝ ↦ α * (Real.log β / β) - α * Real.log 2 -
      (α / β) * Real.log (1 - (2 : ℝ) ^ (-β))) atTop (𝓝 (-(α * Real.log 2))) := by
    simpa using ((tendsto_const_nhds.mul
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).sub tendsto_const_nhds).sub h_log_sub
  have h_first : Tendsto (fun β : ℝ ↦ (β / ((2 : ℝ) ^ β - 1)) ^ (α / β))
      atTop (𝓝 ((2 : ℝ) ^ (-α))) := by
    have hexp : Tendsto (fun β : ℝ ↦ Real.exp (α * (Real.log β / β) - α * Real.log 2 -
        (α / β) * Real.log (1 - (2 : ℝ) ^ (-β)))) atTop (𝓝 ((2 : ℝ) ^ (-α))) := by
      rw [show (2 : ℝ) ^ (-α) = Real.exp (-(α * Real.log 2)) by
        rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring]
      exact (Real.continuous_exp.tendsto _).comp h_exp_arg
    refine hexp.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
    have hβ0 : 0 < β := zero_lt_one.trans hβ
    have h1sub : 0 < 1 - (2 : ℝ) ^ (-β) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hβ0))
    have hfac : (2 : ℝ) ^ β - 1 = (2 : ℝ) ^ β * (1 - (2 : ℝ) ^ (-β)) := by
      rw [mul_sub, mul_one, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    have hdivpos : 0 < β / ((2 : ℝ) ^ β - 1) :=
      div_pos hβ0 (sub_pos.mpr (Real.one_lt_rpow one_lt_two hβ0))
    rw [Real.rpow_def_of_pos hdivpos, hfac,
      Real.log_div hβ0.ne' (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h1sub).ne',
      Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' h1sub.ne', Real.log_rpow zero_lt_two]
    congr 1; field_simp; ring
  have h_ratio : Tendsto (fun β : ℝ ↦ 1 - α / β) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv
  have h_inner_exp : Tendsto (fun β : ℝ ↦ -(β / (β / α - 1))) atTop (𝓝 (-α)) := by
    have h1 : Tendsto (fun β : ℝ ↦ -(α / (1 - α / β))) atTop (𝓝 (-(α / 1))) :=
      (tendsto_const_nhds.div h_ratio one_ne_zero).neg
    rw [div_one] at h1; refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop α] with β hβ; have hβpos : 0 < β := hα.trans hβ; field_simp
  have h_inner_base : Tendsto (fun β : ℝ ↦ 1 - (2 : ℝ) ^ (-(β / (β / α - 1))))
      atTop (𝓝 (1 - (2 : ℝ) ^ (-α))) := tendsto_const_nhds.sub
    ((Real.continuous_const_rpow zero_lt_two.ne').tendsto (-α) |>.comp h_inner_exp)
  have h_outer_exp : Tendsto (fun β : ℝ ↦ -((β - α) / β)) atTop (𝓝 (-1)) :=
    h_ratio.neg.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; field_simp)
  have h_second := h_inner_base.rpow h_outer_exp (Or.inl (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα))).ne')
  have h_prod : Tendsto (fun β ↦ holderDyadicConst α β) atTop
      (𝓝 ((2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α)) ^ (-1 : ℝ))) := by
    simpa [holderDyadicConst_def] using h_first.mul h_second
  have h_lim_eq : (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α)) ^ (-1 : ℝ) = 1 / ((2 : ℝ) ^ α - 1) := by
    rw [Real.rpow_neg_one, Real.rpow_neg zero_le_two]
    have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'; field_simp
  rwa [h_lim_eq] at h_prod

end Constants

/-! ### Dyadic Oscillation Bounds on Compact Intervals -/

section DyadicBounds

private lemma dyadicPoint_mem_Icc {a b : ℝ} {s t : Set.Icc a b} (hst : s.1 < t.1) (k : ℕ) :
    s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ k) ∈ Set.Icc a b := by
  have hd : 0 < t.1 - s.1 := sub_pos.mpr hst
  refine ⟨le_add_of_le_of_nonneg s.2.1 (mul_nonneg hd.le
    (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))), ?_⟩
  have h1 : s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ k) ≤ s.1 + (t.1 - s.1) * 1 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg (by norm_num) k)) hd.le)
  linarith [t.2.2]

private lemma tendsto_dyadicPoint {a b : ℝ} {s t : Set.Icc a b} (hst : s.1 < t.1) :
    Tendsto (fun k : ℕ ↦ (⟨s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ k),
      dyadicPoint_mem_Icc hst k⟩ : Set.Icc a b)) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng]
  have hlim : Tendsto (fun k : ℕ ↦ s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ k))
      atTop (𝓝 (s.1 + (t.1 - s.1) * (1 - 0))) := tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))))
  simpa using hlim

private lemma abs_sub_le_of_dyadic_sum {a b : ℝ} (x : C(Set.Icc a b, ℝ))
    {s t : Set.Icc a b} (hst : s.1 < t.1) {B : ℝ}
    (hB : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      x.modulusOfContinuity ((t.1 - s.1) * (2⁻¹ : ℝ) ^ (k + 1)) ≤ B) : |x t - x s| ≤ B := by
  have h_sum : ∀ N : ℕ,
      |x ⟨s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ N), dyadicPoint_mem_Icc hst N⟩ - x s| ≤
        ∑ k ∈ Finset.range N, x.modulusOfContinuity ((t.1 - s.1) * (2⁻¹ : ℝ) ^ (k + 1)) := by
    intro N; induction N with
    | zero =>
      have h0 : (⟨s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ 0), dyadicPoint_mem_Icc hst 0⟩ :
          Set.Icc a b) = s := by ext; simp
      rw [h0]; simp
    | succ N ih =>
      let uN : Set.Icc a b := ⟨s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ N), dyadicPoint_mem_Icc hst N⟩
      let uN1 : Set.Icc a b :=
        ⟨s.1 + (t.1 - s.1) * (1 - (2⁻¹ : ℝ) ^ (N + 1)), dyadicPoint_mem_Icc hst (N + 1)⟩
      have hpos : 0 ≤ (t.1 - s.1) * (2⁻¹ : ℝ) ^ (N + 1) :=
        mul_nonneg (sub_pos.mpr hst).le (pow_nonneg (by norm_num) _)
      have hdist : dist uN1 uN ≤ (t.1 - s.1) * (2⁻¹ : ℝ) ^ (N + 1) := by
        rw [Subtype.dist_eq, Real.dist_eq, show uN1.1 - uN.1 = (t.1 - s.1) * (2⁻¹ : ℝ) ^ (N + 1) by
          dsimp [uN1, uN]; ring, abs_of_nonneg hpos]
      have hstep : |x uN1 - x uN| ≤ x.modulusOfContinuity ((t.1 - s.1) * (2⁻¹ : ℝ) ^ (N + 1)) := by
        simpa [Real.dist_eq] using ContinuousMap.dist_le_modulusOfContinuity (γ := x) hpos hdist
      rw [Finset.sum_range_succ]
      exact (abs_sub_le (x uN1) (x uN) (x s)).trans ((add_le_add hstep ih).trans_eq (add_comm _ _))
  exact le_of_tendsto ((((x.continuous.tendsto t).comp (tendsto_dyadicPoint hst)).sub_const
    (x s)).abs) (Filter.Eventually.of_forall fun N ↦ (h_sum N).trans (hB N))

private lemma abs_sub_le_symm {a b : ℝ} (x : C(Set.Icc a b, ℝ)) (t s : Set.Icc a b)
    (F : ℝ → ℝ) (h0 : 0 ≤ F 0)
    (h_lt : ∀ u v : Set.Icc a b, u.1 < v.1 → v.1 - u.1 = |t.1 - s.1| →
      |x v - x u| ≤ F (v.1 - u.1)) : |x t - x s| ≤ F |t.1 - s.1| := by
  rcases lt_trichotomy s.1 t.1 with hst | hst | hts
  · have hd : |t.1 - s.1| = t.1 - s.1 := abs_of_pos (sub_pos.mpr hst)
    simpa [hd] using h_lt s t hst hd.symm
  · have h_eq : t = s := Subtype.ext hst.symm; subst h_eq; simpa using h0
  · have hd : |t.1 - s.1| = s.1 - t.1 := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hts)]
    simpa [abs_sub_comm (x t) (x s), hd] using h_lt t s hts hd.symm

private lemma lintegral_dyadic_shell_rpow_neg {d γ : ℝ} (hd : 0 < d) (hγ : 1 < γ) (k : ℕ) :
    (∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k),
      ENNReal.ofReal (σ ^ (-γ))).toReal =
      d ^ (1 - γ) * ((2 : ℝ) ^ (γ - 1)) ^ k * (((2 : ℝ) ^ (γ - 1) - 1) / (γ - 1)) := by
  let ak := d * (2⁻¹ : ℝ) ^ (k + 1); let bk := d * (2⁻¹ : ℝ) ^ k
  have hak : 0 < ak := mul_pos hd (pow_pos (by norm_num) _)
  have hab : ak ≤ bk := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hd.le
  have hcont : ContinuousOn (fun σ : ℝ ↦ σ ^ (-γ)) (Set.Icc ak bk) :=
    continuousOn_id.rpow_const fun σ hσ ↦ Or.inl (lt_of_lt_of_le hak hσ.1).ne'
  have hint : IntegrableOn (fun σ : ℝ ↦ σ ^ (-γ)) (Set.Ioc ak bk) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ak bk)] (fun σ : ℝ ↦ σ ^ (-γ)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ Real.rpow_nonneg (hak.trans hσ.1).le _
  have h0not : (0 : ℝ) ∉ [[ak, bk]] := by
    rw [Set.uIcc_of_le hab]; exact fun h0 ↦ absurd h0.1 (not_le_of_gt hak)
  have h_nonneg : 0 ≤ ∫ σ in ak..bk, σ ^ (-γ) :=
    intervalIntegral.integral_nonneg hab fun σ hσ ↦ Real.rpow_nonneg (hak.le.trans hσ.1) _
  rw [show ∫⁻ σ in Set.Ioc ak bk, ENNReal.ofReal (σ ^ (-γ)) =
      ENNReal.ofReal (∫ σ in ak..bk, σ ^ (-γ)) by
        rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hint hnn],
    ENNReal.toReal_ofReal h_nonneg, integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
  have h_pow (m : ℕ) : (d * (2⁻¹ : ℝ) ^ m) ^ (-γ + 1) =
      d ^ (1 - γ) * ((2 : ℝ) ^ (γ - 1)) ^ m := by
    rw [show (-γ + 1 : ℝ) = 1 - γ by ring, Real.mul_rpow hd.le (pow_nonneg (by norm_num) m)]
    congr 1; rw [← Real.rpow_natCast (2⁻¹ : ℝ) m, ← Real.rpow_mul (by norm_num),
      mul_comm (m : ℝ) (1 - γ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
  rw [show bk ^ (-γ + 1) = d ^ (1 - γ) * ((2 : ℝ) ^ (γ - 1)) ^ k from h_pow k,
    show ak ^ (-γ + 1) = d ^ (1 - γ) * ((2 : ℝ) ^ (γ - 1)) ^ (k + 1) from h_pow (k + 1),
    pow_succ, show (-γ + 1 : ℝ) = -(γ - 1) by ring]
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'; field_simp; ring

private lemma dyadic_shell_rpow_bound {a b d γ δ : ℝ} (hd : 0 < d) (hγ : 1 < γ)
    (hδ : 0 < δ) (x : C(Set.Icc a b, ℝ)) (k : ℕ)
    (hfin : ∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k),
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ≠ ⊤) :
    x.modulusOfContinuity (d * (2⁻¹ : ℝ) ^ (k + 1)) ≤
      (((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) ^ (1 / δ) * d ^ ((γ - 1) / δ)) *
        (((2 : ℝ) ^ (-(γ - 1) / δ)) ^ k *
          (∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k),
            ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ)) := by
  let ak := d * (2⁻¹ : ℝ) ^ (k + 1); let bk := d * (2⁻¹ : ℝ) ^ k
  let ωk := x.modulusOfContinuity ak; have hω_nn : 0 ≤ ωk := x.modulusOfContinuity_nonneg ak
  have h_le : ENNReal.ofReal (ωk ^ δ) * ∫⁻ σ in Set.Ioc ak bk, ENNReal.ofReal (σ ^ (-γ)) ≤
      ∫⁻ σ in Set.Ioc ak bk, ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hω_nn δ)]
    refine ENNReal.ofReal_le_ofReal ?_; rw [mul_comm (ωk ^ δ)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hω_nn (x.modulusOfContinuity_mono hσ.1.le) hδ.le)
      (Real.rpow_nonneg ((mul_pos hd (pow_pos (by norm_num) _)).trans hσ.1).le _)
  have h_toReal := ENNReal.toReal_mono hfin h_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hω_nn δ),
    lintegral_dyadic_shell_rpow_neg hd hγ k] at h_toReal
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have h_fac_pos : 0 < d ^ (1 - γ) * ((2 : ℝ) ^ (γ - 1)) ^ k *
      (((2 : ℝ) ^ (γ - 1) - 1) / (γ - 1)) := mul_pos (mul_pos (Real.rpow_pos_of_pos hd _)
    (pow_pos (Real.rpow_pos_of_pos zero_lt_two _) _))
    (div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ1)) hγ1)
  have hpow : ωk ^ δ ≤ ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) * d ^ (γ - 1) *
      ((2 : ℝ) ^ (-(γ - 1))) ^ k * (∫⁻ σ in Set.Ioc ak bk,
        ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal := by
    refine ((le_div_iff₀ h_fac_pos).mpr h_toReal).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, mul_inv,
      show (d ^ (1 - γ))⁻¹ = d ^ (γ - 1) by rw [← Real.rpow_neg hd.le, neg_sub],
      show (((2 : ℝ) ^ (γ - 1)) ^ k)⁻¹ = ((2 : ℝ) ^ (-(γ - 1))) ^ k by
        rw [← inv_pow, ← Real.rpow_neg zero_le_two], inv_div]; ring
  have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg hω_nn δ) hpow (one_div_nonneg.mpr hδ.le)
  rw [← Real.rpow_mul hω_nn, mul_one_div_cancel hδ.ne', Real.rpow_one] at h_rpow
  refine h_rpow.trans_eq ?_
  have h1_nn : 0 ≤ (γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1) :=
    div_nonneg hγ1.le (sub_pos.mpr (Real.one_lt_rpow one_lt_two hγ1)).le
  have h2_nn : 0 ≤ ((2 : ℝ) ^ (-(γ - 1))) ^ k := pow_nonneg (Real.rpow_nonneg zero_le_two _) k
  rw [Real.mul_rpow (mul_nonneg (mul_nonneg h1_nn (Real.rpow_nonneg hd.le _)) h2_nn)
      ENNReal.toReal_nonneg,
    Real.mul_rpow (mul_nonneg h1_nn (Real.rpow_nonneg hd.le _)) h2_nn,
    Real.mul_rpow h1_nn (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(γ - 1))) k,
    ← Real.rpow_mul (Real.rpow_nonneg zero_le_two _), mul_comm (k : ℝ) (1 / δ),
    Real.rpow_mul (Real.rpow_nonneg zero_le_two _), Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  simp only [mul_one_div, neg_div]; ring

private lemma sum_lintegral_dyadic_shells_le {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ≥0∞) (N : ℕ) :
    ∑ k ∈ Finset.range N,
        ∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k), f σ ≤
      ∫⁻ σ in Set.Ioc 0 d, f σ := by
  let J : ℕ → Set ℝ := fun k ↦ Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) J := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro σ hσi hσj
    dsimp only [J] at hσi hσj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
      linarith [hσi.1, hσj.2, mul_le_mul_of_nonneg_left hpow hd.le]
    · have hpow : (2⁻¹ : ℝ) ^ i ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
      linarith [hσj.1, hσi.2, mul_le_mul_of_nonneg_left hpow hd.le]
  rw [← lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioc]
  refine lintegral_mono_set fun σ hσ ↦ ?_
  rw [Set.mem_iUnion₂] at hσ; obtain ⟨k, _, hσk⟩ := hσ
  exact ⟨(mul_pos hd (pow_pos (by norm_num) _)).trans hσk.1,
    hσk.2.trans (mul_le_of_le_one_right hd.le (pow_le_one₀ (by norm_num) (by norm_num)))⟩

private lemma dyadic_shell_ne_top {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ≥0∞}
    (hfin : ∫⁻ σ in Set.Ioc 0 d, f σ ≠ ⊤) (k : ℕ) :
    ∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k), f σ ≠ ⊤ :=
  ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
    (sum_lintegral_dyadic_shells_le hd f (k + 1)) |>.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne

/-- Core dyadic oscillation bound: for any continuous function `x` on `[a, b]` and
exponents `γ > 1`, `δ > 1`, whenever `σ ↦ σ ^ (-γ) * x.modulusOfContinuity σ ^ δ` has finite
Lebesgue integral on `(0, |t - s|]`, the oscillation `|x t - x s|` is controlled by
`dyadicConst γ δ * |t - s| ^ ((γ - 1) / δ)` times the `(1 / δ)`-power of that integral. -/
theorem abs_sub_le_dyadicConst_mul {a b : ℝ} (x : C(Set.Icc a b, ℝ)) {γ δ : ℝ}
    (hγ : 1 < γ) (hδ : 1 < δ) (t s : Set.Icc a b)
    (hfin : ∫⁻ σ in Set.Ioc 0 |t.1 - s.1|,
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ≠ ⊤) :
    |x t - x s| ≤ dyadicConst γ δ * |t.1 - s.1| ^ ((γ - 1) / δ) *
      (∫⁻ σ in Set.Ioc 0 |t.1 - s.1|,
        ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ) := by
  let f : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)
  let F : ℝ → ℝ := fun d ↦
    dyadicConst γ δ * d ^ ((γ - 1) / δ) * (∫⁻ σ in Set.Ioc 0 d, f σ).toReal ^ (1 / δ)
  change |x t - x s| ≤ F |t.1 - s.1|
  refine abs_sub_le_symm x t s F (mul_nonneg (mul_nonneg (dyadicConst_pos hγ hδ).le
    (Real.rpow_nonneg le_rfl _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ?_
  intro u v huv hd_eq; let d : ℝ := v.1 - u.1; have hd : 0 < d := sub_pos.mpr huv
  have hfin' : ∫⁻ σ in Set.Ioc 0 d, f σ ≠ ⊤ := by simpa only [d, hd_eq] using hfin
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hδ0 : 0 < δ := zero_lt_one.trans hδ
  have hδ1 : 0 < δ - 1 := sub_pos.mpr hδ
  let Ik : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k), f σ
  have h_Ik_ne_top : ∀ k : ℕ, Ik k ≠ ⊤ := dyadic_shell_ne_top hd hfin'
  refine abs_sub_le_of_dyadic_sum x huv fun N ↦ ?_
  let A := ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) ^ (1 / δ) * d ^ ((γ - 1) / δ)
  let r0 := (2 : ℝ) ^ (-(γ - 1) / δ); let p := δ / (δ - 1)
  let r := (2 : ℝ) ^ (-((γ - 1) / (δ - 1)))
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (div_nonneg hγ1.le (sub_pos.mpr
    (Real.one_lt_rpow one_lt_two hγ1)).le) _) (Real.rpow_nonneg hd.le _)
  refine (Finset.sum_le_sum fun k _ ↦ dyadic_shell_rpow_bound hd hγ hδ0 x k
    (h_Ik_ne_top k)).trans ?_
  rw [← Finset.mul_sum]
  have hholder : ∑ k ∈ Finset.range N, r0 ^ k * (Ik k).toReal ^ (1 / δ) ≤
      (∑ k ∈ Finset.range N, (r0 ^ k) ^ p) ^ (1 / p) *
        (∑ k ∈ Finset.range N, ((Ik k).toReal ^ (1 / δ)) ^ δ) ^ (1 / δ) :=
    Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) (Real.HolderConjugate.conjExponent hδ).symm
      (fun k _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) k)
      (fun k _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (div_pos hγ1 hδ1))
  have hr_sum : (∑ k ∈ Finset.range N, (r0 ^ k) ^ p) ^ (1 / p) ≤ (1 / (1 - r)) ^ ((δ - 1) / δ) := by
    have h_eq : ∀ k : ℕ, (r0 ^ k) ^ p = r ^ k := fun k ↦ by
      rw [← Real.rpow_natCast r0 k, ← Real.rpow_mul (Real.rpow_nonneg zero_le_two _),
        mul_comm (k : ℝ) p, Real.rpow_mul (Real.rpow_nonneg zero_le_two _), Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      congr 2; dsimp [r0, p]; field_simp
    have h_geom : ∑ k ∈ Finset.range N, (r0 ^ k) ^ p ≤ 1 / (1 - r) := by
      simp_rw [h_eq]; rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hr_pos.le N)) (sub_pos.mpr hr_lt).le
    rw [show 1 / p = (δ - 1) / δ by dsimp [p]; field_simp]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (pow_nonneg
      (Real.rpow_nonneg zero_le_two _) _) _) h_geom (div_nonneg hδ1.le hδ0.le)
  have hI_sum : (∑ k ∈ Finset.range N, ((Ik k).toReal ^ (1 / δ)) ^ δ) ^ (1 / δ) ≤
      (∫⁻ σ in Set.Ioc 0 d, f σ).toReal ^ (1 / δ) := by
    have h_simp : ∑ k ∈ Finset.range N, ((Ik k).toReal ^ (1 / δ)) ^ δ =
        ∑ k ∈ Finset.range N, (Ik k).toReal := Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hδ0.ne', Real.rpow_one]
    rw [h_simp, ← ENNReal.toReal_sum fun k _ ↦ h_Ik_ne_top k]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hfin' (sum_lintegral_dyadic_shells_le hd f N))
      (one_div_nonneg.mpr hδ0.le)
  refine (mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul hr_sum hI_sum
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg _) _) _)
    (Real.rpow_nonneg (one_div_nonneg.mpr (sub_pos.mpr hr_lt).le) _))) hA_nn).trans_eq ?_
  dsimp [F, A, r, d]; rw [dyadicConst_def]; ring

/-- Boundary `δ = 1` dyadic oscillation bound: for `x : C(Set.Icc a b, ℝ)` and `1 < γ`,
`|x t - x s|` is bounded by `((γ - 1) / (2 ^ (γ - 1) - 1)) * |t - s| ^ (γ - 1)` times the
integral of `σ ^ (-γ) * x.modulusOfContinuity σ` over `(0, |t - s|]`. -/
theorem abs_sub_le_dyadic_delta_one {a b : ℝ} (x : C(Set.Icc a b, ℝ)) {γ : ℝ}
    (hγ : 1 < γ) (t s : Set.Icc a b)
    (hfin : ∫⁻ σ in Set.Ioc 0 |t.1 - s.1|,
      ENNReal.ofReal (σ ^ (-γ) * x.modulusOfContinuity σ) ≠ ⊤) :
    |x t - x s| ≤ ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) * |t.1 - s.1| ^ (γ - 1) *
      (∫⁻ σ in Set.Ioc 0 |t.1 - s.1|,
        ENNReal.ofReal (σ ^ (-γ) * x.modulusOfContinuity σ)).toReal := by
  let f : ℝ → ℝ≥0∞ := fun σ ↦ ENNReal.ofReal (σ ^ (-γ) * x.modulusOfContinuity σ)
  let F : ℝ → ℝ := fun d ↦
    ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) * d ^ (γ - 1) * (∫⁻ σ in Set.Ioc 0 d, f σ).toReal
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hC_nn : ∀ d : ℝ, 0 ≤ d → 0 ≤ ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) * d ^ (γ - 1) :=
    fun d hd ↦ mul_nonneg (div_nonneg hγ1.le (sub_pos.mpr
      (Real.one_lt_rpow one_lt_two hγ1)).le) (Real.rpow_nonneg hd _)
  change |x t - x s| ≤ F |t.1 - s.1|
  refine abs_sub_le_symm x t s F (mul_nonneg (hC_nn 0 le_rfl) ENNReal.toReal_nonneg) ?_
  intro u v huv hd_eq; let d : ℝ := v.1 - u.1; have hd : 0 < d := sub_pos.mpr huv
  have hfin' : ∫⁻ σ in Set.Ioc 0 d, f σ ≠ ⊤ := by simpa only [d, hd_eq] using hfin
  let Ik : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ σ in Set.Ioc (d * (2⁻¹ : ℝ) ^ (k + 1)) (d * (2⁻¹ : ℝ) ^ k), f σ
  have h_Ik_ne_top : ∀ k : ℕ, Ik k ≠ ⊤ := dyadic_shell_ne_top hd hfin'
  refine abs_sub_le_of_dyadic_sum x huv fun N ↦ ?_
  have h_term : ∀ k ∈ Finset.range N, x.modulusOfContinuity (d * (2⁻¹ : ℝ) ^ (k + 1)) ≤
      ((γ - 1) / ((2 : ℝ) ^ (γ - 1) - 1)) * d ^ (γ - 1) * (Ik k).toReal := fun k _ ↦ by
    have hpow := dyadic_shell_rpow_bound hd hγ one_pos x k
      (by simpa only [Real.rpow_one] using h_Ik_ne_top k)
    simp only [div_one, Real.rpow_one] at hpow
    have h2le1 : ((2 : ℝ) ^ (-(γ - 1))) ^ k ≤ 1 := pow_le_one₀ (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ1)).le
    refine hpow.trans ?_; dsimp only [Ik, f]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ENNReal.toReal_nonneg h2le1)
      (hC_nn d hd.le)
  refine (Finset.sum_le_sum h_term).trans ?_
  rw [← Finset.mul_sum, ← ENNReal.toReal_sum fun k _ ↦ h_Ik_ne_top k]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hfin' (sum_lintegral_dyadic_shells_le hd f N)) (hC_nn d hd.le)

/-- Monotone-scale form of `abs_sub_le_dyadicConst_mul`: whenever `|t - s| ≤ H`
and `σ ↦ σ ^ (-γ) * x.modulusOfContinuity σ ^ δ` is integrable on `(0, H]` (`γ > 1`, `δ > 1`),
`|x t - x s|` is bounded by `dyadicConst γ δ * H ^ ((γ - 1) / δ)` times the `(1 / δ)`-power of
the integral over `(0, H]`. -/
theorem abs_sub_le_dyadicConst_mul_of_le {a b : ℝ} (x : C(Set.Icc a b, ℝ)) {γ δ H : ℝ}
    (hγ : 1 < γ) (hδ : 1 < δ) {t s : Set.Icc a b} (hts : |t.1 - s.1| ≤ H)
    (hfin : ∫⁻ σ in Set.Ioc 0 H,
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ≠ ⊤) :
    |x t - x s| ≤ dyadicConst γ δ * H ^ ((γ - 1) / δ) * (∫⁻ σ in Set.Ioc 0 H,
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ) := by
  have hI_le : ∫⁻ σ in Set.Ioc 0 |t.1 - s.1|,
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ≤
      ∫⁻ σ in Set.Ioc 0 H, ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) :=
    lintegral_mono_set (Set.Ioc_subset_Ioc_right hts)
  refine (abs_sub_le_dyadicConst_mul x hγ hδ t s
    (hI_le.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne).trans ?_
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hts
      (div_nonneg (sub_pos.mpr hγ).le hδ0.le)) (dyadicConst_pos hγ hδ).le)
    (Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hfin hI_le)
      (one_div_nonneg.mpr hδ0.le))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg (dyadicConst_pos hγ hδ).le
      (Real.rpow_nonneg ((abs_nonneg _).trans hts) _))

/-- Left-endpoint oscillation bound on `[a, b]` (`a < b`): for `γ > 1` and `δ > 1`, every
point `t ∈ [a, b]` satisfies
`|x t - x a| ≤ dyadicConst γ δ * (b - a) ^ ((γ - 1) / δ) * I_{b - a}^{1 / δ}`. -/
theorem abs_sub_eval_left_le_dyadic {a b : ℝ} (hab : a < b) (x : C(Set.Icc a b, ℝ))
    {γ δ : ℝ} (hγ : 1 < γ) (hδ : 1 < δ) (t : Set.Icc a b)
    (hfin : ∫⁻ σ in Set.Ioc 0 (b - a),
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ≠ ⊤) :
    |x t - x ⟨a, Set.left_mem_Icc.mpr hab.le⟩| ≤
      dyadicConst γ δ * (b - a) ^ ((γ - 1) / δ) *
        (∫⁻ σ in Set.Ioc 0 (b - a),
          ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ) :=
  abs_sub_le_dyadicConst_mul_of_le x hγ hδ
    (by rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]; exact sub_le_sub_right t.2.2 a) hfin

/-- Supremum-norm bound on `C(Set.Icc a b, ℝ)` (`a < b`) for functions vanishing at `a`. -/
theorem norm_le_dyadic_of_eval_left_eq_zero {a b : ℝ} (hab : a < b) (x : C(Set.Icc a b, ℝ))
    {γ δ : ℝ} (hγ : 1 < γ) (hδ : 1 < δ) (hx : x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = 0)
    (hfin : ∫⁻ σ in Set.Ioc 0 (b - a),
      ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ) ≠ ⊤) :
    ‖x‖ ≤ dyadicConst γ δ * (b - a) ^ ((γ - 1) / δ) *
      (∫⁻ σ in Set.Ioc 0 (b - a),
        ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ) := by
  have hC : 0 ≤ dyadicConst γ δ * (b - a) ^ ((γ - 1) / δ) *
      (∫⁻ σ in Set.Ioc 0 (b - a),
        ENNReal.ofReal (σ ^ (-γ) * (x.modulusOfContinuity σ) ^ δ)).toReal ^ (1 / δ) :=
    mul_nonneg (mul_nonneg (dyadicConst_pos hγ hδ).le
      (Real.rpow_nonneg (sub_pos.mpr hab).le _)) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine (ContinuousMap.norm_le x hC).mpr fun t ↦ ?_
  simpa [Real.norm_eq_abs, hx] using abs_sub_eval_left_le_dyadic hab x hγ hδ t hfin

/-- Integral-Hölder supremum-norm bound on `[0, T]` (`0 < T`) for `0 < α < β` and `x 0 = 0`. -/
theorem norm_le_holderDyadic_of_eval_zero {T : ℝ} (hT : 0 < T) (x : C(Set.Icc 0 T, ℝ))
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hx : x ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = 0)
    (hfin : ∫⁻ σ in Set.Ioc 0 T,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) ≠ ⊤) :
    ‖x‖ ≤ holderDyadicConst α β * T ^ α *
      (∫⁻ σ in Set.Ioc 0 T,
        ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))).toReal ^
          (α / β) := by
  have hβ : 0 < β := hα.trans hαβ
  have h := norm_le_dyadic_of_eval_left_eq_zero hT x (by linarith : 1 < β + 1)
    ((one_lt_div hα).mpr hαβ) hx (by simpa [sub_zero] using hfin)
  rwa [dyadicConst_eq_holderDyadicConst hα hαβ, sub_zero,
    show (β + 1 - 1) / (β / α) = α by field_simp; ring,
    show 1 / (β / α) = α / β by field_simp] at h

/-- Direct `β = ∞` Hölder oscillation bound: if `x.modulusOfContinuity σ / σ ^ α ≤ M` on
`Set.Ioc 0 |t - s|` for `α > 0`, then `|x t - x s| ≤ (|t - s| ^ α / (2 ^ α - 1)) * M`. -/
theorem abs_sub_le_holderInfty_mul {a b : ℝ} (x : C(Set.Icc a b, ℝ)) {α : ℝ} (hα : 0 < α)
    (M : ℝ) (t s : Set.Icc a b)
    (hM : ∀ σ ∈ Set.Ioc 0 |t.1 - s.1|, x.modulusOfContinuity σ / σ ^ α ≤ M) :
    |x t - x s| ≤ (|t.1 - s.1| ^ α / ((2 : ℝ) ^ α - 1)) * M := by
  let F : ℝ → ℝ := fun d ↦ (d ^ α / ((2 : ℝ) ^ α - 1)) * M
  change |x t - x s| ≤ F |t.1 - s.1|
  refine abs_sub_le_symm x t s F (by simp [F, hα.ne']) ?_
  intro u v huv hd_eq; let d := v.1 - u.1; have hd : 0 < d := sub_pos.mpr huv
  have hM' : ∀ σ ∈ Set.Ioc 0 d, x.modulusOfContinuity σ / σ ^ α ≤ M := by
    simpa only [d, hd_eq] using hM
  have hM_nn : 0 ≤ M := (div_nonneg (x.modulusOfContinuity_nonneg d)
    (Real.rpow_pos_of_pos hd α).le).trans (hM' d ⟨hd, le_rfl⟩)
  refine abs_sub_le_of_dyadic_sum x huv fun N ↦ ?_
  let r := (2 : ℝ) ^ (-α); have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have h_term : ∀ k ∈ Finset.range N,
      x.modulusOfContinuity (d * (2⁻¹ : ℝ) ^ (k + 1)) ≤ M * d ^ α * r * r ^ k := fun k _ ↦ by
    let ak := d * (2⁻¹ : ℝ) ^ (k + 1); have hak : 0 < ak := mul_pos hd (pow_pos (by norm_num) _)
    have hω := (div_le_iff₀ (Real.rpow_pos_of_pos hak α)).mp
      (hM' ak ⟨hak, mul_le_of_le_one_right hd.le (pow_le_one₀ (by norm_num) (by norm_num))⟩)
    refine hω.trans_eq ?_
    rw [show ak = d * (2⁻¹ : ℝ) ^ (k + 1) from rfl,
      Real.mul_rpow hd.le (pow_nonneg (by norm_num) _), ← Real.rpow_natCast (2⁻¹ : ℝ) (k + 1),
      ← Real.rpow_mul (by norm_num), mul_comm ((k + 1 : ℕ) : ℝ) α, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, pow_succ]
    dsimp [r]; ring
  refine (Finset.sum_le_sum h_term).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hgeom : (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le N)) (sub_pos.mpr hr_lt).le
  refine (mul_le_mul_of_nonneg_left hgeom
    (mul_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg hd.le α)) hr_pos.le)).trans_eq ?_
  have h2α : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα)
  have h2α_ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
  rw [show r = ((2 : ℝ) ^ α)⁻¹ from Real.rpow_neg zero_le_two α]; dsimp [F, d]; field_simp

/-- Direct `β = ∞` Hölder supremum-norm bound on `[0, T]` (`0 < T`) for `x 0 = 0`. -/
theorem norm_le_holderInfty_of_eval_zero {T : ℝ} (hT : 0 < T) (x : C(Set.Icc 0 T, ℝ))
    {α : ℝ} (hα : 0 < α) (hx : x ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = 0)
    (hbdd : BddAbove ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T)) :
    ‖x‖ ≤ (T ^ α / ((2 : ℝ) ^ α - 1)) *
      sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T) := by
  let M := sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T)
  have hM_nn : 0 ≤ M := (div_nonneg (x.modulusOfContinuity_nonneg T)
    (Real.rpow_pos_of_pos hT α).le).trans (le_csSup hbdd ⟨T, ⟨hT, le_rfl⟩, rfl⟩)
  have h2α : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα)
  refine (ContinuousMap.norm_le x
    (mul_nonneg (div_nonneg (Real.rpow_nonneg hT.le α) h2α.le) hM_nn)).mpr fun t ↦ ?_
  let s0 : Set.Icc 0 T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  have hd_le : |t.1 - s0.1| ≤ T := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1), sub_zero]; exact t.2.2
  have hpt := abs_sub_le_holderInfty_mul x hα M t s0
    fun σ hσ ↦ le_csSup hbdd ⟨σ, Set.Ioc_subset_Ioc_right hd_le hσ, rfl⟩
  rw [hx, sub_zero] at hpt; rw [Real.norm_eq_abs]; exact hpt.trans (by gcongr)

/-- On `[a, b]` (`a ≤ b`), the modulus of continuity `σ ↦ x.modulusOfContinuity σ` is continuous on
`Set.Ici 0`. -/
theorem continuousOn_modulusOfContinuity {a b : ℝ} (hab : a ≤ b) (x : C(Set.Icc a b, ℝ)) :
    ContinuousOn (fun σ ↦ x.modulusOfContinuity σ) (Set.Ici 0) := by
  intro σ₀ hσ₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.tendsto_nhds_nhds.mp x.tendsto_modulusOfContinuity_zero ε hε
  refine ⟨δ, hδ, fun σ hσ hdist ↦ ?_⟩
  have h_sub : |x.modulusOfContinuity σ - x.modulusOfContinuity σ₀| ≤
      x.modulusOfContinuity |σ - σ₀| := by
    rcases le_total σ₀ σ with hle | hle
    · have h1 := x.modulusOfContinuity_mono hle
      have h2 := x.modulusOfContinuity_add_le hab hσ₀ (sub_nonneg.mpr hle)
      rw [add_sub_cancel] at h2
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · have h1 := x.modulusOfContinuity_mono hle
      have h2 := x.modulusOfContinuity_add_le hab hσ (sub_nonneg.mpr hle)
      rw [add_sub_cancel] at h2
      rw [abs_sub_comm (x.modulusOfContinuity σ), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_sub_comm σ σ₀, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
  have h0 : dist |σ - σ₀| 0 < δ := by simpa [Real.dist_eq, abs_abs] using hdist
  exact h_sub.trans_lt (by
    simpa [Real.dist_eq, abs_of_nonneg (x.modulusOfContinuity_nonneg |σ - σ₀|)] using hδ_unif h0)

private lemma holderIntegrand_eq {T α β σ : ℝ} (x : C(Set.Icc 0 T, ℝ))
    (hα : 0 < α) (hσ : 0 < σ) :
    σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α) =
      σ ^ (-1 : ℝ) * (x.modulusOfContinuity σ / σ ^ α) ^ (β / α) := by
  have hω : x.modulusOfContinuity σ = (x.modulusOfContinuity σ / σ ^ α) * σ ^ α :=
    (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hσ α).ne').symm
  nth_rw 1 [hω]
  rw [Real.mul_rpow (div_nonneg (x.modulusOfContinuity_nonneg σ)
      (Real.rpow_pos_of_pos hσ α).le) (Real.rpow_pos_of_pos hσ α).le,
    ← Real.rpow_mul hσ.le, mul_div_cancel₀ β hα.ne', show -(β + 1) = -1 + (-β) by ring,
    Real.rpow_add hσ, mul_assoc, mul_left_comm (σ ^ (-β)) _ (σ ^ β), ← Real.rpow_add hσ,
    neg_add_cancel, Real.rpow_zero, mul_one]

private lemma integralHolder_dom_le {T α β₀ β : ℝ} (x : C(Set.Icc 0 T, ℝ))
    (hα : 0 < α) (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β)
    (hbdd : BddAbove ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T))
    (hM_nn : 0 ≤ sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T)) :
    ∫⁻ σ in Set.Ioc 0 T, ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) ≤
      ENNReal.ofReal ((sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T)) ^
        ((β - β₀) / α)) * ∫⁻ σ in Set.Ioc 0 T,
        ENNReal.ofReal (σ ^ (-(β₀ + 1)) * (x.modulusOfContinuity σ) ^ (β₀ / α)) := by
  let q := fun σ ↦ x.modulusOfContinuity σ / σ ^ α; let M := sSup (q '' Set.Ioc 0 T)
  have hβ_pos : 0 < β := hβ₀.trans_le hβ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)
  have hq_nn : 0 ≤ q σ :=
    div_nonneg (x.modulusOfContinuity_nonneg σ) (Real.rpow_pos_of_pos hσ.1 α).le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]; refine ENNReal.ofReal_le_ofReal ?_
  rw [holderIntegrand_eq x hα hσ.1, holderIntegrand_eq x hα hσ.1,
    mul_left_comm (M ^ ((β - β₀) / α)) (σ ^ (-1 : ℝ)) ((q σ) ^ (β₀ / α))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hσ.1.le _)
  have h_exp : β / α = (β - β₀) / α + β₀ / α := by ring
  rw [h_exp, Real.rpow_add' hq_nn (h_exp ▸ (div_pos hβ_pos hα).ne')]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq_nn (le_csSup hbdd ⟨σ, hσ, rfl⟩)
    (div_nonneg (sub_nonneg.mpr hβ) hα.le)) (Real.rpow_nonneg hq_nn _)

private lemma integralHolder_lower_bound {T α β₀ : ℝ} (hT : 0 < T) (x : C(Set.Icc 0 T, ℝ))
    (hα : 0 < α) (hβ₀ : 0 < β₀) (hI_ne_top : ∀ {β : ℝ}, β₀ ≤ β → ∫⁻ σ in Set.Ioc 0 T,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) ≠ ⊤)
    (hMpos : 0 < sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T) - ε <
      (∫⁻ σ in Set.Ioc 0 T,
        ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))).toReal ^
          (α / β) := by
  let q := fun σ ↦ x.modulusOfContinuity σ / σ ^ α; let M := sSup (q '' Set.Ioc 0 T)
  let c := max (M / 2) (M - ε / 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (half_pos hMpos) (le_max_left _ _)
  obtain ⟨_, ⟨σ₀, hσ₀, rfl⟩, hσ₀_gt⟩ := exists_lt_of_lt_csSup
    (⟨q T, T, ⟨hT, le_rfl⟩, rfl⟩ : (q '' Set.Ioc 0 T).Nonempty)
    (max_lt (half_lt_self hMpos) (sub_lt_self M (half_pos hε)))
  have hq_cont : ContinuousOn q (Set.Ioc 0 T) := ((continuousOn_modulusOfContinuity hT.le x).mono
    (fun _ (h : _ ∈ Set.Ioc 0 T) ↦ h.1.le : Set.Ioc 0 T ⊆ Set.Ici 0)).div
    (continuousOn_id.rpow_const fun σ hσ ↦ Or.inl hσ.1.ne')
    fun σ hσ ↦ (Real.rpow_pos_of_pos hσ.1 α).ne'
  obtain ⟨δ, hδ, hδ_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hq_cont σ₀ hσ₀) (q σ₀ - c) (sub_pos.mpr hσ₀_gt)
  let u := max (σ₀ / 2) (σ₀ - δ / 2)
  have hu_pos : 0 < u := lt_of_lt_of_le (half_pos hσ₀.1) (le_max_left _ _)
  have hu_lt : u < σ₀ := max_lt (half_lt_self hσ₀.1) (sub_lt_self σ₀ (half_pos hδ))
  have h_sub_Ioc : Set.Ioc u σ₀ ⊆ Set.Ioc 0 T := fun σ hσ ↦ ⟨hu_pos.trans hσ.1, hσ.2.trans hσ₀.2⟩
  have h_pow : Tendsto (fun β : ℝ ↦ ((σ₀ - u) / T) ^ (α / β)) atTop
      (𝓝 (((σ₀ - u) / T) ^ (0 : ℝ))) := tendsto_const_nhds.rpow
    (tendsto_const_nhds.div_atTop tendsto_id) (Or.inl (div_pos (sub_pos.mpr hu_lt) hT).ne')
  obtain ⟨β₃, hβ₃⟩ := (Metric.tendsto_atTop.mp (by simpa using h_pow.mul tendsto_const_nhds :
    Tendsto (fun β : ℝ ↦ ((σ₀ - u) / T) ^ (α / β) * c) atTop (𝓝 c))) (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨max β₀ β₃, fun β hβ ↦ ?_⟩
  have hβ_β₀ : β₀ ≤ β := (le_max_left _ _).trans hβ; have hβ_pos : 0 < β := hβ₀.trans_le hβ_β₀
  have h_int_low : ENNReal.ofReal (((σ₀ - u) / T) * c ^ (β / α)) ≤ ∫⁻ σ in Set.Ioc 0 T,
      ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α)) := by
    rw [show ENNReal.ofReal (((σ₀ - u) / T) * c ^ (β / α)) =
        ∫⁻ _ in Set.Ioc u σ₀, ENNReal.ofReal (T⁻¹ * c ^ (β / α)) by
      rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul
        (mul_nonneg (inv_nonneg.mpr hT.le) (Real.rpow_nonneg hc_pos.le _))]; congr 1; ring]
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ ?_)).trans
      (lintegral_mono_set h_sub_Ioc)
    refine ENNReal.ofReal_le_ofReal ?_; have hσ_mem := h_sub_Ioc hσ
    rw [holderIntegrand_eq x hα hσ_mem.1]
    have hq_dist := hδ_ball hσ_mem (by rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hσ.2)]; linarith [le_max_right (σ₀ / 2) (σ₀ - δ / 2), hσ.1])
    rw [Real.dist_eq, abs_lt] at hq_dist
    exact mul_le_mul (by rw [Real.rpow_neg_one]; exact inv_anti₀ hσ_mem.1 hσ_mem.2)
      (Real.rpow_le_rpow hc_pos.le (by linarith) (div_pos hβ_pos hα).le)
      (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg hσ_mem.1.le _)
  have h1 := ENNReal.toReal_mono (hI_ne_top hβ_β₀) h_int_low
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (sub_pos.mpr hu_lt).le hT.le)
     (Real.rpow_nonneg hc_pos.le _))] at h1
  have h_low : ((σ₀ - u) / T) ^ (α / β) * c ≤ _ := le_trans (by
    rw [Real.mul_rpow (div_nonneg (sub_pos.mpr hu_lt).le hT.le) (Real.rpow_nonneg hc_pos.le _),
      ← Real.rpow_mul hc_pos.le, show (β / α) * (α / β) = 1 by field_simp, Real.rpow_one])
    (Real.rpow_le_rpow (mul_nonneg (div_nonneg (sub_pos.mpr hu_lt).le hT.le)
      (Real.rpow_nonneg hc_pos.le _)) h1 (div_nonneg hα.le hβ_pos.le))
  have hl_b := hβ₃ β ((le_max_right _ _).trans hβ); rw [Real.dist_eq, abs_lt] at hl_b
  have hcm : M - ε / 2 ≤ c := le_max_right _ _; change M - ε < _; linarith

/-- Convergence of the integral-Hölder seminorm on `[0, T]` as `β → ∞`: whenever
`x : C(Set.Icc 0 T, ℝ)` lies in the integral-Hölder class for some `β₀ ≥ α` and has bounded
`α`-Hölder quotient on `(0, T]`, the `(α / β)`-root of the integral converges to
`sSup {x.modulusOfContinuity σ / σ ^ α : 0 < σ ≤ T}`. -/
theorem tendsto_integralHolderSemiNormOn_atTop {T : ℝ} (hT : 0 < T) (x : C(Set.Icc 0 T, ℝ))
    {α β₀ : ℝ} (hα : 0 < α) (hαβ₀ : α ≤ β₀)
    (hfin : ∫⁻ σ in Set.Ioc 0 T,
      ENNReal.ofReal (σ ^ (-(β₀ + 1)) * (x.modulusOfContinuity σ) ^ (β₀ / α)) ≠ ⊤)
    (hbdd : BddAbove ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T)) :
    Tendsto (fun β ↦ (∫⁻ σ in Set.Ioc 0 T,
        ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))).toReal ^ (α / β))
      atTop (𝓝 (sSup ((fun σ ↦ x.modulusOfContinuity σ / σ ^ α) '' Set.Ioc 0 T))) := by
  let q := fun σ ↦ x.modulusOfContinuity σ / σ ^ α; let M := sSup (q '' Set.Ioc 0 T)
  let I : ℝ → ℝ≥0∞ := fun β ↦
    ∫⁻ σ in Set.Ioc 0 T, ENNReal.ofReal (σ ^ (-(β + 1)) * (x.modulusOfContinuity σ) ^ (β / α))
  have hM_nn : 0 ≤ M := (div_nonneg (x.modulusOfContinuity_nonneg T)
    (Real.rpow_pos_of_pos hT α).le).trans (le_csSup hbdd ⟨T, ⟨hT, le_rfl⟩, rfl⟩)
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have hq0 : ∀ σ ∈ Set.Ioc 0 T, q σ = 0 := fun σ hσ ↦ le_antisymm
      ((le_csSup hbdd ⟨σ, hσ, rfl⟩).trans_eq hM0.symm)
      (div_nonneg (x.modulusOfContinuity_nonneg σ) (Real.rpow_pos_of_pos hσ.1 α).le)
    refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hI0 : I β = 0 := lintegral_eq_zero_of_ae_eq_zero (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hq := hq0 σ hσ; dsimp [q] at hq
      rw [holderIntegrand_eq x hα hσ.1, hq, Real.zero_rpow (div_pos hβ hα).ne', mul_zero,
        ENNReal.ofReal_zero]; rfl)
    change (I β).toReal ^ (α / β) = M
    rw [hI0, ENNReal.toReal_zero, Real.zero_rpow (div_pos hα hβ).ne', hM0]
  · have hβ₀ : 0 < β₀ := hα.trans_le hαβ₀
    have hI_le : ∀ {β : ℝ}, β₀ ≤ β → I β ≤ ENNReal.ofReal (M ^ ((β - β₀) / α)) * I β₀ :=
      fun hβ ↦ integralHolder_dom_le x hα hβ₀ hβ hbdd hM_nn
    have hI_ne_top : ∀ {β : ℝ}, β₀ ≤ β → I β ≠ ⊤ := fun hβ ↦
      ((hI_le hβ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr hfin))).ne
    let B := max 1 (I β₀).toReal
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have h_upper : Tendsto (fun β : ℝ ↦ M ^ (1 - β₀ / β) * B ^ (α / β)) atTop (𝓝 M) := by
      have h_e1 : Tendsto (fun β : ℝ ↦ 1 - β₀ / β) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_nhds.div_atTop tendsto_id)
      have h1 : Tendsto (fun β : ℝ ↦ M ^ (1 - β₀ / β)) atTop (𝓝 (M ^ (1 : ℝ))) :=
        tendsto_const_nhds.rpow h_e1 (Or.inl hMpos.ne')
      have h2 : Tendsto (fun β : ℝ ↦ B ^ (α / β)) atTop (𝓝 (B ^ (0 : ℝ))) :=
        tendsto_const_nhds.rpow (tendsto_const_nhds.div_atTop tendsto_id) (Or.inl hB_pos.ne')
      simpa using h1.mul h2
    have h_upper_le : ∀ᶠ β in atTop, (I β).toReal ^ (α / β) ≤ M ^ (1 - β₀ / β) * B ^ (α / β) := by
      filter_upwards [eventually_ge_atTop β₀] with β hβ; have hβ_pos : 0 < β := hβ₀.trans_le hβ
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hI_le hβ)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hM_nn _)] at h1
      refine (Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (div_nonneg hα.le hβ_pos.le)).trans ?_
      rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) ENNReal.toReal_nonneg, ← Real.rpow_mul hM_nn,
        show ((β - β₀) / α) * (α / β) = 1 - β₀ / β by field_simp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg (le_max_right 1 _)
        (div_nonneg hα.le hβ_pos.le)) (Real.rpow_nonneg hM_nn _)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨β₁, hβ₁⟩ := (Metric.tendsto_atTop.mp h_upper) ε hε
    obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp h_upper_le
    obtain ⟨β₃, hβ₃⟩ := eventually_atTop.mp
      (integralHolder_lower_bound hT x hα hβ₀ hI_ne_top hMpos hε)
    refine ⟨max β₁ (max β₂ β₃), fun β hβ ↦ ?_⟩
    have hu_b := hβ₁ β ((le_max_left _ _).trans hβ)
    have h_up := hβ₂ β ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
    have h_lo := hβ₃ β ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
    rw [Real.dist_eq, abs_lt] at hu_b ⊢
    change -ε < (I β).toReal ^ (α / β) - M ∧ (I β).toReal ^ (α / β) - M < ε
    constructor <;> linarith

end DyadicBounds

end Papers.arxiv_2510_05801
