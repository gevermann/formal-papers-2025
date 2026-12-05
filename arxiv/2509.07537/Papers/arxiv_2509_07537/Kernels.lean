module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Time-Domain Moving-Average Kernels and `L²(ℝ)` Embeddings for 2D fBm

This module formalizes the causal, anti-causal, and well-balanced moving-average kernels on `ℝ`
under standard Lean axioms, guarding `x_+^0` at `0` so the Brownian exponent `β = 0` (`H = 1 / 2`)
recovers indicator kernels cleanly, and embeds them into `Lp ℝ 2 (volume : Measure ℝ)` with
translation and power-scaling `L²` increment identities for `|β| < 1 / 2`.

## Main declarations

* `posPow`, `negPow`: guarded positive and negative power kernels returning `0` on nonpositive
  (resp. nonnegative) arguments, including at exponent `0`.
* `fPlus`, `fMinus`, `wbDiffKernel`, `wbSumKernel`: causal, anti-causal, anti-causal difference
  (`f_+ - f_-`), and literal sum (`f_+ + f_-`) moving-average kernels, with measurability and
  `L²(ℝ)` membership for `|β| < 1 / 2`.
* `fPlusLp`, `fMinusLp`, `wbDiffKernelLp`, `wbSumKernelLp`: bundled `Lp ℝ 2 volume` elements
  together with `β = 0` Brownian indicator identities (`fPlusLp_zero_exp_eq_indicator`,
  `wbDiffKernelLp_zero_exp_eq_two_mul_indicator`, `wbSumKernelLp_zero_exp_eq_zero`) and
  exact `L²` increment norm scaling (`norm_fPlusLp_sub_sq`, `norm_wbDiffKernelLp_sub_sq`).
-/

public section

namespace Papers.arxiv_2509_07537

open MeasureTheory Set Filter

/-! ### Guarded Signed Power Kernels -/

/-- Guarded positive power `x_+^β`, equal to `x ^ β` for `x > 0` and `0` for `x ≤ 0`. -/
noncomputable def posPow (x β : ℝ) : ℝ :=
  if 0 < x then x ^ β else 0

/-- Guarded negative power `x_-^β = (-x)_+^β`. -/
noncomputable def negPow (x β : ℝ) : ℝ :=
  posPow (-x) β

/-- Causal moving-average kernel `f_+(x; t, β) = (t - x)_+^β - (-x)_+^β`. -/
noncomputable def fPlus (x t β : ℝ) : ℝ :=
  posPow (t - x) β - posPow (-x) β

/-- Anti-causal moving-average kernel `f_-(x; t, β) = (t - x)_-^β - (-x)_-^β`. -/
noncomputable def fMinus (x t β : ℝ) : ℝ :=
  negPow (t - x) β - negPow (-x) β

/-- Well-balanced difference kernel `f_+(x; t, β) - f_-(x; t, β)`. -/
noncomputable def wbDiffKernel (x t β : ℝ) : ℝ :=
  fPlus x t β - fMinus x t β

/-- Well-balanced literal sum kernel `f_+(x; t, β) + f_-(x; t, β)`. -/
noncomputable def wbSumKernel (x t β : ℝ) : ℝ :=
  fPlus x t β + fMinus x t β

theorem posPow_def (x β : ℝ) : posPow x β = if 0 < x then x ^ β else 0 := by rfl

theorem negPow_def (x β : ℝ) : negPow x β = posPow (-x) β := by rfl

theorem fPlus_def (x t β : ℝ) : fPlus x t β = posPow (t - x) β - posPow (-x) β := by rfl

theorem fMinus_def (x t β : ℝ) : fMinus x t β = negPow (t - x) β - negPow (-x) β := by rfl

theorem wbDiffKernel_def (x t β : ℝ) :
    wbDiffKernel x t β = fPlus x t β - fMinus x t β := by rfl

theorem wbSumKernel_def (x t β : ℝ) :
    wbSumKernel x t β = fPlus x t β + fMinus x t β := by rfl

@[simp]
theorem posPow_of_pos {x : ℝ} (hx : 0 < x) (β : ℝ) : posPow x β = x ^ β :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem posPow_of_nonpos {x : ℝ} (hx : x ≤ 0) (β : ℝ) : posPow x β = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

theorem posPow_zero (β : ℝ) : posPow 0 β = 0 :=
  posPow_of_nonpos le_rfl β

theorem posPow_nonneg (x β : ℝ) : 0 ≤ posPow x β := by
  rw [posPow_def]
  split_ifs with hx
  · exact Real.rpow_nonneg hx.le β
  · exact le_rfl

theorem posPow_mul_pos {c : ℝ} (hc : 0 < c) (x β : ℝ) :
    posPow (c * x) β = c ^ β * posPow x β := by
  rw [posPow_def, posPow_def]
  split_ifs with h1 h2 h2
  · exact Real.mul_rpow hc.le h2.le
  · exfalso; exact h2 (pos_of_mul_pos_right h1 hc.le)
  · exfalso; exact h1 (mul_pos hc h2)
  · ring

theorem posPow_zero_exp (x : ℝ) : posPow x 0 = if 0 < x then 1 else 0 := by
  rw [posPow_def]
  split_ifs <;> simp

@[simp]
theorem negPow_of_neg {x : ℝ} (hx : x < 0) (β : ℝ) : negPow x β = (-x) ^ β :=
  posPow_of_pos (neg_pos.mpr hx) β

@[simp]
theorem negPow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (β : ℝ) : negPow x β = 0 :=
  posPow_of_nonpos (neg_nonpos.mpr hx) β

theorem negPow_zero (β : ℝ) : negPow 0 β = 0 :=
  negPow_of_nonneg le_rfl β

theorem negPow_nonneg (x β : ℝ) : 0 ≤ negPow x β :=
  posPow_nonneg (-x) β

theorem negPow_mul_pos {c : ℝ} (hc : 0 < c) (x β : ℝ) :
    negPow (c * x) β = c ^ β * negPow x β := by
  rw [negPow_def, negPow_def, ← mul_neg]
  exact posPow_mul_pos hc (-x) β

theorem fMinus_eq_fPlus_neg (x t β : ℝ) : fMinus x t β = fPlus (-x) (-t) β := by
  rw [fMinus_def, negPow_def, negPow_def, fPlus_def]
  congr 2
  ring

@[simp]
theorem fPlus_zero_time (x β : ℝ) : fPlus x 0 β = 0 := by
  rw [fPlus_def, zero_sub, sub_self]

@[simp]
theorem fMinus_zero_time (x β : ℝ) : fMinus x 0 β = 0 := by
  rw [fMinus_def, zero_sub, sub_self]

@[simp]
theorem wbDiffKernel_zero_time (x β : ℝ) : wbDiffKernel x 0 β = 0 := by
  rw [wbDiffKernel_def, fPlus_zero_time, fMinus_zero_time, sub_zero]

@[simp]
theorem wbSumKernel_zero_time (x β : ℝ) : wbSumKernel x 0 β = 0 := by
  rw [wbSumKernel_def, fPlus_zero_time, fMinus_zero_time, add_zero]

theorem fPlus_sub_eq (x t s β : ℝ) : fPlus x t β - fPlus x s β = fPlus (x - s) (t - s) β := by
  rw [fPlus_def, fPlus_def, fPlus_def]
  have h1 : t - x = (t - s) - (x - s) := by ring
  have h2 : s - x = -(x - s) := by ring
  rw [h1, h2]
  ring

theorem fMinus_sub_eq (x t s β : ℝ) : fMinus x t β - fMinus x s β = fMinus (x - s) (t - s) β := by
  rw [fMinus_def, fMinus_def, fMinus_def]
  have h1 : t - x = (t - s) - (x - s) := by ring
  have h2 : s - x = -(x - s) := by ring
  rw [h1, h2]
  ring

theorem wbDiffKernel_sub_eq (x t s β : ℝ) :
    wbDiffKernel x t β - wbDiffKernel x s β = wbDiffKernel (x - s) (t - s) β := by
  rw [wbDiffKernel_def, wbDiffKernel_def, wbDiffKernel_def, ← fPlus_sub_eq, ← fMinus_sub_eq]
  ring

theorem fPlus_scale {c : ℝ} (hc : 0 < c) (x t β : ℝ) :
    fPlus (c * x) (c * t) β = c ^ β * fPlus x t β := by
  rw [fPlus_def, fPlus_def, ← mul_sub, ← mul_neg, posPow_mul_pos hc, posPow_mul_pos hc, mul_sub]

theorem fMinus_scale {c : ℝ} (hc : 0 < c) (x t β : ℝ) :
    fMinus (c * x) (c * t) β = c ^ β * fMinus x t β := by
  rw [fMinus_eq_fPlus_neg, fMinus_eq_fPlus_neg, ← mul_neg, ← mul_neg]
  exact fPlus_scale hc (-x) (-t) β

theorem wbDiffKernel_scale {c : ℝ} (hc : 0 < c) (x t β : ℝ) :
    wbDiffKernel (c * x) (c * t) β = c ^ β * wbDiffKernel x t β := by
  rw [wbDiffKernel_def, wbDiffKernel_def, fPlus_scale hc, fMinus_scale hc, mul_sub]

theorem wbSumKernel_scale {c : ℝ} (hc : 0 < c) (x t β : ℝ) :
    wbSumKernel (c * x) (c * t) β = c ^ β * wbSumKernel x t β := by
  rw [wbSumKernel_def, wbSumKernel_def, fPlus_scale hc, fMinus_scale hc, mul_add]

/-- At `β = 0` and `t ≥ 0`, `f_+` is the indicator of `[0, t)`. -/
theorem fPlus_zero_exp {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    fPlus x t 0 = if x ∈ Ico 0 t then 1 else 0 := by
  rw [fPlus_def, posPow_zero_exp, posPow_zero_exp]
  by_cases hx0 : x < 0
  · have htx : 0 < t - x := by linarith
    have hnx : 0 < -x := neg_pos.mpr hx0
    have hmem : x ∉ Ico 0 t := fun h ↦ not_le.mpr hx0 h.1
    simp [htx, hnx, hmem]
  · push Not at hx0
    have hnx : ¬ (0 < -x) := by linarith
    by_cases hxt : x < t
    · have htx : 0 < t - x := sub_pos.mpr hxt
      have hmem : x ∈ Ico 0 t := ⟨hx0, hxt⟩
      simp [htx, hnx, hmem]
    · have htx : ¬ (0 < t - x) := by linarith
      have hmem : x ∉ Ico 0 t := fun h ↦ hxt h.2
      simp [htx, hnx, hmem]

/-- At `β = 0` and `t ≥ 0`, `f_-` is the negative indicator of `(0, t]`. -/
theorem fMinus_zero_exp {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    fMinus x t 0 = if x ∈ Ioc 0 t then -1 else 0 := by
  rw [fMinus_def, negPow_def, negPow_def, posPow_zero_exp, posPow_zero_exp]
  by_cases hx : 0 < x <;> by_cases hxt : x ≤ t
  · simp only [Set.mem_Ioc, hx, hxt, and_self, ↓reduceIte]; split_ifs <;> linarith
  · simp only [Set.mem_Ioc, hx, hxt, and_false, ↓reduceIte]; split_ifs <;> linarith
  · simp only [Set.mem_Ioc, hx, false_and, ↓reduceIte]; split_ifs <;> linarith
  · simp only [Set.mem_Ioc, hx, false_and, ↓reduceIte]; split_ifs <;> linarith

/-- At `β = 0`, the literal sum kernel `f_+ + f_-` vanishes away from `{0, t}`. -/
theorem wbSumKernel_zero_exp_of_ne {x t : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ t) :
    wbSumKernel x t 0 = 0 := by
  rw [wbSumKernel_def, fPlus_def, fMinus_def, negPow_def, negPow_def,
    posPow_zero_exp, posPow_zero_exp, posPow_zero_exp, posPow_zero_exp]
  simp only [sub_pos, neg_neg, neg_pos]
  rcases lt_or_gt_of_ne hx0 with h0 | h0 <;> rcases lt_or_gt_of_ne hxt with ht | ht
  · split_ifs; all_goals linarith
  · split_ifs; all_goals linarith
  · split_ifs; all_goals linarith
  · split_ifs; all_goals linarith

/-- At `β = 0`, the literal sum kernel vanishes almost everywhere on `ℝ`. -/
theorem wbSumKernel_zero_exp_ae (t : ℝ) :
    (fun x ↦ wbSumKernel x t 0) =ᵐ[volume] 0 := by
  have hnull : volume ({0, t} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  have hxt : x ≠ t := fun h ↦ hx (by simp [h])
  exact wbSumKernel_zero_exp_of_ne hx0 hxt

/-- At `β = 0` and `t ≥ 0`, `f_+` equals `1_{(0, t]}` almost everywhere on `ℝ`. -/
theorem fPlus_zero_exp_ae {t : ℝ} (ht : 0 ≤ t) :
    (fun x ↦ fPlus x t 0) =ᵐ[volume] (fun x ↦ (Ioc 0 t).indicator (1 : ℝ → ℝ) x) := by
  have hnull : volume ({0, t} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  have hxt : x ≠ t := fun h ↦ hx (by simp [h])
  rw [fPlus_zero_exp ht, Set.indicator_apply]
  have hmem : (x ∈ Ico 0 t) ↔ (x ∈ Ioc 0 t) :=
    ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 hx0.symm, h.2.le⟩,
      fun h ↦ ⟨h.1.le, lt_of_le_of_ne h.2 hxt⟩⟩
  simp [hmem]

/-- At `β = 0` and `t ≥ 0`, the difference kernel equals `2 · 1_{(0, t)}` away from `{0, t}`. -/
theorem wbDiffKernel_zero_exp_of_ne {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ t) :
    wbDiffKernel x t 0 = 2 * (Ioo 0 t).indicator (1 : ℝ → ℝ) x := by
  rw [wbDiffKernel_def, fPlus_zero_exp ht, fMinus_zero_exp ht, Set.indicator_apply]
  have h1 : (x ∈ Ico 0 t) ↔ (x ∈ Ioo 0 t) :=
    ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 hx0.symm, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
  have h2 : (x ∈ Ioc 0 t) ↔ (x ∈ Ioo 0 t) :=
    ⟨fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 hxt⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩
  by_cases hx : x ∈ Ioo 0 t
  · simp [h1.mpr hx, h2.mpr hx, hx]; norm_num
  · simp [show x ∉ Ico 0 t from mt h1.mp hx, show x ∉ Ioc 0 t from mt h2.mp hx, hx]

/-- At `β = 0` and `t ≥ 0`, the difference kernel equals `2 · 1_{(0, t]}` almost everywhere. -/
theorem wbDiffKernel_zero_exp_ae {t : ℝ} (ht : 0 ≤ t) :
    (fun x ↦ wbDiffKernel x t 0) =ᵐ[volume] (fun x ↦ 2 * (Ioc 0 t).indicator (1 : ℝ → ℝ) x) := by
  have hnull : volume ({0, t} : Set ℝ) = 0 := Set.Finite.measure_zero (Set.toFinite _) volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h])
  have hxt : x ≠ t := fun h ↦ hx (by simp [h])
  rw [wbDiffKernel_zero_exp_of_ne ht hx0 hxt]
  have hmem : (x ∈ Ioo 0 t) ↔ (x ∈ Ioc 0 t) :=
    ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun h ↦ ⟨h.1, lt_of_le_of_ne h.2 hxt⟩⟩
  simp [Set.indicator_apply, hmem]

/-! ### Measurability and `L²(ℝ)` Membership of Moving-Average Kernels -/

private theorem measurable_posPow (β : ℝ) : Measurable (fun x : ℝ ↦ posPow x β) := by
  have h : (fun x : ℝ ↦ posPow x β) = fun x ↦ if x ∈ Ioi (0 : ℝ) then x ^ β else 0 := by
    ext x; rfl
  rw [h]
  exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const β) measurable_const

theorem measurable_fPlus (t β : ℝ) : Measurable (fun x : ℝ ↦ fPlus x t β) :=
  ((measurable_posPow β).comp (measurable_const.sub measurable_id)).sub
    ((measurable_posPow β).comp measurable_neg)

theorem measurable_fMinus (t β : ℝ) : Measurable (fun x : ℝ ↦ fMinus x t β) := by
  have h : (fun x : ℝ ↦ fMinus x t β) = fun x ↦ fPlus (-x) (-t) β := by
    ext x; exact fMinus_eq_fPlus_neg x t β
  rw [h]
  exact (measurable_fPlus (-t) β).comp measurable_neg

theorem measurable_wbDiffKernel (t β : ℝ) : Measurable (fun x : ℝ ↦ wbDiffKernel x t β) :=
  (measurable_fPlus t β).sub (measurable_fMinus t β)

theorem measurable_wbSumKernel (t β : ℝ) : Measurable (fun x : ℝ ↦ wbSumKernel x t β) :=
  (measurable_fPlus t β).add (measurable_fMinus t β)

private theorem integrableOn_posPow_sub_sq {β : ℝ} (hβ : -1 < 2 * β) (a L U : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (posPow (a - x) β) ^ 2) (Icc L U) volume := by
  have hint_left :
      IntegrableOn (fun x : ℝ ↦ (posPow (a - x) β) ^ 2) (Icc L (min U a)) volume := by
    rcases le_or_gt L (min U a) with hLU | hUL
    · have hbase :
          IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * β)) volume (a - min U a) (a - L) :=
        intervalIntegral.intervalIntegrable_rpow' hβ
      have hcomp :
          IntervalIntegrable (fun x : ℝ ↦ (a - x) ^ (2 * β)) volume L (min U a) := by
        simpa [sub_sub] using (hbase.comp_sub_left a).symm
      have hint_Icc :
          IntegrableOn (fun x : ℝ ↦ (a - x) ^ (2 * β)) (Icc L (min U a)) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hLU).mp hcomp
      refine hint_Icc.mono'
        (((measurable_posPow β).comp (measurable_const.sub measurable_id)).pow_const
          2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hax : 0 ≤ a - x := sub_nonneg.mpr (hx.2.trans (min_le_right U a))
      rw [Real.norm_of_nonneg (sq_nonneg _), posPow_def]
      split_ifs with h
      · rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
        have hmul : β * ((2 : ℕ) : ℝ) = 2 * β := by push_cast; ring
        rw [hmul]
      · rw [zero_pow two_ne_zero]
        exact Real.rpow_nonneg hax (2 * β)
    · simp [Icc_eq_empty_of_lt hUL]
  have hint_right : IntegrableOn (fun x : ℝ ↦ (posPow (a - x) β) ^ 2) (Ioi a) volume := by
    refine (integrableOn_zero (μ := volume) (s := Ioi a)).congr_fun ?_ measurableSet_Ioi
    intro x hx
    dsimp only
    rw [posPow_of_nonpos (sub_nonpos.mpr (le_of_lt hx)) β, zero_pow two_ne_zero]
  have hsub : Icc L U ⊆ Icc L (min U a) ∪ Ioi a := by
    intro x hx
    rcases le_or_gt x a with hxa | hax
    · exact Or.inl ⟨hx.1, le_min hx.2 hxa⟩
    · exact Or.inr hax
  exact (hint_left.union hint_right).mono_set hsub

/-- `f_+` belongs to `L²(ℝ)` whenever `|β| < 1 / 2`. -/
theorem memLp_fPlus {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fun x : ℝ ↦ fPlus x t β) 2 volume := by
  have hβ_lt : β < 1 / 2 := (abs_lt.mp hβ).2
  have hβ_gt : -1 < 2 * β := by linarith [(abs_lt.mp hβ).1]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ fPlus x t β) volume :=
    (measurable_fPlus t β).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  let R : ℝ := 2 * |t| + 2
  have hR_pos : 0 < R := by positivity
  have hint_tail : IntegrableOn (fun x : ℝ ↦ (fPlus x t β) ^ 2) (Iic (-R)) volume := by
    have hpow_Ioi : IntegrableOn (fun y : ℝ ↦ y ^ (2 * β - 2)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith : 2 * β - 2 < -1) hR_pos
    have hpow_Ici : IntegrableOn (fun y : ℝ ↦ y ^ (2 * β - 2)) (Ici R) volume := by
      refine ((integrableOn_singleton (x := R) (μ := volume)
        (f := fun y : ℝ ↦ y ^ (2 * β - 2)) (hx := by simp)).union hpow_Ioi).mono_set ?_
      intro y hy
      rcases eq_or_lt_of_le hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr hy'
    have hpow_Iic : IntegrableOn (fun x : ℝ ↦ (-x) ^ (2 * β - 2)) (Iic (-R)) volume := by
      have hpre : (Neg.neg ⁻¹' Ici R : Set ℝ) = Iic (-R) := by
        ext x; simp [le_neg]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun y : ℝ ↦ y ^ (2 * β - 2))
        (s := Ici R)
      rw [hpre] at hmp
      exact hmp.mpr hpow_Ici
    let C : ℝ := (|β| * |t|) ^ 2 * (2 : ℝ) ^ (2 - 2 * β)
    refine (hpow_Iic.const_mul C).mono'
      ((measurable_fPlus t β).pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hx_le : x ≤ -R := hx
    have hnx : 2 * |t| + 2 ≤ -x := by linarith
    have hhalf_ge : 1 ≤ (-x) / 2 := by linarith [abs_nonneg t]
    have hhalf_pos : 0 < (-x) / 2 := by linarith
    have hnx_mem : -x ∈ Ici ((-x) / 2) := by simp [Set.mem_Ici]; linarith
    have htx_mem : t - x ∈ Ici ((-x) / 2) := by
      simp only [Set.mem_Ici]
      linarith [neg_abs_le t]
    have hnx_pos : 0 < -x := by linarith
    have htx_pos : 0 < t - x := by linarith [neg_abs_le t]
    have hmv :
        ‖(t - x) ^ β - (-x) ^ β‖ ≤
          (|β| * ((-x) / 2) ^ (β - 1)) * ‖(t - x) - (-x)‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun y : ℝ ↦ y ^ β)
        (fun y hy ↦ ?_) (fun y hy ↦ ?_) (convex_Ici _) hnx_mem htx_mem
      · have hy_pos : 0 < y := lt_of_lt_of_le hhalf_pos hy
        exact (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).differentiableAt
      · have hy_pos : 0 < y := lt_of_lt_of_le hhalf_pos hy
        rw [(Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).deriv, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
        have hexp : 0 ≤ 1 - β := by linarith
        rw [← neg_neg (β - 1), Real.rpow_neg hy_pos.le, Real.rpow_neg hhalf_pos.le]
        have hsub_exp : -(β - 1) = 1 - β := by ring
        rw [hsub_exp]
        exact inv_anti₀ (Real.rpow_pos_of_pos hhalf_pos _)
          (Real.rpow_le_rpow hhalf_pos.le hy hexp)
    have hsub_eq : (t - x) - (-x) = t := by ring
    have hf_eq : fPlus x t β = (t - x) ^ β - (-x) ^ β := by
      rw [fPlus_def, posPow_of_pos htx_pos, posPow_of_pos hnx_pos]
    rw [← hf_eq, hsub_eq, Real.norm_eq_abs] at hmv
    have hf_le : |fPlus x t β| ≤ |β| * |t| * ((-x) / 2) ^ (β - 1) := by
      calc
        |fPlus x t β| ≤ |β| * ((-x) / 2) ^ (β - 1) * |t| := hmv
        _ = |β| * |t| * ((-x) / 2) ^ (β - 1) := by ring
    have hrpow_sq : (((-x) / 2) ^ (β - 1)) ^ 2 = (2 : ℝ) ^ (2 - 2 * β) * (-x) ^ (2 * β - 2) := by
      have hhalf_eq : (-x) / 2 = (2 : ℝ)⁻¹ * (-x) := by ring
      rw [← Real.rpow_natCast, ← Real.rpow_mul hhalf_pos.le, hhalf_eq,
        Real.mul_rpow (by positivity) hnx_pos.le, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity)]
      have he1 : -((β - 1) * ((2 : ℕ) : ℝ)) = 2 - 2 * β := by push_cast; ring
      have he2 : (β - 1) * ((2 : ℕ) : ℝ) = 2 * β - 2 := by push_cast; ring
      rw [he1, he2]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      (fPlus x t β) ^ 2 ≤ (|β| * |t| * ((-x) / 2) ^ (β - 1)) ^ 2 := by
        rw [← sq_abs (fPlus x t β)]
        exact pow_le_pow_left₀ (abs_nonneg _) hf_le 2
      _ = (|β| * |t|) ^ 2 * (((-x) / 2) ^ (β - 1)) ^ 2 := by ring
      _ = C * (-x) ^ (2 * β - 2) := by rw [hrpow_sq]; dsimp only [C]; ring
  have hint_mid : IntegrableOn (fun x : ℝ ↦ (fPlus x t β) ^ 2) (Icc (-R) (max t 0)) volume := by
    have h1 := (integrableOn_posPow_sub_sq hβ_gt t (-R) (max t 0)).const_mul 2
    have h2 := (integrableOn_posPow_sub_sq hβ_gt 0 (-R) (max t 0)).const_mul 2
    refine (h1.add h2).mono' ((measurable_fPlus t β).pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _), zero_sub, fPlus_def]
    nlinarith [sq_nonneg (posPow (t - x) β - posPow (-x) β),
      sq_nonneg (posPow (t - x) β + posPow (-x) β)]
  have hint_tail_pos : IntegrableOn (fun x : ℝ ↦ (fPlus x t β) ^ 2) (Ioi (max t 0)) volume := by
    refine (integrableOn_zero (μ := volume) (s := Ioi (max t 0))).congr_fun ?_ measurableSet_Ioi
    intro x hx
    have htx : t - x ≤ 0 := by linarith [lt_of_le_of_lt (le_max_left t 0) hx]
    have hnx : -x ≤ 0 := by linarith [lt_of_le_of_lt (le_max_right t 0) hx]
    dsimp only
    rw [fPlus_def, posPow_of_nonpos htx, posPow_of_nonpos hnx, sub_zero, zero_pow two_ne_zero]
  have huniv : (univ : Set ℝ) ⊆ Iic (-R) ∪ (Icc (-R) (max t 0) ∪ Ioi (max t 0)) := by
    intro x _
    rcases le_or_gt x (-R) with h1 | h1
    · exact Or.inl h1
    · rcases le_or_gt x (max t 0) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
      · exact Or.inr (Or.inr h2)
  rw [← integrableOn_univ]
  exact ((hint_tail.union (hint_mid.union hint_tail_pos)).mono_set huniv)

/-- `f_-` belongs to `L²(ℝ)` whenever `|β| < 1 / 2`. -/
theorem memLp_fMinus {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fun x : ℝ ↦ fMinus x t β) 2 volume := by
  have hEq : (fun x : ℝ ↦ fMinus x t β) = (fun x : ℝ ↦ fPlus x (-t) β) ∘ Neg.neg := by
    ext x; exact fMinus_eq_fPlus_neg x t β
  rw [hEq]
  exact (memLp_fPlus hβ (-t)).comp_measurePreserving (Measure.measurePreserving_neg volume)

/-- The difference kernel `f_+ - f_-` belongs to `L²(ℝ)` whenever `|β| < 1 / 2`. -/
theorem memLp_wbDiffKernel {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fun x : ℝ ↦ wbDiffKernel x t β) 2 volume :=
  (memLp_fPlus hβ t).sub (memLp_fMinus hβ t)

/-- The literal sum kernel `f_+ + f_-` belongs to `L²(ℝ)` whenever `|β| < 1 / 2`. -/
theorem memLp_wbSumKernel {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fun x : ℝ ↦ wbSumKernel x t β) 2 volume :=
  (memLp_fPlus hβ t).add (memLp_fMinus hβ t)

/-! ### `L²(ℝ)` Kernel Embeddings and Increment Scaling -/

/-- Causal moving-average kernel `f_+` bundled in `Lp ℝ 2 volume`. -/
noncomputable def fPlusLp (β : ℝ) (hβ : |β| < 1 / 2) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_fPlus hβ t).toLp (fun x ↦ fPlus x t β)

/-- Anti-causal moving-average kernel `f_-` bundled in `Lp ℝ 2 volume`. -/
noncomputable def fMinusLp (β : ℝ) (hβ : |β| < 1 / 2) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_fMinus hβ t).toLp (fun x ↦ fMinus x t β)

/-- Well-balanced difference kernel `f_+ - f_-` bundled in `Lp ℝ 2 volume`. -/
noncomputable def wbDiffKernelLp (β : ℝ) (hβ : |β| < 1 / 2) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_wbDiffKernel hβ t).toLp (fun x ↦ wbDiffKernel x t β)

/-- Well-balanced literal sum kernel `f_+ + f_-` bundled in `Lp ℝ 2 volume`. -/
noncomputable def wbSumKernelLp (β : ℝ) (hβ : |β| < 1 / 2) (t : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_wbSumKernel hβ t).toLp (fun x ↦ wbSumKernel x t β)

theorem coeFn_fPlusLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (fPlusLp β hβ t : ℝ → ℝ) =ᵐ[volume] fun x ↦ fPlus x t β :=
  MemLp.coeFn_toLp _

theorem coeFn_fMinusLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (fMinusLp β hβ t : ℝ → ℝ) =ᵐ[volume] fun x ↦ fMinus x t β :=
  MemLp.coeFn_toLp _

theorem coeFn_wbDiffKernelLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (wbDiffKernelLp β hβ t : ℝ → ℝ) =ᵐ[volume] fun x ↦ wbDiffKernel x t β :=
  MemLp.coeFn_toLp _

theorem coeFn_wbSumKernelLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (wbSumKernelLp β hβ t : ℝ → ℝ) =ᵐ[volume] fun x ↦ wbSumKernel x t β :=
  MemLp.coeFn_toLp _

theorem wbDiffKernelLp_eq_sub {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    wbDiffKernelLp β hβ t = fPlusLp β hβ t - fMinusLp β hβ t := by
  ext1
  filter_upwards [coeFn_wbDiffKernelLp hβ t, Lp.coeFn_sub (fPlusLp β hβ t) (fMinusLp β hβ t),
    coeFn_fPlusLp hβ t, coeFn_fMinusLp hβ t] with x hx hsub h1 h2
  rw [hx, hsub, Pi.sub_apply, h1, h2, wbDiffKernel_def]

theorem wbSumKernelLp_eq_add {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    wbSumKernelLp β hβ t = fPlusLp β hβ t + fMinusLp β hβ t := by
  ext1
  filter_upwards [coeFn_wbSumKernelLp hβ t, Lp.coeFn_add (fPlusLp β hβ t) (fMinusLp β hβ t),
    coeFn_fPlusLp hβ t, coeFn_fMinusLp hβ t] with x hx hadd h1 h2
  rw [hx, hadd, Pi.add_apply, h1, h2, wbSumKernel_def]

@[simp]
theorem fPlusLp_zero_time {β : ℝ} (hβ : |β| < 1 / 2) : fPlusLp β hβ 0 = 0 := by
  ext1
  filter_upwards [coeFn_fPlusLp hβ 0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hz
  rw [hx, hz, Pi.zero_apply, fPlus_zero_time]

@[simp]
theorem fMinusLp_zero_time {β : ℝ} (hβ : |β| < 1 / 2) : fMinusLp β hβ 0 = 0 := by
  ext1
  filter_upwards [coeFn_fMinusLp hβ 0, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hz
  rw [hx, hz, Pi.zero_apply, fMinus_zero_time]

@[simp]
theorem wbDiffKernelLp_zero_time {β : ℝ} (hβ : |β| < 1 / 2) : wbDiffKernelLp β hβ 0 = 0 := by
  rw [wbDiffKernelLp_eq_sub, fPlusLp_zero_time, fMinusLp_zero_time, sub_zero]

@[simp]
theorem wbSumKernelLp_zero_time {β : ℝ} (hβ : |β| < 1 / 2) : wbSumKernelLp β hβ 0 = 0 := by
  rw [wbSumKernelLp_eq_add, fPlusLp_zero_time, fMinusLp_zero_time, add_zero]

/-- At `β = 0` (`H = 1 / 2`), the literal sum kernel vanishes as an `L²(ℝ)` element. -/
theorem wbSumKernelLp_zero_exp_eq_zero (t : ℝ) :
    wbSumKernelLp 0 (by norm_num) t = 0 := by
  ext1
  filter_upwards [coeFn_wbSumKernelLp (β := 0) (by norm_num) t, wbSumKernel_zero_exp_ae t,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx h0 hz
  rw [hx, h0, hz]

/-- At `β = 0` and `t ≥ 0`, `fPlusLp` equals the indicator of `(0, t]` in `L²(ℝ)`. -/
theorem fPlusLp_zero_exp_eq_indicator {t : ℝ} (ht : 0 ≤ t) :
    fPlusLp 0 (by norm_num) t =
      indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ) := by
  ext1
  filter_upwards [coeFn_fPlusLp (β := 0) (by norm_num) t, fPlus_zero_exp_ae ht,
    indicatorConstLp_coeFn (p := 2) (s := Ioc 0 t) (c := (1 : ℝ))] with x hx hae hind
  rw [hx, hae, hind, Set.indicator_apply, Set.indicator_apply]
  simp

/-- At `β = 0` and `t ≥ 0`, `wbDiffKernelLp` equals `2 • 1_{(0, t]}` in `L²(ℝ)`. -/
theorem wbDiffKernelLp_zero_exp_eq_two_mul_indicator {t : ℝ} (ht : 0 ≤ t) :
    wbDiffKernelLp 0 (by norm_num) t =
      (2 : ℝ) •
        indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ) := by
  ext1
  filter_upwards [coeFn_wbDiffKernelLp (β := 0) (by norm_num) t, wbDiffKernel_zero_exp_ae ht,
    Lp.coeFn_smul (2 : ℝ)
      (indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc measure_Ioc_lt_top.ne (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (s := Ioc 0 t) (c := (1 : ℝ))] with x hx hae hsmul hind
  rw [hx, hae, hsmul, Pi.smul_apply, smul_eq_mul, hind, Set.indicator_apply, Set.indicator_apply]
  simp

private theorem norm_sq_toLp_eq_integral {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private theorem integral_fPlus_sq_scale (β : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, (fPlus x c β) ^ 2 = c ^ (2 * β + 1) * ∫ x : ℝ, (fPlus x 1 β) ^ 2 := by
  have hcomp := Measure.integral_comp_mul_left (fun x : ℝ ↦ (fPlus x c β) ^ 2) c
  have hrew : (fun x : ℝ ↦ (fPlus (c * x) c β) ^ 2) =
      fun x : ℝ ↦ c ^ (2 * β) * (fPlus x 1 β) ^ 2 := by
    ext x
    have h1 : fPlus (c * x) c β = fPlus (c * x) (c * 1) β := by rw [mul_one]
    rw [h1, fPlus_scale hc, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    push_cast
    ring_nf
  rw [hrew, integral_const_mul, abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hcomp
  have heq : ∫ x : ℝ, (fPlus x c β) ^ 2 = c * (c ^ (2 * β) * ∫ x : ℝ, (fPlus x 1 β) ^ 2) := by
    have := congrArg (c * ·) hcomp
    simpa [← mul_assoc, mul_inv_cancel₀ hc.ne'] using this.symm
  rw [heq, ← mul_assoc, mul_comm c (c ^ (2 * β)),
    show c ^ (2 * β) * c = c ^ (2 * β + 1) by rw [Real.rpow_add hc, Real.rpow_one]]

private theorem integral_wbDiffKernel_sq_scale (β : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, (wbDiffKernel x c β) ^ 2 =
      c ^ (2 * β + 1) * ∫ x : ℝ, (wbDiffKernel x 1 β) ^ 2 := by
  have hcomp := Measure.integral_comp_mul_left (fun x : ℝ ↦ (wbDiffKernel x c β) ^ 2) c
  have hrew : (fun x : ℝ ↦ (wbDiffKernel (c * x) c β) ^ 2) =
      fun x : ℝ ↦ c ^ (2 * β) * (wbDiffKernel x 1 β) ^ 2 := by
    ext x
    have h1 : wbDiffKernel (c * x) c β = wbDiffKernel (c * x) (c * 1) β := by rw [mul_one]
    rw [h1, wbDiffKernel_scale hc, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    push_cast
    ring_nf
  rw [hrew, integral_const_mul, abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hcomp
  have heq : ∫ x : ℝ, (wbDiffKernel x c β) ^ 2 =
      c * (c ^ (2 * β) * ∫ x : ℝ, (wbDiffKernel x 1 β) ^ 2) := by
    have := congrArg (c * ·) hcomp
    simpa [← mul_assoc, mul_inv_cancel₀ hc.ne'] using this.symm
  rw [heq, ← mul_assoc, mul_comm c (c ^ (2 * β)),
    show c ^ (2 * β) * c = c ^ (2 * β + 1) by rw [Real.rpow_add hc, Real.rpow_one]]

/-- Exact power-law `L²(ℝ)` increment norm for `fPlusLp`:
`‖fPlusLp β hβ t - fPlusLp β hβ s‖ ^ 2 = |t - s| ^ (2 * β + 1) * ‖fPlusLp β hβ 1‖ ^ 2`. -/
theorem norm_fPlusLp_sub_sq {β : ℝ} (hβ : |β| < 1 / 2) (t s : ℝ) :
    ‖fPlusLp β hβ t - fPlusLp β hβ s‖ ^ 2 =
      |t - s| ^ (2 * β + 1) * ‖fPlusLp β hβ 1‖ ^ 2 := by
  have hpos : 0 < 2 * β + 1 := by linarith [(abs_lt.mp hβ).1]
  wlog hst : s ≤ t generalizing t s
  · rw [norm_sub_rev, abs_sub_comm]
    exact this s t (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [hpos.ne']
  have hc : 0 < t - s := sub_pos.mpr hlt
  have hnorm2 : ‖fPlusLp β hβ 1‖ ^ 2 = ∫ x : ℝ, (fPlus x 1 β) ^ 2 :=
    norm_sq_toLp_eq_integral (memLp_fPlus hβ 1)
  have hsub_int : ‖fPlusLp β hβ t - fPlusLp β hβ s‖ ^ 2 =
      ∫ x : ℝ, (fPlus (x - s) (t - s) β) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fPlusLp β hβ t) (fPlusLp β hβ s), coeFn_fPlusLp hβ t,
      coeFn_fPlusLp hβ s] with x hx h1 h2
    rw [hx, Pi.sub_apply, h1, h2, fPlus_sub_eq, RCLike.inner_apply, conj_trivial, sq]
  rw [hsub_int, integral_sub_right_eq_self (fun x : ℝ ↦ (fPlus x (t - s) β) ^ 2) s,
    integral_fPlus_sq_scale β hc, ← hnorm2, abs_of_pos hc]

/-- Exact power-law `L²(ℝ)` increment norm for `wbDiffKernelLp`:
`‖wbDiffKernelLp β hβ t - wbDiffKernelLp β hβ s‖ ^ 2 =
|t - s| ^ (2 * β + 1) * ‖wbDiffKernelLp β hβ 1‖ ^ 2`. -/
theorem norm_wbDiffKernelLp_sub_sq {β : ℝ} (hβ : |β| < 1 / 2) (t s : ℝ) :
    ‖wbDiffKernelLp β hβ t - wbDiffKernelLp β hβ s‖ ^ 2 =
      |t - s| ^ (2 * β + 1) * ‖wbDiffKernelLp β hβ 1‖ ^ 2 := by
  have hpos : 0 < 2 * β + 1 := by linarith [(abs_lt.mp hβ).1]
  wlog hst : s ≤ t generalizing t s
  · rw [norm_sub_rev, abs_sub_comm]
    exact this s t (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [hpos.ne']
  have hc : 0 < t - s := sub_pos.mpr hlt
  have hnorm2 : ‖wbDiffKernelLp β hβ 1‖ ^ 2 = ∫ x : ℝ, (wbDiffKernel x 1 β) ^ 2 :=
    norm_sq_toLp_eq_integral (memLp_wbDiffKernel hβ 1)
  have hsub_int : ‖wbDiffKernelLp β hβ t - wbDiffKernelLp β hβ s‖ ^ 2 =
      ∫ x : ℝ, (wbDiffKernel (x - s) (t - s) β) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wbDiffKernelLp β hβ t) (wbDiffKernelLp β hβ s),
      coeFn_wbDiffKernelLp hβ t, coeFn_wbDiffKernelLp hβ s] with x hx h1 h2
    rw [hx, Pi.sub_apply, h1, h2, wbDiffKernel_sub_eq, RCLike.inner_apply, conj_trivial, sq]
  rw [hsub_int, integral_sub_right_eq_self (fun x : ℝ ↦ (wbDiffKernel x (t - s) β) ^ 2) s,
    integral_wbDiffKernel_sq_scale β hc, ← hnorm2, abs_of_pos hc]

end Papers.arxiv_2509_07537
