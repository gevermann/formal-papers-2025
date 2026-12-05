module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2503_16230.PeriodicBlocks

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Laplace Kernel Representations of Long-Range Spin Interactions

This module derives the Laplace integral representation for the inverse power-law interaction
`x ^ (-p)`, periodic arithmetic-progression `p`-series, and the exact Laplace integral formula
for the `h`-periodic energy per site `e(h)` (`periodicEnergyPerSite`) in terms of `Real.tanh`.

## Main declarations

* `integrableOn_rpow_exp_neg`, `inv_rpow_eq_integral`, `one_div_rpow_eq_integral`: Laplace
  integral representation `x ^ (-p) = (Real.Gamma p)⁻¹ * ∫ α in Ioi 0, α ^ (p - 1) * exp (-α * x)`.
* `integrableOn_rpow_exp_div_one_sub`, `tsum_inv_add_mul_eq_integral`: integrability and
  Laplace integral of `∑' m : ℕ, 1 / (d + m * N) ^ p` for `1 < p`, `0 < d`, `0 < N`.
* `integrableOn_periodic_tanh_kernel`: integrability of the `tanh` Laplace kernel for `1 < p`.
* `periodicEnergyPerSite_eq_integral`: closed-form Laplace integral formula for `e(h)`.

## Source correspondence

* Compiled lines 236–247 and 385–397 of `BraCar.tex`
  (`arXiv:2503.16230v1`): Laplace kernel representation and periodic energy per site `e(h)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

open MeasureTheory ProbabilityTheory Set

/-! ### Laplace integral of `x ^ (-p)` and periodic arithmetic progressions -/

/-- Integrability of `α ^ (p - 1) * Real.exp (-α * x)` on `(0, ∞)` for `0 < p` and `0 < x`. -/
theorem integrableOn_rpow_exp_neg {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * Real.exp (-α * x)) (Ioi 0) := by
  have hGamma : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (p - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hp
  have hcomp : IntegrableOn (fun α : ℝ ↦ Real.exp (-(x * α)) * (x * α) ^ (p - 1)) (Ioi 0) := by
    rwa [← mul_zero x, ← integrableOn_Ioi_comp_mul_left_iff _ _ hx] at hGamma
  refine (hcomp.const_mul (x ^ (1 - p))).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α (hα : 0 < α) ↦ ?_)
  dsimp only
  rw [Real.mul_rpow hx.le hα.le]
  have hxp : x ^ (1 - p) * x ^ (p - 1) = 1 := by
    rw [← Real.rpow_add hx, sub_add_sub_cancel, sub_self, Real.rpow_zero]
  calc x ^ (1 - p) * (Real.exp (-(x * α)) * (x ^ (p - 1) * α ^ (p - 1)))
      = (x ^ (1 - p) * x ^ (p - 1)) * (α ^ (p - 1) * Real.exp (-α * x)) := by
        rw [neg_mul, mul_comm α x]; ring
    _ = α ^ (p - 1) * Real.exp (-α * x) := by rw [hxp, one_mul]

/-- Laplace integral representation
`x ^ (-p) = (Real.Gamma p)⁻¹ * ∫ α in Ioi 0, α ^ (p - 1) * exp (-α * x)`. -/
theorem inv_rpow_eq_integral {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    x ^ (-p) = (Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * x) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hx
  have hcongr : (∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * x)) =
      (1 / x) ^ p * Real.Gamma p := by
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun α _ ↦ ?_
    rw [neg_mul, mul_comm α x]
  rw [hcongr, one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le]
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  field_simp

/-- Unfolding variant for `1 / x ^ p` as a Laplace integral. -/
theorem one_div_rpow_eq_integral {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    1 / x ^ p = (Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * x) := by
  rw [one_div, ← Real.rpow_neg hx.le, inv_rpow_eq_integral hx hp]

private theorem one_sub_exp_neg_ge_near_zero {N α : ℝ} (hN : 0 < N) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    N * Real.exp (-N) * α ≤ 1 - Real.exp (-α * N) := by
  have h1 : α * N + 1 ≤ Real.exp (α * N) := Real.add_one_le_exp (α * N)
  have h2 : α * N * Real.exp (-(α * N)) ≤ 1 - Real.exp (-(α * N)) := by
    have hexp : 0 < Real.exp (-(α * N)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right (by linarith : α * N ≤ Real.exp (α * N) - 1) hexp.le
    rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hmono : Real.exp (-N) ≤ Real.exp (-(α * N)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : N * Real.exp (-N) * α ≤ α * N * Real.exp (-(α * N)) := by
    calc N * Real.exp (-N) * α = (α * N) * Real.exp (-N) := by ring
      _ ≤ (α * N) * Real.exp (-(α * N)) := by
          apply mul_le_mul_of_nonneg_left hmono
          nlinarith
  rw [neg_mul]
  linarith

/-- Integrability of `α ^ (p - 1) * exp (-α * d) / (1 - exp (-α * N))` on `(0, ∞)` for `1 < p`,
`0 < d`, and `0 < N`. -/
theorem integrableOn_rpow_exp_div_one_sub {p d N : ℝ} (hp : 1 < p) (hd : 0 < d) (hN : 0 < N) :
    IntegrableOn (fun α : ℝ ↦ α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N)))
      (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hmeas : AEStronglyMeasurable
        (fun α : ℝ ↦ α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N)))
        (volume.restrict (Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      have hcont : ContinuousOn (fun α : ℝ ↦ α ^ (p - 1)) (Ioc 0 1) :=
        continuousOn_id.rpow_const fun α hα ↦ Or.inl hα.1.ne'
      refine (hcont.mul (continuous_id.neg.mul continuous_const).rexp.continuousOn).div
        (continuous_const.sub (continuous_id.neg.mul continuous_const).rexp).continuousOn
        fun α hα ↦ ?_
      have hpos : 0 < α * N := mul_pos hα.1 hN
      rw [neg_mul]
      exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)).ne'
    have hdom : IntegrableOn (fun α : ℝ ↦ (Real.exp N / N) * α ^ (p - 2)) (Ioc 0 1) := by
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      refine ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < p - 2))).const_mul _
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun α hα ↦ ?_))
    have hden : N * Real.exp (-N) * α ≤ 1 - Real.exp (-α * N) :=
      one_sub_exp_neg_ge_near_zero hN hα.1 hα.2
    have hden_pos : 0 < N * Real.exp (-N) * α := mul_pos (mul_pos hN (Real.exp_pos _)) hα.1
    have hexp_le : Real.exp (-α * d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα.1])
    have hrpow : α ^ (p - 1) / α = α ^ (p - 2) := by
      nth_rw 2 [← Real.rpow_one α]
      rw [← Real.rpow_sub hα.1]
      congr 1; ring
    have hnum_nonneg : 0 ≤ α ^ (p - 1) * Real.exp (-α * d) :=
      mul_nonneg (Real.rpow_nonneg hα.1.le _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (hden_pos.trans_le hden).le)]
    calc α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N))
        ≤ (α ^ (p - 1) * 1) / (N * Real.exp (-N) * α) :=
          div_le_div₀ (mul_nonneg (Real.rpow_nonneg hα.1.le _) zero_le_one)
            (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hα.1.le _)) hden_pos hden
      _ = (1 / (N * Real.exp (-N))) * (α ^ (p - 1) / α) := by ring
      _ = (Real.exp N / N) * α ^ (p - 2) := by
          rw [hrpow, Real.exp_neg]
          field_simp
  · have hmeas : AEStronglyMeasurable
        (fun α : ℝ ↦ α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N)))
        (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hcont : ContinuousOn (fun α : ℝ ↦ α ^ (p - 1)) (Ioi 1) :=
        continuousOn_id.rpow_const fun α hα ↦ Or.inl (zero_lt_one.trans hα).ne'
      refine (hcont.mul (continuous_id.neg.mul continuous_const).rexp.continuousOn).div
        (continuous_const.sub (continuous_id.neg.mul continuous_const).rexp).continuousOn
        fun α hα ↦ ?_
      have hpos : 0 < α * N := mul_pos (zero_lt_one.trans hα) hN
      rw [neg_mul]
      exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)).ne'
    have hdom : IntegrableOn
        (fun α : ℝ ↦ (1 - Real.exp (-N))⁻¹ * (α ^ (p - 1) * Real.exp (-α * d))) (Ioi 1) :=
      ((integrableOn_rpow_exp_neg (by linarith) hd).mono_set
        (Ioi_subset_Ioi zero_le_one)).const_mul _
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun α hα ↦ ?_))
    have hα1 : (1 : ℝ) < α := hα
    have h1N : 0 < 1 - Real.exp (-N) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hN))
    have hden : 1 - Real.exp (-N) ≤ 1 - Real.exp (-α * N) := by
      have : Real.exp (-α * N) ≤ Real.exp (-N) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    have hnum_nonneg : 0 ≤ α ^ (p - 1) * Real.exp (-α * d) :=
      mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hα1).le _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (h1N.trans_le hden).le)]
    calc α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N))
        ≤ α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-N)) :=
          div_le_div_of_nonneg_left hnum_nonneg h1N hden
      _ = (1 - Real.exp (-N))⁻¹ * (α ^ (p - 1) * Real.exp (-α * d)) := by rw [div_eq_inv_mul]

/-- Laplace integral representation of a periodic arithmetic-progression `p`-series. -/
theorem tsum_inv_add_mul_eq_integral {p d N : ℝ} (hp : 1 < p) (hd : 0 < d) (hN : 0 < N) :
    (∑' m : ℕ, 1 / (d + m * N) ^ p) =
      (Real.Gamma p)⁻¹ *
        ∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N)) := by
  let F : ℕ → ℝ → ℝ := fun m α ↦ α ^ (p - 1) * Real.exp (-α * (d + m * N))
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Ioi 0) :=
    fun m ↦ integrableOn_rpow_exp_neg (by linarith) (by positivity)
  have hF_val : ∀ m : ℕ, (∫ α : ℝ in Ioi 0, F m α) = Real.Gamma p * (1 / (d + m * N) ^ p) := by
    intro m
    have hpos : 0 < d + m * N := by positivity
    have h := one_div_rpow_eq_integral hpos (by linarith : 0 < p)
    have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < p)).ne'
    calc (∫ α : ℝ in Ioi 0, F m α)
        = Real.Gamma p * ((Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0, F m α) := by field_simp
      _ = Real.Gamma p * (1 / (d + m * N) ^ p) := by rw [← h]
  have hs_nat : Summable (fun m : ℕ ↦ 1 / (d + m * N) ^ p) := by
    have htail_abs : Summable (fun m : ℕ ↦ 1 / |((m : ℝ) + 1)| ^ p) :=
      (Real.summable_one_div_nat_add_rpow 1 p).mpr hp
    have htail : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ p) := by
      refine htail_abs.congr fun m ↦ ?_
      rw [abs_of_pos (by positivity)]
    have h0 : Summable
        (fun m : ℕ ↦ if m = 0 then (1 / d ^ p : ℝ) else (1 / N ^ p) * (1 / (m : ℝ) ^ p)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using htail.mul_left (1 / N ^ p)
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) h0
    rcases m with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ]
      rw [one_div_mul_one_div, ← Real.mul_rpow hN.le (by positivity), one_div_le_one_div
        (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      nlinarith [hd]
  have hsum_int : Summable (fun m : ℕ ↦ ∫ α : ℝ in Ioi 0, ‖F m α‖) := by
    have heq : (fun m : ℕ ↦ ∫ α : ℝ in Ioi 0, ‖F m α‖) =
        fun m : ℕ ↦ Real.Gamma p * (1 / (d + m * N) ^ p) := by
      ext m
      rw [← hF_val m]
      refine setIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hα.le _) (Real.exp_pos _).le)]
    rw [heq]
    exact hs_nat.mul_left _
  have hhs := hasSum_integral_of_summable_integral_norm hF_int hsum_int
  have htsum_pt : ∀ α ∈ Ioi (0 : ℝ),
      (∑' m : ℕ, F m α) = α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N)) := by
    intro α hα
    have hr : Real.exp (-α * N) < 1 := by
      rw [neg_mul]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα hN))
    have hgeom : HasSum (fun m : ℕ ↦ (Real.exp (-α * N)) ^ m) (1 - Real.exp (-α * N))⁻¹ :=
      hasSum_geometric_of_lt_one (Real.exp_pos _).le hr
    have hF_geom : (fun m : ℕ ↦ F m α) =
        fun m : ℕ ↦ (α ^ (p - 1) * Real.exp (-α * d)) * (Real.exp (-α * N)) ^ m := by
      ext m
      dsimp only [F]
      rw [← Real.exp_nat_mul, ← mul_assoc, mul_assoc (α ^ (p - 1)), ← Real.exp_add]
      congr 2; ring
    rw [hF_geom, tsum_mul_left, hgeom.tsum_eq, div_eq_mul_inv]
  have hint_eq : (∫ α : ℝ in Ioi 0, ∑' m : ℕ, F m α) =
      ∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N)) :=
    setIntegral_congr_fun measurableSet_Ioi htsum_pt
  have hsum_F : HasSum (fun m : ℕ ↦ Real.Gamma p * (1 / (d + m * N) ^ p))
      (∫ α : ℝ in Ioi 0, α ^ (p - 1) * Real.exp (-α * d) / (1 - Real.exp (-α * N))) := by
    rw [← hint_eq]
    refine hhs.congr_fun fun m ↦ (hF_val m).symm
  have hG : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos (by linarith : 0 < p)).ne'
  have hmul := hsum_F.tsum_eq
  rw [tsum_mul_left] at hmul
  rw [← hmul, inv_mul_cancel_left₀ hG]

/-! ### Periodic energy per site `e(h)` and critical coupling `J_p` -/

private theorem stateOfBlocks_hh_intCast {h : ℕ} (hh : 0 < h) (j : ℤ) :
    stateOfBlocks [h, h] (j : ZMod [h, h].sum) = decide (j % (2 * h : ℤ) < h) := by
  have hsum : [h, h].sum = 2 * h := by simp; ring
  let r : ℕ := (j % (2 * h : ℤ)).toNat
  have hr_mod : (r : ℤ) = j % (2 * h : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hr_lt : r < 2 * h := by
    have hlt : j % (2 * h : ℤ) < (2 * h : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    omega
  have hj_cast : (j : ZMod [h, h].sum) = (r : ZMod [h, h].sum) := by
    rw [← Int.cast_natCast r, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    refine ⟨-(j / (2 * h : ℤ)), ?_⟩
    rw [hsum, hr_mod]
    push_cast
    linarith [Int.emod_add_mul_ediv j (2 * h : ℤ)]
  rw [hj_cast]
  have hhh := stateOfBlocks_hh_apply hh ⟨r, hr_lt⟩
  simp only at hhh
  rw [hhh]
  congr 1
  exact propext (by omega)

private theorem isingSpin_hh_add_half {h : ℕ} (hh : 0 < h) (j : ℤ) :
    isingSpin (stateOfBlocks [h, h] ((j + h : ℤ) : ZMod [h, h].sum)) =
      -isingSpin (stateOfBlocks [h, h] (j : ZMod [h, h].sum)) := by
  rw [stateOfBlocks_hh_intCast hh (j + h), stateOfBlocks_hh_intCast hh j]
  have h2h : (0 : ℤ) < 2 * h := by positivity
  have hmod1 : (j + h) % (2 * h : ℤ) =
      if j % (2 * h : ℤ) < h then j % (2 * h : ℤ) + h else j % (2 * h : ℤ) - h := by
    have h0 := Int.emod_nonneg j h2h.ne'
    have hlt := Int.emod_lt_of_pos j h2h
    split_ifs with hj
    · have : (j + h) % (2 * h : ℤ) = (j % (2 * h : ℤ) + h) % (2 * h : ℤ) := by
        simp [Int.add_emod]
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    · have : (j + h) % (2 * h : ℤ) = (j % (2 * h : ℤ) + h) % (2 * h : ℤ) := by
        simp [Int.add_emod]
      rw [this]
      have hsub : j % (2 * h : ℤ) + h = (j % (2 * h : ℤ) - h) + 2 * h := by ring
      rw [hsub, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod1]
  split_ifs with hj
  · have hnot : ¬ (j % (2 * h : ℤ) + h < h) := by
      have := Int.emod_nonneg j h2h.ne'
      omega
    rw [decide_eq_false hnot, decide_eq_true hj, isingSpin_false, isingSpin_true]
  · have hlt : j % (2 * h : ℤ) - h < h := by
      have := Int.emod_lt_of_pos j h2h
      omega
    rw [decide_eq_true hlt, decide_eq_false hj, isingSpin_true, isingSpin_false, neg_neg]

private theorem summable_int_ne_zero_inv_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ p) := by
  have hs : Summable (fun k : ℤ ↦ |(k : ℝ)| ^ (-p)) := Real.summable_abs_int_rpow hp
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hs
  split_ifs with h
  · positivity
  · rw [one_div, ← Real.rpow_neg (abs_nonneg _)]

private theorem tsum_int_ne_zero_inv_rpow_eq {p : ℝ} (hp : 1 < p) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ p) =
      2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := by
  have hs := summable_int_ne_zero_inv_rpow hp
  have hnat := hs.hasSum.nat_add_neg
  simp only [↓reduceIte, add_zero] at hnat
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hnat
  simp only [Nat.cast_zero, neg_zero, ↓reduceIte, add_zero, sub_zero] at hnat
  have hcongr : HasSum (fun n : ℕ ↦ 2 * (1 / ((n + 1 : ℝ) ^ p)))
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / |(k : ℝ)| ^ p) := by
    refine hnat.congr_fun fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (if ((n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ)
        else 1 / |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ p) = 1 / ((n + 1 : ℝ) ^ p) := by
      split_ifs with h
      · omega
      · push_cast; rw [abs_of_pos hpos]
    have h2 : (if -((n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ)
        else 1 / |((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| ^ p) = 1 / ((n + 1 : ℝ) ^ p) := by
      split_ifs with h
      · omega
      · push_cast; rw [abs_neg, abs_of_pos hpos]
    rw [h1, h2]; ring
  rw [hcongr.tsum_eq.symm, tsum_mul_left]

private noncomputable def negSiteEquiv (h : ℕ) (hh : 0 < h) :
    Fin h × ℤ ≃ {j : ℤ // (h : ℤ) ≤ j % (2 * h : ℤ)} where
  toFun q := ⟨(2 * q.2 + 1) * h + q.1.val, by
    have h2h : (0 : ℤ) < 2 * h := by positivity
    have hr0 : (0 : ℤ) ≤ q.1.val := Nat.cast_nonneg _
    have hrh : (q.1.val : ℤ) < h := Int.ofNat_lt.mpr q.1.isLt
    have heq : (2 * q.2 + 1) * (h : ℤ) + q.1.val = (h + q.1.val) + q.2 * (2 * h : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega⟩
  invFun j :=
    let m : ℤ := j.1 / (2 * h : ℤ)
    let rem : ℤ := j.1 % (2 * h : ℤ) - h
    ⟨⟨rem.toNat, by
      have h2h : (0 : ℤ) < 2 * h := by positivity
      have hlt : j.1 % (2 * h : ℤ) < (2 * h : ℤ) := Int.emod_lt_of_pos _ h2h
      have hge : (h : ℤ) ≤ j.1 % (2 * h : ℤ) := j.2
      omega⟩, m⟩
  left_inv q := by
    obtain ⟨r, m⟩ := q
    have h2h : (0 : ℤ) < 2 * h := by positivity
    have hr0 : (0 : ℤ) ≤ r.val := Nat.cast_nonneg _
    have hrh : (r.val : ℤ) < h := Int.ofNat_lt.mpr r.isLt
    have heq : (2 * m + 1) * (h : ℤ) + r.val = (h + r.val) + m * (2 * h : ℤ) := by ring
    ext
    · dsimp only
      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · dsimp only
      rw [heq, Int.add_mul_ediv_right _ _ h2h.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  right_inv j := by
    ext
    dsimp only
    have hge : (h : ℤ) ≤ j.1 % (2 * h : ℤ) := j.2
    have htoNat : ((j.1 % (2 * h : ℤ) - h).toNat : ℤ) = j.1 % (2 * h : ℤ) - h :=
      Int.toNat_of_nonneg (by omega)
    rw [htoNat]
    have hdiv := Int.emod_add_mul_ediv j.1 (2 * h : ℤ)
    linarith

private theorem tanh_half_mul_eq (u : ℝ) :
    Real.tanh (u / 2) = (1 - Real.exp (-u)) / (1 + Real.exp (-u)) := by
  rw [Real.tanh_eq]
  have he1 : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : Real.exp (u / 2) + Real.exp (-(u / 2)) ≠ 0 := by positivity
  have hden2 : 1 + Real.exp (-u) ≠ 0 := by positivity
  field_simp [hden, hden2]
  calc (Real.exp (u / 2) - Real.exp (-(u / 2))) * (1 + Real.exp (-u))
      = Real.exp (u / 2) - Real.exp (-(u / 2)) + Real.exp (u / 2) * Real.exp (-u) -
          Real.exp (-(u / 2)) * Real.exp (-u) := by ring
    _ = Real.exp (u / 2) - Real.exp (-(u / 2)) * Real.exp (-u) := by rw [he1]; ring
    _ = (Real.exp (u / 2) + Real.exp (-(u / 2))) * (1 - Real.exp (-u)) := by
        rw [← he1]; ring

private theorem geom_sum_exp_neg (α : ℝ) (hα : 0 < α) (n : ℕ) :
    (∑ k : Fin n, Real.exp (-α * k)) = (1 - Real.exp (-α * n)) / (1 - Real.exp (-α)) := by
  have hq : Real.exp (-α) ≠ 1 :=
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)).ne
  have hsum : (∑ k : Fin n, Real.exp (-α * k)) = ∑ k ∈ Finset.range n, (Real.exp (-α)) ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hsum, geom_sum_eq hq, ← Real.exp_nat_mul, mul_comm (n : ℝ) (-α)]
  have h1 : 1 - Real.exp (-α) ≠ 0 := sub_ne_zero.mpr hq.symm
  field_simp [h1]
  ring

private theorem integrableOn_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem periodic_pair_sum_eq_tanh {p α : ℝ} (hα : 0 < α) {h : ℕ} (hh : 0 < h) :
    (∑ i : Fin h, ∑ r : Fin h,
      α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
        (1 - Real.exp (-α * (2 * h)))) =
      (α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) * Real.tanh (α * h / 2) := by
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hsum_split : (∑ i : Fin h, ∑ r : Fin h,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
          (1 - Real.exp (-α * (2 * h)))) =
      (α ^ (p - 1) / (1 - Real.exp (-α * (2 * h)))) *
        (∑ i : Fin h, Real.exp (-α * ((h : ℝ) - i.val))) *
        (∑ r : Fin h, Real.exp (-α * r.val)) := by
    calc (∑ i : Fin h, ∑ r : Fin h,
          α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
            (1 - Real.exp (-α * (2 * h))))
        = ∑ i : Fin h, ∑ r : Fin h,
            (α ^ (p - 1) / (1 - Real.exp (-α * (2 * h)))) *
              (Real.exp (-α * ((h : ℝ) - i.val)) * Real.exp (-α * r.val)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          have hexp : Real.exp (-α * ((h : ℝ) + r.val - i.val)) =
              Real.exp (-α * ((h : ℝ) - i.val)) * Real.exp (-α * r.val) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      _ = ∑ i : Fin h, (α ^ (p - 1) / (1 - Real.exp (-α * (2 * h)))) *
            (Real.exp (-α * ((h : ℝ) - i.val)) * ∑ r : Fin h, Real.exp (-α * r.val)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum, mul_assoc]
      _ = (α ^ (p - 1) / (1 - Real.exp (-α * (2 * h)))) *
            (∑ i : Fin h, Real.exp (-α * ((h : ℝ) - i.val))) *
            (∑ r : Fin h, Real.exp (-α * r.val)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
  rw [hsum_split]
  have hsum_i : (∑ i : Fin h, Real.exp (-α * ((h : ℝ) - i.val))) =
      Real.exp (-α) * ((1 - Real.exp (-α * h)) / (1 - Real.exp (-α))) := by
    have hrev : (∑ i : Fin h, Real.exp (-α * ((h : ℝ) - i.val))) =
        ∑ k : Fin h, Real.exp (-α * ((k.val : ℝ) + 1)) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hi : i.val + 1 ≤ h := i.isLt
      have hcast : ((h - (i.val + 1) : ℕ) : ℝ) = (h : ℝ) - (i.val + 1) := by
        rw [Nat.cast_sub hi]; push_cast; ring
      rw [hcast]; ring
    rw [hrev]
    have hpull : (∑ k : Fin h, Real.exp (-α * ((k.val : ℝ) + 1))) =
        Real.exp (-α) * ∑ k : Fin h, Real.exp (-α * k.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hpull, geom_sum_exp_neg α hα h]
  rw [hsum_i, geom_sum_exp_neg α hα h]
  have h1 : 1 - Real.exp (-α) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)).ne'
  have hdiff : 1 - Real.exp (-α * (2 * h)) =
      (1 - Real.exp (-α * h)) * (1 + Real.exp (-α * h)) := by
    have he2 : Real.exp (-α * (2 * h)) = Real.exp (-α * h) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [he2]; ring
  have ht : Real.tanh (α * h / 2) = (1 - Real.exp (-α * h)) / (1 + Real.exp (-α * h)) := by
    simpa only [neg_mul] using tanh_half_mul_eq (α * h)
  have h1p : 1 + Real.exp (-α * h) ≠ 0 := by positivity
  have h1m : 1 - Real.exp (-α * h) ≠ 0 :=
    sub_ne_zero.mpr
      (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hα hh_pos))).ne'
  rw [ht, hdiff]
  field_simp [h1, h1p, h1m]

/-- Integrability of `(α ^ (p - 1) * exp (-α) / (1 - exp (-α)) ^ 2) * tanh (α * h / 2)` on
`(0, ∞)` for `1 < p` and `0 < h`. -/
theorem integrableOn_periodic_tanh_kernel {p : ℝ} (hp : 1 < p) {h : ℕ} (hh : 0 < h) :
    IntegrableOn (fun α : ℝ ↦
      (α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) * Real.tanh (α * h / 2))
      (Ioi 0) := by
  have hsum_int : IntegrableOn (fun α : ℝ ↦ ∑ i : Fin h, ∑ r : Fin h,
      α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
        (1 - Real.exp (-α * (2 * h)))) (Ioi 0) := by
    refine integrableOn_sum_finset _ fun i _ ↦ ?_
    refine integrableOn_sum_finset _ fun r _ ↦ ?_
    have hd : (0 : ℝ) < (h : ℝ) + r.val - i.val := by
      have hi : (i.val : ℝ) < h := Nat.cast_lt.mpr i.isLt
      have hr : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
      linarith
    exact integrableOn_rpow_exp_div_one_sub hp hd (by positivity)
  exact hsum_int.congr_fun (fun α (hα : 0 < α) ↦ periodic_pair_sum_eq_tanh hα hh) measurableSet_Ioi

private theorem hh_site_tsum_eq {p : ℝ} (hp : 1 < p) {h : ℕ} (hh : 0 < h) (i : Fin h) :
    (∑' j : ℤ,
      if j = (i : ℤ) then (0 : ℝ)
      else isingSpin (stateOfBlocks [h, h] (j : ZMod [h, h].sum)) / |(i.val : ℝ) - j| ^ p) =
      2 * (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p)) -
        2 * ∑' j : {j : ℤ // (h : ℤ) ≤ j % (2 * h : ℤ)}, 1 / |(i.val : ℝ) - j.1| ^ p := by
  have hs1 : Summable
      (fun j : ℤ ↦ if j = (i : ℤ) then (0 : ℝ) else 1 / |(i.val : ℝ) - j| ^ p) := by
    rw [← (Equiv.addRight (i : ℤ)).summable_iff]
    convert summable_int_ne_zero_inv_rpow hp using 1
    ext k
    simp only [Function.comp_apply, Equiv.coe_addRight]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : k + (i.val : ℤ) ≠ i.val := by omega
      simp only [hk, hne, ↓reduceIte]
      have hsub : (i.val : ℝ) - ((k + i.val : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
      rw [hsub, abs_neg]
  have hs2 : Summable (fun j : ℤ ↦
      if (h : ℤ) ≤ j % (2 * h : ℤ) then (2 / |(i.val : ℝ) - j| ^ p : ℝ) else 0) := by
    refine Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ ?_)
      (hs1.mul_left 2)
    by_cases hj : (h : ℤ) ≤ j % (2 * h : ℤ)
    · have hij : j ≠ (i.val : ℤ) := by
        intro h0
        rw [h0, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at hj
        omega
      simp only [hj, hij, ↓reduceIte]
      ring_nf; exact le_rfl
    · simp only [hj, ↓reduceIte]
      split_ifs <;> positivity
  have hsplit_j : (∑' j : ℤ,
      if j = (i : ℤ) then (0 : ℝ)
      else isingSpin (stateOfBlocks [h, h] (j : ZMod [h, h].sum)) / |(i.val : ℝ) - j| ^ p) =
      (∑' j : ℤ, if j = (i : ℤ) then (0 : ℝ) else 1 / |(i.val : ℝ) - j| ^ p) -
      ∑' j : ℤ, if (h : ℤ) ≤ j % (2 * h : ℤ) then (2 / |(i.val : ℝ) - j| ^ p : ℝ) else 0 := by
    rw [← hs1.tsum_sub hs2]
    refine tsum_congr fun j ↦ ?_
    by_cases hij : j = (i : ℤ)
    · subst hij
      have hnot : ¬ ((h : ℤ) ≤ (i.val : ℤ) % (2 * h : ℤ)) := by
        rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
        omega
      simp [hnot]
    · simp only [hij, ↓reduceIte]
      rw [stateOfBlocks_hh_intCast hh j]
      by_cases hlt : j % (2 * h : ℤ) < h
      · have hnot : ¬ ((h : ℤ) ≤ j % (2 * h : ℤ)) := by omega
        simp only [decide_eq_true hlt, isingSpin_true, hnot, ↓reduceIte, sub_zero]
      · have hge : (h : ℤ) ≤ j % (2 * h : ℤ) := by omega
        simp only [decide_eq_false hlt, isingSpin_false, hge, ↓reduceIte]
        ring
  have hsum1 : (∑' j : ℤ, if j = (i : ℤ) then (0 : ℝ) else 1 / |(i.val : ℝ) - j| ^ p) =
      2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) := by
    rw [← (Equiv.addRight (i : ℤ)).tsum_eq, ← tsum_int_ne_zero_inv_rpow_eq hp]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight]
    by_cases hk : k = 0
    · subst hk; simp
    · have hne : k + (i.val : ℤ) ≠ i.val := by omega
      simp only [hk, hne, ↓reduceIte]
      have hsub : (i.val : ℝ) - ((k + i.val : ℤ) : ℝ) = -(k : ℝ) := by push_cast; ring
      rw [hsub, abs_neg]
  have hsum2 : (∑' j : ℤ,
        if (h : ℤ) ≤ j % (2 * h : ℤ) then (2 / |(i.val : ℝ) - j| ^ p : ℝ) else 0) =
      2 * ∑' j : {j : ℤ // (h : ℤ) ≤ j % (2 * h : ℤ)}, 1 / |(i.val : ℝ) - j.1| ^ p := by
    let S : Set ℤ := {j : ℤ | (h : ℤ) ≤ j % (2 * h : ℤ)}
    let g : ℤ → ℝ := fun j ↦ 1 / |(i.val : ℝ) - j| ^ p
    calc (∑' j : ℤ, if (h : ℤ) ≤ j % (2 * h : ℤ) then (2 / |(i.val : ℝ) - j| ^ p : ℝ) else 0)
        = ∑' j : ℤ, 2 * S.indicator g j := by
          refine tsum_congr fun j ↦ ?_
          by_cases hj : (h : ℤ) ≤ j % (2 * h : ℤ)
          · have hmem : j ∈ S := hj
            simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, g]; ring
          · have hmem : j ∉ S := hj
            simp only [hj, ↓reduceIte, Set.indicator_of_notMem hmem, mul_zero]
      _ = 2 * ∑' j : ℤ, S.indicator g j := tsum_mul_left
      _ = 2 * ∑' j : S, g j.1 := by
          congr 1
          exact (tsum_subtype S g).symm
  rw [hsplit_j, hsum1, hsum2]

private theorem hh_neg_sites_tsum_eq {p : ℝ} (hp : 1 < p) {h : ℕ} (hh : 0 < h) :
    (∑ i : Fin h, ∑' j : {j : ℤ // (h : ℤ) ≤ j % (2 * h : ℤ)}, 1 / |(i.val : ℝ) - j.1| ^ p) =
      (2 / Real.Gamma p) * ∫ α : ℝ in Ioi 0,
        (α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) * Real.tanh (α * h / 2) := by
  have hs_prog : ∀ (d : ℝ), 0 < d → Summable (fun m : ℕ ↦ 1 / (d + m * (2 * h : ℝ)) ^ p) := by
    intro d hd
    have htail : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ p) :=
      ((Real.summable_one_div_nat_add_rpow 1 p).mpr hp).congr fun m ↦ by
        rw [abs_of_pos (by positivity)]
    have h0 : Summable (fun m : ℕ ↦
        if m = 0 then (1 / d ^ p)
        else (1 / (2 * h : ℝ) ^ p) * (1 / (m : ℝ) ^ p)) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using htail.mul_left (1 / (2 * h : ℝ) ^ p)
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) h0
    rcases m with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_succ]
      rw [one_div_mul_one_div, ← Real.mul_rpow (by positivity) (by positivity),
        one_div_le_one_div (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos (by positivity) _)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      nlinarith [hd]
  have heach_pair : ∀ (i r : Fin h),
      Summable (fun m : ℤ ↦ 1 / |(i.val : ℝ) - ((2 * m + 1) * h + r.val : ℤ)| ^ p) ∧
      (∑' m : ℤ, 1 / |(i.val : ℝ) - ((2 * m + 1) * h + r.val : ℤ)| ^ p) =
      ((Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
          (1 - Real.exp (-α * (2 * h)))) +
      ((Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + i.val - r.val)) /
          (1 - Real.exp (-α * (2 * h)))) := by
    intro i r
    have hi : (i.val : ℝ) < h := Nat.cast_lt.mpr i.isLt
    have hr : (r.val : ℝ) < h := Nat.cast_lt.mpr r.isLt
    have hd1 : (0 : ℝ) < (h : ℝ) + r.val - i.val := by
      have : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _; linarith
    have hd2 : (0 : ℝ) < (h : ℝ) + i.val - r.val := by
      have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _; linarith
    let fn : ℤ → ℝ := fun m ↦ 1 / |(i.val : ℝ) - ((2 * m + 1) * h + r.val : ℤ)| ^ p
    have hcongr1 : ∀ m : ℕ, fn (m : ℤ) = 1 / (((h : ℝ) + r.val - i.val) + m * (2 * h : ℝ)) ^ p := by
      intro m
      dsimp only [fn]
      have hpos : (0 : ℝ) < ((h : ℝ) + r.val - i.val) + m * (2 * h : ℝ) := by positivity
      have harg : (i.val : ℝ) - (((2 * (m : ℤ) + 1) * h + r.val : ℤ) : ℝ) =
          -(((h : ℝ) + r.val - i.val) + m * (2 * h : ℝ)) := by push_cast; ring
      rw [harg, abs_neg, abs_of_pos hpos]
    have hcongr2 : ∀ m : ℕ,
        fn (-((m : ℤ) + 1)) = 1 / (((h : ℝ) + i.val - r.val) + m * (2 * h : ℝ)) ^ p := by
      intro m
      dsimp only [fn]
      have hpos : (0 : ℝ) < ((h : ℝ) + i.val - r.val) + m * (2 * h : ℝ) := by positivity
      have harg : (i.val : ℝ) - (((2 * -((m : ℤ) + 1) + 1) * h + r.val : ℤ) : ℝ) =
          ((h : ℝ) + i.val - r.val) + m * (2 * h : ℝ) := by push_cast; ring
      rw [harg, abs_of_pos hpos]
    have hs1 : Summable (fun m : ℕ ↦ fn (m : ℤ)) :=
      (hs_prog _ hd1).congr fun m ↦ (hcongr1 m).symm
    have hs2 : Summable (fun m : ℕ ↦ fn (-((m : ℤ) + 1))) :=
      (hs_prog _ hd2).congr fun m ↦ (hcongr2 m).symm
    refine ⟨Summable.of_nat_of_neg_add_one hs1 hs2, ?_⟩
    change (∑' m : ℤ, fn m) = _
    rw [tsum_of_nat_of_neg_add_one hs1 hs2, tsum_congr hcongr1, tsum_congr hcongr2,
      tsum_inv_add_mul_eq_integral hp hd1 (by positivity),
      tsum_inv_add_mul_eq_integral hp hd2 (by positivity)]
  have hswap : ∀ i : Fin h,
      (∑' j : {j : ℤ // (h : ℤ) ≤ j % (2 * h : ℤ)}, 1 / |(i.val : ℝ) - j.1| ^ p) =
      ∑ r : Fin h, ∑' m : ℤ, 1 / |(i.val : ℝ) - ((2 * m + 1) * h + r.val : ℤ)| ^ p := by
    intro i
    rw [← (negSiteEquiv h hh).tsum_eq]
    have hsumm : Summable (fun q : Fin h × ℤ ↦
        1 / |(i.val : ℝ) - ((2 * q.2 + 1) * h + q.1.val : ℤ)| ^ p) := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      exact ⟨fun r ↦ (heach_pair i r).1, (hasSum_fintype _).summable⟩
    change (∑' q : Fin h × ℤ, 1 / |(i.val : ℝ) - ((2 * q.2 + 1) * h + q.1.val : ℤ)| ^ p) = _
    rw [hsumm.tsum_prod, tsum_fintype]
  have hpair_eq : ∀ i r : Fin h,
      (∑' m : ℤ, 1 / |(i.val : ℝ) - ((2 * m + 1) * h + r.val : ℤ)| ^ p) =
      ((Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
          (1 - Real.exp (-α * (2 * h)))) +
      ((Real.Gamma p)⁻¹ * ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + i.val - r.val)) /
          (1 - Real.exp (-α * (2 * h)))) := fun i r ↦ (heach_pair i r).2
  simp_rw [hswap, hpair_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsymm : (∑ i : Fin h, ∑ r : Fin h, ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + i.val - r.val)) /
          (1 - Real.exp (-α * (2 * h)))) =
      ∑ i : Fin h, ∑ r : Fin h, ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
          (1 - Real.exp (-α * (2 * h))) := Finset.sum_comm
  have hint_i : ∀ i r : Fin h, IntegrableOn (fun α : ℝ ↦
      α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
        (1 - Real.exp (-α * (2 * h)))) (Ioi 0) := by
    intro i r
    have hi : (i.val : ℝ) < h := Nat.cast_lt.mpr i.isLt
    have hd : (0 : ℝ) < (h : ℝ) + r.val - i.val := by
      have : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _; linarith
    exact integrableOn_rpow_exp_div_one_sub hp hd (by positivity)
  have hint_swap : (∑ i : Fin h, ∑ r : Fin h, ∫ α : ℝ in Ioi 0,
        α ^ (p - 1) * Real.exp (-α * ((h : ℝ) + r.val - i.val)) /
          (1 - Real.exp (-α * (2 * h)))) =
      ∫ α : ℝ in Ioi 0,
        (α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) * Real.tanh (α * h / 2) := by
    simp_rw [← integral_finsetSum _ fun r _ ↦ hint_i _ r]
    rw [← integral_finsetSum _ fun i _ ↦ integrableOn_sum_finset _ fun r _ ↦ hint_i i r]
    exact setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦
      periodic_pair_sum_eq_tanh hα hh
  rw [hsymm, hint_swap]
  ring

/-- Exact Laplace integral representation of the `h`-periodic energy per site `e(h)`. -/
theorem periodicEnergyPerSite_eq_integral {p : ℝ} (hp : 1 < p) (J : ℝ) {h : ℕ} (hh : 0 < h) :
    periodicEnergyPerSite p J h =
      (2 * ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p) - J) +
        (2 / h) * (J - (2 / Real.Gamma p) *
          ∫ α : ℝ in Ioi 0,
            (α ^ (p - 1) * Real.exp (-α) / (1 - Real.exp (-α)) ^ 2) * Real.tanh (α * h / 2)) := by
  have hsum_hh : [h, h].sum = 2 * h := by simp; ring
  have h2h_pos : 0 < 2 * h := by omega
  have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hfer : energyFer [h, h].sum J (stateOfBlocks [h, h]) = -J * ((2 * h : ℝ) - 4) := by
    have he := energyFer_stateOfBlocks (h := [h, h])
      (fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> exact hh)
      (by simp) (by simp) J
    calc energyFer [h, h].sum J (stateOfBlocks [h, h])
        = -J * (([h, h].sum : ℝ) - 2 * ([h, h].length : ℝ)) := he
      _ = -J * ((2 * h : ℝ) - 4) := by rw [hsum_hh]; norm_num
  have haf_cast : energyAF [h, h].sum p (stateOfBlocks [h, h]) =
      energyAF (2 * h) p (fun i ↦ stateOfBlocks [h, h] (ZMod.cast i)) := by
    have he := energy_cast_eq hsum_hh.symm p J (stateOfBlocks [h, h])
    have hz := energy_cast_eq hsum_hh.symm p 0 (stateOfBlocks [h, h])
    have hfer0 : ∀ N σ, energyFer N 0 σ = 0 := fun N σ ↦ by
      cases N with
      | zero => simp
      | succ n => simp [energyFer_def]
    simp only [energy_def, hfer0, zero_add] at hz
    simp only [energy_def] at he
    have hfer_eq : energyFer (2 * h) J (fun i ↦ stateOfBlocks [h, h] (ZMod.cast i)) =
        energyFer [h, h].sum J (stateOfBlocks [h, h]) := by
      have h1 : ∀ N (J' : ℝ) σ, energyFer N J' σ = J' * energyFer N 1 σ := fun N J' σ ↦ by
        cases N with
        | zero => simp
        | succ n => rw [energyFer_def, energyFer_def]; ring
      rw [h1 (2 * h) J, h1 [h, h].sum J]
      have he1 := energy_cast_eq hsum_hh.symm p 1 (stateOfBlocks [h, h])
      simp only [energy_def, hz] at he1
      have hfer1 : energyFer (2 * h) 1 (fun i ↦ stateOfBlocks [h, h] (ZMod.cast i)) =
          energyFer [h, h].sum 1 (stateOfBlocks [h, h]) := by linarith
      rw [hfer1]
    linarith
  let σZ : ℤ → ℝ := fun j ↦ isingSpin (stateOfBlocks [h, h] (j : ZMod [h, h].sum))
  have haf_int : energyAF [h, h].sum p (stateOfBlocks [h, h]) =
      ∑ i : Fin (2 * h), ∑' j : ℤ,
        if j = (i : ℤ) then 0 else σZ i * σZ j / |(i.val : ℝ) - j| ^ p := by
    rw [haf_cast, energy_eq_full_int_sum h2h_pos hp]
    refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun j ↦ ?_
    split_ifs with hij
    · rfl
    · have hcast1 : (ZMod.cast (i.val : ZMod (2 * h)) : ZMod [h, h].sum) =
          (i.val : ZMod [h, h].sum) := by
        rw [ZMod.cast_natCast (by rw [hsum_hh])]
      have hcast2 : (ZMod.cast (j : ZMod (2 * h)) : ZMod [h, h].sum) =
          (j : ZMod [h, h].sum) := by
        rw [ZMod.cast_intCast (by rw [hsum_hh])]
      simp only [σZ, hcast1, hcast2, Int.cast_natCast]
  have hsplit_half : (∑ i : Fin (2 * h), ∑' j : ℤ,
        if j = (i : ℤ) then 0 else σZ i * σZ j / |(i.val : ℝ) - j| ^ p) =
      2 * ∑ i : Fin h, ∑' j : ℤ,
        if j = (i : ℤ) then 0 else σZ j / |(i.val : ℝ) - j| ^ p := by
    let eHalf : Fin 2 × Fin h ≃ Fin (2 * h) :=
      { toFun := fun q ↦ ⟨q.1.val * h + q.2.val, by
          have := q.1.isLt; have := q.2.isLt; nlinarith⟩
        invFun := fun i ↦ ⟨⟨i.val / h, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
          ⟨i.val % h, Nat.mod_lt _ hh⟩⟩
        left_inv := fun ⟨q, r⟩ ↦ Prod.ext (Fin.ext (by
          dsimp only
          rw [Nat.mul_comm q.val h, Nat.mul_add_div hh, Nat.div_eq_of_lt r.isLt, add_zero]))
          (Fin.ext (by
            dsimp only; rw [Nat.mul_comm q.val h, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]))
        right_inv := fun i ↦ Fin.ext (by
          dsimp only; rw [Nat.mul_comm (i.val / h) h, Nat.div_add_mod]) }
    let gTerm : Fin (2 * h) → ℝ := fun i ↦
      ∑' j : ℤ, if j = (i : ℤ) then 0 else σZ i * σZ j / |(i.val : ℝ) - j| ^ p
    change (∑ i : Fin (2 * h), gTerm i) = _
    rw [← Fintype.sum_equiv eHalf (fun q : Fin 2 × Fin h ↦ gTerm (eHalf q)) gTerm (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fin.sum_univ_two]
    have hfirst : (∑ i : Fin h, gTerm (eHalf (0, i))) =
        ∑ i : Fin h, ∑' j : ℤ, if j = (i : ℤ) then 0 else σZ j / |(i.val : ℝ) - j| ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun j ↦ ?_
      have he0 : (eHalf (0, i)).val = i.val := by simp [eHalf]
      have hσi : σZ (i.val : ℤ) = 1 := by
        have := stateOfBlocks_hh_apply hh ⟨i.val, by omega⟩
        simp only [σZ, Int.cast_natCast]
        rw [this, decide_eq_true i.isLt, isingSpin_true]
      simp [he0, hσi]
    have hsecond : (∑ i : Fin h, gTerm (eHalf (1, i))) =
        ∑ i : Fin h, ∑' j : ℤ, if j = (i : ℤ) then 0 else σZ j / |(i.val : ℝ) - j| ^ p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [gTerm]
      have he1 : ((eHalf (1, i)).val : ℤ) = (i.val : ℤ) + h := by
        simp [eHalf]; ring
      have he1r : ((eHalf (1, i)).val : ℝ) = (i.val : ℝ) + h := by
        simp [eHalf]; ring
      rw [he1]
      refine (Equiv.addRight (h : ℤ)).tsum_eq _ |>.symm.trans (tsum_congr fun j ↦ ?_)
      simp only [Equiv.coe_addRight]
      have hcond : j + h = (i.val : ℤ) + h ↔ j = (i.val : ℤ) := add_left_inj (h : ℤ)
      by_cases hij : j = (i : ℤ)
      · subst hij; simp
      · have hij' : j + h ≠ (i.val : ℤ) + h := mt hcond.mp hij
        simp only [hij, hij', ↓reduceIte]
        have hσi1 : σZ ((i.val : ℤ) + h) = -1 := by
          rw [show σZ ((i.val : ℤ) + h) = -σZ (i.val : ℤ) from isingSpin_hh_add_half hh i.val]
          have := stateOfBlocks_hh_apply hh ⟨i.val, by omega⟩
          simp only [σZ, Int.cast_natCast]
          rw [this, decide_eq_true i.isLt, isingSpin_true]
        have hσj1 : σZ (j + h) = -σZ j := isingSpin_hh_add_half hh j
        rw [hσi1, hσj1, he1r]
        have harg : ((i.val : ℝ) + h) - (j + h : ℤ) = (i.val : ℝ) - j := by
          push_cast; ring
        rw [harg]
        ring
    rw [hfirst, hsecond]
    ring
  rw [periodicEnergyPerSite_def, energy_def, hfer, haf_int, hsplit_half]
  have hsum_i_eq : (∑ i : Fin h, ∑' j : ℤ,
      if j = (i : ℤ) then 0 else σZ j / |(i.val : ℝ) - j| ^ p) =
      ∑ i : Fin h, (2 * (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ p)) -
        2 * ∑' j : {j : ℤ // (h : ℤ) ≤ j % (2 * h : ℤ)}, 1 / |(i.val : ℝ) - j.1| ^ p) :=
    Finset.sum_congr rfl fun i _ ↦ hh_site_tsum_eq hp hh i
  rw [hsum_i_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, hh_neg_sites_tsum_eq hp hh]
  field_simp [hh_ne]
  ring

end Papers.arxiv_2503_16230

end
