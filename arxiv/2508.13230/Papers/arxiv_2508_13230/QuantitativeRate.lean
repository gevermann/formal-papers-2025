module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanchen Meng, "The vanishing viscosity process
   for an eikonal equation in the radially symmetric setting", arXiv:2508.13230 (v1, 2025-08-17),
   https://arxiv.org/abs/2508.13230. Original paper copyright (c) 2025 Fanchen Meng, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2508_13230.RadialViscousSolution

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2508_13230.ViscosityComparison

/-!
# Quantitative Convergence Rate and Source-Statement Counterexamples

This module formalizes Section 4 of Fanchen Meng, *The vanishing viscosity process for an eikonal
equation in the radially symmetric setting* (`arXiv:2508.13230v1`), establishing quantitative
vanishing-viscosity convergence rates for `K`-Lipschitz potentials `V : [0, 1) → ℝ` together with
sharpness and source-statement counterexamples.

## Main declarations

* `Papers.arxiv_2508_13230.exists_neg_radialViscousDeriv_sub_le`,
  `Papers.arxiv_2508_13230.exists_radialViscousSol_sub_radialLimitSol_le_linear`, and
  `Papers.arxiv_2508_13230.exists_viscousEikonalSol_sub_limitEikonalSol_le_linear`: sharp `O(ε)`
  derivative, radial profile, and spatial profile error bounds valid for all `ε > 0`.
* `Papers.arxiv_2508_13230.exists_neg_radialViscousDeriv_sub_rate`,
  `Papers.arxiv_2508_13230.exists_radialViscousSol_sub_radialLimitSol_rate`,
  `Papers.arxiv_2508_13230.exists_viscousEikonalSol_sub_limitEikonalSol_rate`, and
  `Papers.arxiv_2508_13230.witness_viscousEikonalSol_sub_limitEikonalSol_rate`: `ε |log ε|`
  convergence-rate estimates on `(0, ε₀]` for any `ε₀ ∈ (0, 1)` and a 3D witness for `ε₀ = 1/2`.
* `Papers.arxiv_2508_13230.errata_not_exists_rate_on_Ioc_zero_one`,
  `Papers.arxiv_2508_13230.errata_not_exists_rate_on_Ioo_zero_one`,
  `Papers.arxiv_2508_13230.errata_not_exists_spatial_rate_on_Ioc_zero_one`, and
  `Papers.arxiv_2508_13230.errata_not_exists_spatial_rate_on_Ioo_zero_one`: counterexamples
  showing that no uniform constant `C > 0` satisfies the radial or spatial `ε |log ε|` bound
  across `ε ∈ (0, 1]` or `ε ∈ (0, 1)` for `V ≡ 1`.
* `Papers.arxiv_2508_13230.tendsto_one_sub_sub_log_nhdsGT_zero` and
  `Papers.arxiv_2508_13230.tendsto_one_sub_norm_sub_log_norm_nhds_zero`: blow-up of the radial and
  spatial rate factors `1 - r - log r` and `1 - ‖x‖ - log ‖x‖` near the origin.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.13230v1`, Section 4 lines
400–520):
* Theorem 4.1 (`main.tex:402-408`) and Section 4 closing remark (`main.tex:518-520`):
  `exists_neg_radialViscousDeriv_sub_le`,
  `exists_radialViscousSol_sub_radialLimitSol_le_linear`,
  `exists_viscousEikonalSol_sub_limitEikonalSol_le_linear`,
  `exists_neg_radialViscousDeriv_sub_rate`,
  `exists_radialViscousSol_sub_radialLimitSol_rate`,
  `exists_viscousEikonalSol_sub_limitEikonalSol_rate`,
  `witness_viscousEikonalSol_sub_limitEikonalSol_rate`,
  `tendsto_one_sub_sub_log_nhdsGT_zero`,
  `tendsto_one_sub_norm_sub_log_norm_nhds_zero`.

## Formalization notes

In `arXiv:2508.13230v1`, Theorem 4.1 (Section 4, `main.tex:402-408`) states the bound
`|u^ε(r) - u(r)| ≤ C ε |log ε| (1 - r - log r)` for `C > 0` independent of `ε, r ∈ (0, 1]`. Because
`log 1 = 0` and `|log ε| → 0` as `ε → 1⁻`, the right-hand side vanishes at `ε = 1` and becomes
arbitrarily small near `ε = 1`, whereas for `V ≡ 1` one has `u^1(1/2) ≤ 3/8 < 1/2 = u(1/2)`. The
theorems `errata_not_exists_rate_on_Ioc_zero_one`, `errata_not_exists_rate_on_Ioo_zero_one`,
`errata_not_exists_spatial_rate_on_Ioc_zero_one`, and
`errata_not_exists_spatial_rate_on_Ioo_zero_one` verify that no `C > 0` satisfies the stated
inequality on `ε ∈ (0, 1]` or `ε ∈ (0, 1)`. Avoiding the split at `t = log ε` yields the sharper
log-free bounds `exists_radialViscousSol_sub_radialLimitSol_le_linear` and
`exists_viscousEikonalSol_sub_limitEikonalSol_le_linear` valid for all `ε > 0`, from which
`exists_radialViscousSol_sub_radialLimitSol_rate` and
`exists_viscousEikonalSol_sub_limitEikonalSol_rate` recover the `ε |log ε|` bound on `ε ∈ (0, ε₀]`
for every `ε₀ ∈ (0, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_13230

open Filter MeasureTheory Metric Set
open scoped Interval NNReal Topology

/-! ### Quantitative Derivative and Profile Error Bounds -/

private lemma neg_radialViscousDeriv_eq_integral {n : ℕ} {ε : ℝ} {V : ℝ → ℝ} {r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) :
    -radialViscousDeriv n ε V r =
      ∫ t in (-r / ε)..0, (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t) := by
  have hcomp :=
    intervalIntegral.integral_comp_add_mul
      (f := fun s : ℝ ↦ (s / r) ^ (n - 1) * Real.exp ((s - r) / ε) * V s)
      (a := -r / ε) (b := 0) hε.ne' r
  have ha : r + ε * (-r / ε) = 0 := by
    field_simp [hε.ne']
    ring
  have hb : r + ε * 0 = r := by ring
  rw [ha, hb, smul_eq_mul] at hcomp
  have hcongr :
      (∫ t in (-r / ε)..0,
          ((r + ε * t) / r) ^ (n - 1) * Real.exp ((r + ε * t - r) / ε) * V (r + ε * t)) =
        ∫ t in (-r / ε)..0, (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h1 : (r + ε * t) / r = 1 + (ε / r) * t := by
      field_simp [hr.ne']
    have h2 : (r + ε * t - r) / ε = t := by
      field_simp [hε.ne']
      ring
    rw [h1, h2]
  rw [radialViscousDeriv_def, neg_mul, neg_neg, one_div, ← hcomp, hcongr]

private lemma one_sub_pow_le_mul {m : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ m ≤ (m : ℝ) * u := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpow_le : (1 - u) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : 1 - (1 - u) ^ (k + 1) = (1 - (1 - u) ^ k) + u * (1 - u) ^ k := by
      rw [pow_succ]
      ring
    rw [hstep, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (mul_le_of_le_one_right hu0 hpow_le)

private lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx ((by linarith : x ≤ x + 1).trans (Real.add_one_le_exp x))

private lemma integral_exp_neg_Icc {a : ℝ} :
    ∫ t in (-a)..0, Real.exp t = 1 - Real.exp (-a) := by
  have hd : ∀ t ∈ uIcc (-a) 0, HasDerivAt Real.exp (Real.exp t) t :=
    fun t _ ↦ Real.hasDerivAt_exp t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_exp.intervalIntegrable (-a) 0), Real.exp_zero]

private lemma integral_neg_mul_exp_le_one {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in (-a)..0, (-t) * Real.exp t ≤ 1 := by
  have hd : ∀ t ∈ uIcc (-a) 0, HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp s)
      ((-t) * Real.exp t) t := by
    intro t _
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv
      (show (0 : ℝ) - 1 = -1 by ring)
    refine (h1.mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    dsimp only [Pi.sub_apply, id_eq]
    ring
  have hi : IntervalIntegrable (fun t : ℝ ↦ (-t) * Real.exp t) volume (-a) 0 :=
    (continuous_id.neg.mul Real.continuous_exp).intervalIntegrable (-a) 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hnonneg : 0 ≤ (1 - -a) * Real.exp (-a) :=
    mul_nonneg (by linarith) (Real.exp_nonneg _)
  simp only [sub_zero, one_mul, Real.exp_zero]
  linarith

private lemma abs_neg_radialViscousDeriv_sub_le_of_mod {n : ℕ} {ε A L : ℝ} {V : ℝ → ℝ} {r : ℝ}
    (hV_cont : ContinuousOn V (Set.Ico 0 1)) (hε : 0 < ε) (hr : r ∈ Set.Ioo 0 1)
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hmod : ∀ u ∈ Set.Icc 0 r, |V r - V u| ≤ A + L * (r - u)) :
    |-radialViscousDeriv n ε V r - V r| ≤
      A + (|V r| * (1 + ((n - 1 : ℕ) : ℝ)) / r + L) * ε := by
  have hr_pos : 0 < r := hr.1
  have ha_pos : 0 < r / ε := div_pos hr_pos hε
  have ha_neg : -r / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr_pos.le) hε.le
  have hg_cont : ContinuousOn
      (fun t : ℝ ↦ (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))
      (Set.Icc (-r / ε) 0) := by
    refine (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow (n - 1)).mul
      Real.continuous_exp.continuousOn).mul ?_
    refine hV_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ ?_
    have ht1 : 0 ≤ r + ε * t := by
      have hmul := mul_le_mul_of_nonneg_left ht.1 hε.le
      have hcancel : ε * (-r / ε) = -r := by field_simp [hε.ne']
      linarith
    have ht2 : r + ε * t < 1 := by
      have hmul : ε * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le ht.2
      linarith [hr.2]
    exact ⟨ht1, ht2⟩
  have hg_int : IntervalIntegrable
      (fun t : ℝ ↦ (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))
      volume (-r / ε) 0 :=
    (hg_cont.mono (by rw [uIcc_of_le ha_neg])).intervalIntegrable
  have hexpV_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * V r) volume (-r / ε) 0 :=
    (Real.continuous_exp.mul continuous_const).intervalIntegrable (-r / ε) 0
  have hVr_decomp : V r = V r * Real.exp (-r / ε) + ∫ t in (-r / ε)..0, Real.exp t * V r := by
    rw [intervalIntegral.integral_mul_const, show -r / ε = -(r / ε) by ring, integral_exp_neg_Icc]
    ring
  have hdiff_eq :
      V r - (-radialViscousDeriv n ε V r) =
        V r * Real.exp (-r / ε) +
          ∫ t in (-r / ε)..0,
            (Real.exp t * V r -
              (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t)) := by
    rw [neg_radialViscousDeriv_eq_integral hε hr_pos,
      intervalIntegral.integral_sub hexpV_int hg_int]
    linarith [hVr_decomp]
  set C_lin : ℝ := |V r| * ((n - 1 : ℕ) : ℝ) * (ε / r) + L * ε
  have hClin_nonneg : 0 ≤ C_lin := by positivity
  have hiA : IntervalIntegrable (fun t : ℝ ↦ A * Real.exp t) volume (-r / ε) 0 :=
    ((continuous_const (y := A)).mul Real.continuous_exp).intervalIntegrable (-r / ε) 0
  have hiC : IntervalIntegrable (fun t : ℝ ↦ C_lin * ((-t) * Real.exp t)) volume (-r / ε) 0 :=
    ((continuous_const (y := C_lin)).mul
      (continuous_id.neg.mul Real.continuous_exp)).intervalIntegrable (-r / ε) 0
  have hmaj_int : IntervalIntegrable
      (fun t : ℝ ↦ A * Real.exp t + C_lin * ((-t) * Real.exp t)) volume (-r / ε) 0 :=
    hiA.add hiC
  have hae : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-r / ε) 0 →
      ‖Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t)‖ ≤
        A * Real.exp t + C_lin * ((-t) * Real.exp t) := by
    refine .of_forall fun t ht ↦ ?_
    set u : ℝ := (ε / r) * (-t)
    have hu0 : 0 ≤ u := mul_nonneg (div_pos hε hr_pos).le (by linarith [ht.2])
    have hu1 : u ≤ 1 := by
      dsimp [u]
      rw [div_mul_eq_mul_div, div_le_one hr_pos]
      have hmul := mul_le_mul_of_nonneg_left ht.1.le hε.le
      have hcancel : ε * (-r / ε) = -r := by field_simp [hε.ne']
      linarith
    have h1mu : 1 + (ε / r) * t = 1 - u := by dsimp [u]; ring
    have hpow_nonneg : 0 ≤ (1 - u) ^ (n - 1) := pow_nonneg (by linarith) _
    have hpow_le_one : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hpow_diff : 1 - (1 - u) ^ (n - 1) ≤ ((n - 1 : ℕ) : ℝ) * u :=
      one_sub_pow_le_mul hu0 hu1
    have harg_Icc : r + ε * t ∈ Set.Icc 0 r := by
      refine ⟨?_, by linarith [mul_nonpos_of_nonneg_of_nonpos hε.le ht.2]⟩
      have hmul := mul_le_mul_of_nonneg_left ht.1.le hε.le
      have hcancel : ε * (-r / ε) = -r := by field_simp [hε.ne']
      linarith
    have hV_diff : |V r - V (r + ε * t)| ≤ A + L * (ε * (-t)) := by
      simpa [show r - (r + ε * t) = ε * (-t) by ring] using hmod (r + ε * t) harg_Icc
    have hsplit :
        Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t) =
          Real.exp t * (V r * (1 - (1 - u) ^ (n - 1)) +
            (1 - u) ^ (n - 1) * (V r - V (r + ε * t))) := by
      rw [h1mu]
      ring
    rw [Real.norm_eq_abs, hsplit, abs_mul, abs_of_pos (Real.exp_pos t)]
    have hinner :
        |V r * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * (V r - V (r + ε * t))| ≤
          A + C_lin * (-t) := by
      calc
        |V r * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * (V r - V (r + ε * t))|
            ≤ |V r * (1 - (1 - u) ^ (n - 1))| + |(1 - u) ^ (n - 1) * (V r - V (r + ε * t))| :=
              abs_add_le _ _
        _ = |V r| * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * |V r - V (r + ε * t)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpow_le_one),
                abs_of_nonneg hpow_nonneg]
        _ ≤ |V r| * (((n - 1 : ℕ) : ℝ) * u) + 1 * (A + L * (ε * (-t))) := by
              gcongr
        _ = A + C_lin * (-t) := by
              dsimp [u, C_lin]
              ring
    calc
      Real.exp t * |V r * (1 - (1 - u) ^ (n - 1)) + (1 - u) ^ (n - 1) * (V r - V (r + ε * t))|
          ≤ Real.exp t * (A + C_lin * (-t)) :=
            mul_le_mul_of_nonneg_left hinner (Real.exp_pos t).le
      _ = A * Real.exp t + C_lin * ((-t) * Real.exp t) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le ha_neg hae hmaj_int
  rw [Real.norm_eq_abs, intervalIntegral.integral_add hiA hiC,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show -r / ε = -(r / ε) by ring, integral_exp_neg_Icc] at hint_le
  have hA_term : A * (1 - Real.exp (-(r / ε))) ≤ A :=
    mul_le_of_le_one_right hA (by linarith [Real.exp_pos (-(r / ε))])
  have hC_term : C_lin * ∫ t in (-(r / ε))..0, (-t) * Real.exp t ≤ C_lin :=
    mul_le_of_le_one_right hClin_nonneg (integral_neg_mul_exp_le_one ha_pos.le)
  have htail : |V r * Real.exp (-r / ε)| ≤ |V r| * (ε / r) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show -r / ε = -(r / ε) by ring]
    exact mul_le_mul_of_nonneg_left
      ((exp_neg_le_inv ha_pos).trans_eq (one_div_div r ε)) (abs_nonneg _)
  rw [abs_sub_comm, hdiff_eq]
  calc
    |V r * Real.exp (-r / ε) +
        ∫ t in (-r / ε)..0,
          (Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))|
        ≤ |V r * Real.exp (-r / ε)| +
            |∫ t in (-(r / ε))..0,
              (Real.exp t * V r - (1 + (ε / r) * t) ^ (n - 1) * Real.exp t * V (r + ε * t))| := by
          rw [show -r / ε = -(r / ε) by ring]
          exact abs_add_le _ _
    _ ≤ |V r| * (ε / r) + (A + C_lin) :=
          add_le_add htail (hint_le.trans (add_le_add hA_term hC_term))
    _ = A + (|V r| * (1 + ((n - 1 : ℕ) : ℝ)) / r + L) * ε := by
          dsimp [C_lin]
          ring

/-- Quantitative derivative error bound `|-p^ε(r) - V(r)| ≤ C * ε * (1 + 1 / r)` valid for all
`ε > 0` and `r ∈ (0, 1)` when `V` is `K`-Lipschitz on `[0, 1)`. -/
theorem exists_neg_radialViscousDeriv_sub_le {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) :
    ∃ C > 0, ∀ ε > 0, ∀ r ∈ Set.Ioo 0 1,
      |-radialViscousDeriv n ε V r - V r| ≤ C * ε * (1 + 1 / r) := by
  obtain ⟨hV_cont, hV_bdd⟩ := continuousOn_and_bdd_of_lipschitzOnWith_Ico hV_lip
  set B : ℝ := |V 0| + K
  set C : ℝ := B * (1 + ((n - 1 : ℕ) : ℝ)) + (K : ℝ) + 1
  have hC_pos : 0 < C := by dsimp [C, B]; positivity
  refine ⟨C, hC_pos, fun ε hε r hr ↦ ?_⟩
  have hmod : ∀ u ∈ Set.Icc 0 r, |V r - V u| ≤ 0 + (K : ℝ) * (r - u) := by
    intro u hu
    have hr_Ico : r ∈ Set.Ico 0 1 := ⟨hr.1.le, hr.2⟩
    have hu_Ico : u ∈ Set.Ico 0 1 := ⟨hu.1, hu.2.trans_lt hr.2⟩
    have hd := hV_lip.dist_le_mul r hr_Ico u hu_Ico
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hd
    linarith
  have hle := abs_neg_radialViscousDeriv_sub_le_of_mod (n := n) hV_cont hε hr le_rfl
    K.coe_nonneg hmod
  have hVr_le : |V r| ≤ B := hV_bdd r ⟨hr.1.le, hr.2⟩
  have hcoeff1 : |V r| * (1 + ((n - 1 : ℕ) : ℝ)) ≤ C := by
    calc
      |V r| * (1 + ((n - 1 : ℕ) : ℝ)) ≤ B * (1 + ((n - 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ C := by dsimp [C]; linarith [K.coe_nonneg]
  have hcoeff2 : (K : ℝ) ≤ C := by
    have hB_nonneg : 0 ≤ B * (1 + ((n - 1 : ℕ) : ℝ)) := by dsimp [B]; positivity
    dsimp [C]
    linarith
  have hdiv_le : |V r| * (1 + ((n - 1 : ℕ) : ℝ)) / r ≤ C / r :=
    div_le_div_of_nonneg_right hcoeff1 hr.1.le
  calc
    |-radialViscousDeriv n ε V r - V r|
        ≤ 0 + (|V r| * (1 + ((n - 1 : ℕ) : ℝ)) / r + (K : ℝ)) * ε := hle
    _ ≤ (C / r + C) * ε := by
          rw [zero_add]
          exact mul_le_mul_of_nonneg_right (add_le_add hdiv_le hcoeff2) hε.le
    _ = C * ε * (1 + 1 / r) := by ring

/-- Sharp linear-in-`ε` quantitative error bound
`|u^ε(r) - u(r)| ≤ C * ε * (1 - r - log r)` valid for all `ε > 0` and `r ∈ (0, 1]` when `V` is
`K`-Lipschitz on `[0, 1)`. -/
theorem exists_radialViscousSol_sub_radialLimitSol_le_linear {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) :
    ∃ C > 0, ∀ ε > 0, ∀ r ∈ Set.Ioc 0 1,
      |radialViscousSol n ε V r - radialLimitSol V r| ≤ C * ε * (1 - r - Real.log r) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_neg_radialViscousDeriv_sub_le (n := n) hV_lip
  refine ⟨C, hC_pos, fun ε hε r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with rfl | hr_lt1
  · simp
  · have hp_int : IntervalIntegrable (fun s ↦ -radialViscousDeriv n ε V s) volume r 1 :=
      ((continuousOn_radialViscousDeriv_of_lipschitzOnWith hε hV_lip).neg.mono
        (uIcc_subset_Icc ⟨hr.1.le, hr_lt1.le⟩ ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
    have hV_int : IntervalIntegrable V volume r 1 :=
      intervalIntegrable_of_lipschitzOnWith_Ico hV_lip ⟨hr.1.le, hr_lt1.le⟩ ⟨zero_le_one, le_rfl⟩
    have hdiff :
        radialViscousSol n ε V r - radialLimitSol V r =
          ∫ s in r..1, (-radialViscousDeriv n ε V s - V s) := by
      rw [radialViscousSol_def, radialLimitSol_def, intervalIntegral.integral_symm,
        ← intervalIntegral.integral_neg, intervalIntegral.integral_sub hp_int hV_int]
    have hmaj_cont : ContinuousOn (fun s : ℝ ↦ C * ε * (1 + 1 / s)) (Set.Icc r 1) :=
      continuousOn_const.mul
        (continuousOn_const.add (continuousOn_const.div continuousOn_id
          fun s hs ↦ (hr.1.trans_le hs.1).ne'))
    have hmaj_int : IntervalIntegrable (fun s : ℝ ↦ C * ε * (1 + 1 / s)) volume r 1 :=
      (hmaj_cont.mono (by rw [uIcc_of_le hr_lt1.le])).intervalIntegrable
    have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc r 1 →
        ‖-radialViscousDeriv n ε V s - V s‖ ≤ C * ε * (1 + 1 / s) := by
      have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne1] with s hs1 hs
      rw [Real.norm_eq_abs]
      exact hC ε hε s ⟨hr.1.trans hs.1, lt_of_le_of_ne hs.2 hs1⟩
    have hval : ∫ s in r..1, (1 + 1 / s) = 1 - r - Real.log r := by
      have hd : ∀ s ∈ uIcc r 1, HasDerivAt (fun x : ℝ ↦ x + Real.log x) (1 + 1 / s) s := by
        intro s hs
        rw [uIcc_of_le hr_lt1.le] at hs
        have hs_pos : 0 < s := hr.1.trans_le hs.1
        exact (hasDerivAt_id s).add
          ((Real.hasDerivAt_log hs_pos.ne').congr_deriv (one_div s).symm)
      have hi : IntervalIntegrable (fun s : ℝ ↦ 1 + 1 / s) volume r 1 :=
        ((continuousOn_const.add (continuousOn_const.div continuousOn_id
          fun s (hs : s ∈ Set.Icc r 1) ↦ (hr.1.trans_le hs.1).ne')).mono
          (by rw [uIcc_of_le hr_lt1.le])).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, Real.log_one]
      ring
    have hbound := intervalIntegral.norm_integral_le_of_norm_le hr_lt1.le hae hmaj_int
    rw [Real.norm_eq_abs, ← hdiff, intervalIntegral.integral_const_mul, hval] at hbound
    exact hbound

/-- Sharp linear-in-`ε` spatial error bound
`|u^ε(x) - u(x)| ≤ C * ε * (1 - ‖x‖ - log ‖x‖)` valid for all `ε > 0` and
`x ∈ B(0, 1) \ {0}` when `V` is `K`-Lipschitz on `[0, 1)`. -/
theorem exists_viscousEikonalSol_sub_limitEikonalSol_le_linear
    {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) :
    ∃ C > 0, ∀ ε > 0,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0},
        |viscousEikonalSol n ε V x - limitEikonalSol n V x| ≤
          C * ε * (1 - ‖x‖ - Real.log ‖x‖) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_radialViscousSol_sub_radialLimitSol_le_linear (n := n) hV_lip
  refine ⟨C, hC_pos, fun ε hε x hx ↦ ?_⟩
  have hx_lt : ‖x‖ < 1 := by simpa using hx.1
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx.2)
  rw [viscousEikonalSol_apply, limitEikonalSol_apply]
  exact hC ε hε ‖x‖ ⟨hx_pos, hx_lt.le⟩

private lemma le_div_neg_log_mul_abs_log {ε₀ ε : ℝ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioc 0 ε₀) :
    1 ≤ |Real.log ε| / (-Real.log ε₀) := by
  have hlog_ε₀_neg : Real.log ε₀ < 0 := Real.log_neg hε₀.1 hε₀.2
  have hlog_le : Real.log ε ≤ Real.log ε₀ := Real.log_le_log hε.1 hε.2
  have habs_ε : |Real.log ε| = -Real.log ε := abs_of_neg (hlog_le.trans_lt hlog_ε₀_neg)
  rw [one_le_div (neg_pos.mpr hlog_ε₀_neg), habs_ε]
  linarith

/-- Quantitative `ε |log ε|` derivative convergence rate on `(0, ε₀]` for any `ε₀ ∈ (0, 1)` when
`V` is `K`-Lipschitz on `[0, 1)`. -/
theorem exists_neg_radialViscousDeriv_sub_rate {n : ℕ} {K : NNReal} {V : ℝ → ℝ} {ε₀ : ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ r ∈ Set.Ioo 0 1,
      |-radialViscousDeriv n ε V r - V r| ≤ C * ε * |Real.log ε| * (1 + 1 / r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_neg_radialViscousDeriv_sub_le (n := n) hV_lip
  have hneg_log_pos : 0 < -Real.log ε₀ := neg_pos.mpr (Real.log_neg hε₀.1 hε₀.2)
  refine ⟨C₀ / (-Real.log ε₀), div_pos hC₀_pos hneg_log_pos, fun ε hε r hr ↦ ?_⟩
  have h1 := hC₀ ε hε.1 r hr
  have hlog := le_div_neg_log_mul_abs_log hε₀ hε
  have hfactor : 0 ≤ C₀ * ε * (1 + 1 / r) := by
    have hr_pos : 0 < r := hr.1
    have h1r : 0 < 1 + 1 / r := by positivity
    exact mul_nonneg (mul_nonneg hC₀_pos.le hε.1.le) h1r.le
  calc
    |-radialViscousDeriv n ε V r - V r|
        ≤ (C₀ * ε * (1 + 1 / r)) * 1 := by linarith
    _ ≤ (C₀ * ε * (1 + 1 / r)) * (|Real.log ε| / (-Real.log ε₀)) :=
          mul_le_mul_of_nonneg_left hlog hfactor
    _ = (C₀ / (-Real.log ε₀)) * ε * |Real.log ε| * (1 + 1 / r) := by ring

/-- **Quantitative `ε |log ε|` radial convergence rate on `(0, ε₀]`**: for any `ε₀ ∈ (0, 1)` and
any `K`-Lipschitz potential `V` on `[0, 1)`, there exists `C > 0` such that
`|u^ε(r) - u(r)| ≤ C * ε * |log ε| * (1 - r - log r)` for all `ε ∈ (0, ε₀]` and `r ∈ (0, 1]`. -/
theorem exists_radialViscousSol_sub_radialLimitSol_rate {n : ℕ} {K : NNReal} {V : ℝ → ℝ} {ε₀ : ℝ}
    (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ r ∈ Set.Ioc 0 1,
      |radialViscousSol n ε V r - radialLimitSol V r| ≤
        C * ε * |Real.log ε| * (1 - r - Real.log r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_radialViscousSol_sub_radialLimitSol_le_linear (n := n) hV_lip
  have hneg_log_pos : 0 < -Real.log ε₀ := neg_pos.mpr (Real.log_neg hε₀.1 hε₀.2)
  refine ⟨C₀ / (-Real.log ε₀), div_pos hC₀_pos hneg_log_pos, fun ε hε r hr ↦ ?_⟩
  have h1 := hC₀ ε hε.1 r hr
  have hlog := le_div_neg_log_mul_abs_log hε₀ hε
  have hr_factor_nonneg : 0 ≤ 1 - r - Real.log r := by
    have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
    linarith [hr.2]
  have hfactor : 0 ≤ C₀ * ε * (1 - r - Real.log r) :=
    mul_nonneg (mul_nonneg hC₀_pos.le hε.1.le) hr_factor_nonneg
  calc
    |radialViscousSol n ε V r - radialLimitSol V r|
        ≤ (C₀ * ε * (1 - r - Real.log r)) * 1 := by linarith
    _ ≤ (C₀ * ε * (1 - r - Real.log r)) * (|Real.log ε| / (-Real.log ε₀)) :=
          mul_le_mul_of_nonneg_left hlog hfactor
    _ = (C₀ / (-Real.log ε₀)) * ε * |Real.log ε| * (1 - r - Real.log r) := by ring

/-- **Quantitative `ε |log ε|` spatial convergence rate on `B(0, 1) \ {0}`**: for any
`ε₀ ∈ (0, 1)` and any `K`-Lipschitz potential `V` on `[0, 1)`, there exists `C > 0` such that
`|u^ε(x) - u(x)| ≤ C * ε * |log ε| * (1 - ‖x‖ - log ‖x‖)` for all `ε ∈ (0, ε₀]` and
`x ∈ B(0, 1) \ {0}`. -/
theorem exists_viscousEikonalSol_sub_limitEikonalSol_rate {n : ℕ} {K : NNReal} {V : ℝ → ℝ}
    {ε₀ : ℝ} (hV_lip : LipschitzOnWith K V (Set.Ico 0 1)) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0},
        |viscousEikonalSol n ε V x - limitEikonalSol n V x| ≤
          C * ε * |Real.log ε| * (1 - ‖x‖ - Real.log ‖x‖) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_radialViscousSol_sub_radialLimitSol_rate (n := n) hV_lip hε₀
  refine ⟨C, hC_pos, fun ε hε x hx ↦ ?_⟩
  have hx_lt : ‖x‖ < 1 := by simpa using hx.1
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx.2)
  rw [viscousEikonalSol_apply, limitEikonalSol_apply]
  exact hC ε hε ‖x‖ ⟨hx_pos, hx_lt.le⟩

/-! ### Source-Statement Counterexamples, Joint Witness, and Origin Blow-Up -/

private lemma radialViscousSol_const_one_half_le {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    radialViscousSol n ε (fun _ ↦ 1) (1 / 2) ≤ 3 / (8 * ε) := by
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hp_le : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      -radialViscousDeriv n ε (fun _ ↦ 1) s ≤ s / ε := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hf_int : IntervalIntegrable
        (fun t : ℝ ↦ (t / s) ^ (n - 1) * Real.exp ((t - s) / ε) * (1 : ℝ)) volume 0 s :=
      ((((continuous_id.div_const s).pow (n - 1)).mul
        (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const ε))).mul
        continuous_const).intervalIntegrable 0 s
    have hg_int : IntervalIntegrable (fun t : ℝ ↦ (t / s) ^ (n - 1)) volume 0 s :=
      ((continuous_id.div_const s).pow (n - 1)).intervalIntegrable 0 s
    have hmono :
        ∫ t in (0 : ℝ)..s, (t / s) ^ (n - 1) * Real.exp ((t - s) / ε) * (1 : ℝ) ≤
          ∫ t in (0 : ℝ)..s, (t / s) ^ (n - 1) := by
      refine intervalIntegral.integral_mono_on hs_pos.le hf_int hg_int fun t ht ↦ ?_
      have hpow_nonneg : 0 ≤ (t / s) ^ (n - 1) := pow_nonneg (div_nonneg ht.1 hs_pos.le) _
      have hexp_le : Real.exp ((t - s) / ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hε.le)
      calc
        (t / s) ^ (n - 1) * Real.exp ((t - s) / ε) * 1
            ≤ (t / s) ^ (n - 1) * 1 * 1 := by gcongr
        _ = (t / s) ^ (n - 1) := by ring
    have hpow_int : ∫ t in (0 : ℝ)..s, (t / s) ^ (n - 1) = s / (n : ℝ) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun x : ℝ ↦ s * (x / s) ^ n / (n : ℝ)) ((t / s) ^ (n - 1)) t := by
        intro t _
        have hlin : HasDerivAt (fun x : ℝ ↦ x / s) (1 / s) t := by
          simpa using (hasDerivAt_id t).div_const s
        refine (((hlin.pow n).const_mul s).div_const (n : ℝ)).congr_deriv ?_
        field_simp [hs_pos.ne', hnR_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg_int, div_self hs_pos.ne', one_pow,
        zero_div, zero_pow hn.ne', mul_one, mul_zero, zero_div, sub_zero]
    rw [radialViscousDeriv_def, neg_mul, neg_neg]
    calc
      1 / ε * ∫ t in (0 : ℝ)..s, (t / s) ^ (n - 1) * Real.exp ((t - s) / ε) * 1
          ≤ 1 / ε * (s / (n : ℝ)) := by
            rw [← hpow_int]
            exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ 1 / ε * s :=
            mul_le_mul_of_nonneg_left (div_le_self hs_pos.le hnR_ge1) (by positivity)
      _ = s / ε := one_div_mul_eq_div ε s
  have hp_int : IntervalIntegrable (fun s ↦ -radialViscousDeriv n ε (fun _ ↦ 1) s)
      volume (1 / 2) 1 :=
    ((continuousOn_radialViscousDeriv hε continuousOn_const
      ⟨1, fun _ _ ↦ by norm_num⟩).neg.mono
      (uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  have hlin_int : IntervalIntegrable (fun s : ℝ ↦ s / ε) volume (1 / 2) 1 :=
    (continuous_id.div_const ε).intervalIntegrable (1 / 2) 1
  have hlin_val : ∫ s in (1 / 2 : ℝ)..1, s / ε = 3 / (8 * ε) := by
    have hd : ∀ s ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * ε)) (s / ε) s := by
      intro s _
      refine ((hasDerivAt_pow 2 s).div_const (2 * ε)).congr_deriv ?_
      field_simp [hε.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlin_int]
    field_simp [hε.ne']
    ring
  rw [radialViscousSol_def, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
    ← hlin_val]
  exact intervalIntegral.integral_mono_on (by norm_num) hp_int hlin_int hp_le

private lemma radialLimitSol_const_one_half :
    radialLimitSol (fun _ ↦ 1) (1 / 2) = 1 / 2 := by
  rw [radialLimitSol_def, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- **Counterexample to the `ε |log ε|` bound on `ε ∈ (0, 1]`**: for the constant nonnegative
Lipschitz potential `V ≡ 1` and every positive dimension `0 < n`, no positive constant `C`
satisfies `|u^ε(r) - u(r)| ≤ C * ε * |log ε| * (1 - r - log r)` for all `ε ∈ (0, 1]` and
`r ∈ (0, 1]`, because at `ε = 1` the right-hand side vanishes while `u^1(1/2) ≤ 3/8 < 1/2 = u(1/2)`.
-/
theorem errata_not_exists_rate_on_Ioc_zero_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      |radialViscousSol n ε (fun _ ↦ 1) r - radialLimitSol (fun _ ↦ 1) r| ≤
        C * ε * |Real.log ε| * (1 - r - Real.log r) := by
  rintro ⟨C, -, hC⟩
  have hspec := hC 1 ⟨zero_lt_one, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Real.log_one, abs_zero, mul_zero, zero_mul] at hspec
  have hle38 := radialViscousSol_const_one_half_le (n := n) (ε := 1) hn zero_lt_one
  rw [radialLimitSol_const_one_half] at hspec
  linarith [le_abs_self (1 / 2 - radialViscousSol n 1 (fun _ ↦ 1) (1 / 2)),
    abs_sub_comm (radialViscousSol n 1 (fun _ ↦ 1) (1 / 2)) (1 / 2)]

/-- **Counterexample to the `ε |log ε|` bound on `ε ∈ (0, 1)`**: for the constant nonnegative
Lipschitz potential `V ≡ 1` and every positive dimension `0 < n`, no positive constant `C`
satisfies `|u^ε(r) - u(r)| ≤ C * ε * |log ε| * (1 - r - log r)` for all `ε ∈ (0, 1)` and
`r ∈ (0, 1]`, because as `ε → 1⁻` the right-hand side tends to `0` at `r = 1/2` whereas
`|u^ε(1/2) - u(1/2)| ≥ 1/14 > 0` for `ε ∈ (7/8, 1)`. -/
theorem errata_not_exists_rate_on_Ioo_zero_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      |radialViscousSol n ε (fun _ ↦ 1) r - radialLimitSol (fun _ ↦ 1) r| ≤
        C * ε * |Real.log ε| * (1 - r - Real.log r) := by
  rintro ⟨C, -, hC⟩
  set K_half : ℝ := 1 - (1 / 2 : ℝ) - Real.log (1 / 2)
  have hrhs_cont : ContinuousAt (fun ε : ℝ ↦ C * ε * |Real.log ε| * K_half) 1 :=
    (((continuousAt_const.mul continuousAt_id).mul
      (Real.continuousAt_log one_ne_zero).abs).mul continuousAt_const)
  have hrhs_lim :
      Tendsto (fun ε : ℝ ↦ C * ε * |Real.log ε| * K_half) (𝓝[<] 1) (𝓝 0) := by
    have h := hrhs_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa [Real.log_one] using h
  have hev : ∀ᶠ ε in 𝓝[<] (1 : ℝ),
      (1 / 14 : ℝ) ≤ C * ε * |Real.log ε| * K_half := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (7 / 8 : ℝ) < 1)] with ε hε
    have hε_pos : 0 < ε := by linarith [hε.1]
    have hspec := hC ε ⟨hε_pos, hε.2⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    have hle := radialViscousSol_const_one_half_le (n := n) hn hε_pos
    have h38 : 3 / (8 * ε) < 3 / 7 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [hε.1]
    rw [radialLimitSol_const_one_half] at hspec
    have hgap : (1 / 14 : ℝ) ≤ |radialViscousSol n ε (fun _ ↦ 1) (1 / 2) - 1 / 2| := by
      rw [abs_sub_comm]
      linarith [le_abs_self (1 / 2 - radialViscousSol n ε (fun _ ↦ 1) (1 / 2))]
    exact hgap.trans hspec
  have h14_le_0 : (1 / 14 : ℝ) ≤ 0 := ge_of_tendsto hrhs_lim hev
  norm_num at h14_le_0

/-- **Spatial counterexample to the `ε |log ε|` bound on `ε ∈ (0, 1]`**: for `V ≡ 1` and any
`0 < n`, no positive constant `C` satisfies the spatial `ε |log ε|` bound across all
`ε ∈ (0, 1]` and `x ∈ B(0, 1) \ {0}`. -/
theorem errata_not_exists_spatial_rate_on_Ioc_zero_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0},
        |viscousEikonalSol n ε (fun _ ↦ 1) x - limitEikonalSol n (fun _ ↦ 1) x| ≤
          C * ε * |Real.log ε| * (1 - ‖x‖ - Real.log ‖x‖) := by
  rintro ⟨C, hC_pos, hC⟩
  refine errata_not_exists_rate_on_Ioc_zero_one hn ⟨C, hC_pos, fun ε hε r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with rfl | hr_lt1
  · simp
  · let x : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single ⟨0, hn⟩ 1
    have hx_norm : ‖x‖ = r := by
      dsimp [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, PiLp.norm_single, norm_one, mul_one]
    have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} := by
      refine ⟨by simpa [hx_norm] using hr_lt1, ?_⟩
      intro hx0
      rw [hx0, norm_zero] at hx_norm
      linarith [hr.1]
    simpa only [viscousEikonalSol_apply, limitEikonalSol_apply, hx_norm] using hC ε hε x hx_mem

/-- **Spatial counterexample to the `ε |log ε|` bound on `ε ∈ (0, 1)`**: for `V ≡ 1` and any
`0 < n`, no positive constant `C` satisfies the spatial `ε |log ε|` bound across all
`ε ∈ (0, 1)` and `x ∈ B(0, 1) \ {0}`. -/
theorem errata_not_exists_spatial_rate_on_Ioo_zero_one {n : ℕ} (hn : 0 < n) :
    ¬ ∃ C > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0},
        |viscousEikonalSol n ε (fun _ ↦ 1) x - limitEikonalSol n (fun _ ↦ 1) x| ≤
          C * ε * |Real.log ε| * (1 - ‖x‖ - Real.log ‖x‖) := by
  rintro ⟨C, hC_pos, hC⟩
  refine errata_not_exists_rate_on_Ioo_zero_one hn ⟨C, hC_pos, fun ε hε r hr ↦ ?_⟩
  rcases hr.2.eq_or_lt with rfl | hr_lt1
  · simp
  · let x : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single ⟨0, hn⟩ 1
    have hx_norm : ‖x‖ = r := by
      dsimp [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, PiLp.norm_single, norm_one, mul_one]
    have hx_mem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} := by
      refine ⟨by simpa [hx_norm] using hr_lt1, ?_⟩
      intro hx0
      rw [hx0, norm_zero] at hx_norm
      linarith [hr.1]
    simpa only [viscousEikonalSol_apply, limitEikonalSol_apply, hx_norm] using hC ε hε x hx_mem

/-- Three-dimensional joint instantiation witness for the quantitative `ε |log ε|` spatial
convergence rate on `ε ∈ (0, 1 / 2]` with constant potential `V ≡ 1`. -/
theorem witness_viscousEikonalSol_sub_limitEikonalSol_rate :
    ∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0},
        |viscousEikonalSol 3 ε (fun _ ↦ 1) x - limitEikonalSol 3 (fun _ ↦ 1) x| ≤
          C * ε * |Real.log ε| * (1 - ‖x‖ - Real.log ‖x‖) :=
  exists_viscousEikonalSol_sub_limitEikonalSol_rate (n := 3) (K := 0) (V := fun _ ↦ 1)
    (ε₀ := 1 / 2) (LipschitzWith.const 1).lipschitzOnWith ⟨by norm_num, by norm_num⟩

/-- Blow-up `1 - r - log r → +∞` as `r → 0⁺` of the spatial factor in the convergence-rate bound. -/
theorem tendsto_one_sub_sub_log_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ 1 - r - Real.log r) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [sub_eq_add_neg] using h1.add_atTop h2

/-- Spatial origin blow-up `1 - ‖x‖ - log ‖x‖ → +∞` as `x → 0` (`x ≠ 0`) of the rate factor on
`EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_one_sub_norm_sub_log_norm_nhds_zero {n : ℕ} :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖x‖ - Real.log ‖x‖)
      (𝓝[≠] 0) atTop := by
  have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_norm.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    exact norm_pos_iff.mpr hx
  exact tendsto_one_sub_sub_log_nhdsGT_zero.comp hnorm

end Papers.arxiv_2508_13230
