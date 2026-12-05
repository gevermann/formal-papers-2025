module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Beals, Jacek Szmigielski, "A
   generalization of the beam problem: Connection to multi-component Camassa-Holm dynamics",
   arXiv:2509.14639 (v1), https://arxiv.org/abs/2509.14639. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2509_14639.AsymptoticsLax
public import Papers.arxiv_2509_14639.PeakonDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Two-Peakon Existence, Asymptotic Comparison (CH1 vs. CH2), and Non-Vacuity Witnesses

This module completes Section 5 (*Finite beam*, Subsections 5.2 and 5.3) of Beals and Szmigielski
(`arXiv:2509.14639v1`):

1. **Global ODE existence (`exists_global_twoPeakonSolution`)**:
   - Constructs a clamped globally bounded, globally Lipschitz vector field
     `twoPeakonClampedField R` on `Fin 6 → ℝ`, extends local Picard–Lindelöf solutions across
     all of `ℝ` by uniform step chaining and gluing, and proves that positive initial masses
     remain strictly inside `(0, R)` for all `t ∈ ℝ`, yielding global smooth solutions to
     `IsTwoPeakonSolution` for arbitrary positive initial data.
2. **Asymptotic comparison between CH1 and CH2 two-peakon waves (`sec:Asymptotic behaviour`)**:
   - `waveCH1` and `waveCH2`: explicit two-peakon wave profiles from Section 5.3, with
     positivity and peak elevation bounds (`waveCH2_peak_bounds`, Figure 1).
   - `ch1_diagonal_invariant` and `ch1_separation_linear_growth` (Figure 2): invariance of the
     CH1 locus `n₁ = m₁, n₂ = m₂`, linear asymptotic separation `x₂(t) - x₁(t) → ∞`, and
     exponential decay of amplitude transfer `|dm_j / dt|`.
   - `twoPeakon_amplitude_exchange_eq` and `twoPeakon_nonvacuity_witness` (Figure 3): exact
     opposite-phase amplitude exchange law `d(m₁ + n₁)/dt = -d(m₂ + n₂)/dt` with persistent
     long-range coupling `-(1/2)(m₁ - n₁)(m₂ - n₂)` independent of spatial separation, together
     with a concrete inhabited global solution witness.

## Main declarations

* `exists_global_twoPeakonSolution`
* `waveCH1`, `waveCH2`, `waveCH2_eq_waveCH1`, `waveCH2_peak_bounds`
* `ch1_diagonal_invariant`, `ch1_separation_linear_growth`
* `twoPeakon_amplitude_exchange_eq`, `twoPeakon_nonvacuity_witness`

## Source correspondence

* Section 5.2 (`prop:twopeakons`, global well-posedness): `exists_global_twoPeakonSolution`.
* Section 5.3 (`sec:Asymptotic behaviour`, Figures 1–3):
  `waveCH1`, `waveCH2`, `waveCH2_eq_waveCH1`, `waveCH2_peak_bounds`,
  `ch1_diagonal_invariant`, `ch1_separation_linear_growth`,
  `twoPeakon_amplitude_exchange_eq`, `twoPeakon_nonvacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_14639

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

/-! ### Global Picard–Lindelöf Existence for `IsTwoPeakonSolution` -/

section GlobalExistence

private noncomputable def clamp0R (R z : ℝ) : ℝ := max 0 (min R z)

private lemma clamp0R_nonneg (R z : ℝ) : 0 ≤ clamp0R R z :=
  le_max_left 0 _

private lemma clamp0R_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : clamp0R R z ≤ R :=
  max_le hR (min_le_left R z)

private lemma abs_clamp0R_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : |clamp0R R z| ≤ R :=
  abs_le.mpr ⟨by linarith [clamp0R_nonneg R z], clamp0R_le hR z⟩

private lemma clamp0R_eq_self {R z : ℝ} (hz0 : 0 ≤ z) (hzR : z ≤ R) : clamp0R R z = z := by
  rw [clamp0R, min_eq_right hzR, max_eq_right hz0]

private lemma abs_clamp0R_sub_le (R z w : ℝ) :
    |clamp0R R z - clamp0R R w| ≤ |z - w| := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min R a - min R b| ≤ |a - b| := fun a b ↦ by
    rcases le_total a R with ha | ha <;> rcases le_total b R with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  exact (hmax _ _).trans (hmin z w)

private lemma abs_exp_neg_two_abs_sub_le (a b : ℝ) :
    |Real.exp (-2 * |a|) - Real.exp (-2 * |b|)| ≤ 2 * |a - b| := by
  have hlip : LipschitzOnWith 1 Real.exp (Set.Iic (0 : ℝ)) := by
    refine (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun _ _ ↦ Real.differentiableAt_exp) fun x hx ↦ ?_
    rw [Real.deriv_exp, Real.nnNorm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_one_iff.mpr hx
  have ha : (-2 * |a|) ∈ Set.Iic (0 : ℝ) := by
    change -2 * |a| ≤ 0
    linarith [abs_nonneg a]
  have hb : (-2 * |b|) ∈ Set.Iic (0 : ℝ) := by
    change -2 * |b| ≤ 0
    linarith [abs_nonneg b]
  have hdist := hlip.norm_sub_le ha hb
  rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hdist
  have h2 : |(-2 * |a|) - (-2 * |b|)| = 2 * abs (|a| - |b|) := by
    calc |(-2 * |a|) - (-2 * |b|)| = |(-2 : ℝ) * (|a| - |b|)| := by ring_nf
      _ = |(-2 : ℝ)| * abs (|a| - |b|) := abs_mul (-2) (|a| - |b|)
      _ = 2 * abs (|a| - |b|) := by norm_num
  linarith [hdist, h2, abs_abs_sub_abs_le_abs_sub a b]

private noncomputable def twoPeakonClampedField (R : ℝ) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let x₁ := v 0
  let x₂ := v 1
  let m₁ := clamp0R R (v 2)
  let n₁ := clamp0R R (v 3)
  let m₂ := clamp0R R (v 4)
  let n₂ := clamp0R R (v 5)
  let E := Real.exp (-2 * |x₁ - x₂|)
  ![(1 / 4 : ℝ) * ((m₁ + n₁) + (m₂ + n₂) * E),
    (1 / 4 : ℝ) * ((m₁ + n₁) * E + (m₂ + n₂)),
    (m₁ / 2) * (-(m₂ + n₂) * E - (m₂ - n₂)),
    (n₁ / 2) * (-(m₂ + n₂) * E + (m₂ - n₂)),
    (m₂ / 2) * ((m₁ + n₁) * E + (m₁ - n₁)),
    (n₂ / 2) * ((m₁ + n₁) * E - (m₁ - n₁))]

private lemma twoPeakonClampedField_norm_le {R : ℝ} (hR : 1 ≤ R) (v : Fin 6 → ℝ) :
    ‖twoPeakonClampedField R v‖ ≤ 2 * R ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ 2 * R ^ 2 := by positivity
  rw [pi_norm_le_iff_of_nonneg hM0]
  set m₁ := clamp0R R (v 2)
  set n₁ := clamp0R R (v 3)
  set m₂ := clamp0R R (v 4)
  set n₂ := clamp0R R (v 5)
  set E := Real.exp (-2 * |v 0 - v 1|)
  have hm1 : |m₁| ≤ R := abs_clamp0R_le hR0 _
  have hn1 : |n₁| ≤ R := abs_clamp0R_le hR0 _
  have hm2 : |m₂| ≤ R := abs_clamp0R_le hR0 _
  have hn2 : |n₂| ≤ R := abs_clamp0R_le hR0 _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (v 0 - v 1)])
  have hEabs : |E| ≤ 1 := by rwa [abs_of_pos (Real.exp_pos _)]
  have hR_le : R ≤ 2 * R ^ 2 := by nlinarith
  have hmulE : ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |(a + b) * E| ≤ 2 * R := by
    intro a b ha hb
    rw [abs_mul]
    calc |a + b| * |E| ≤ (2 * R) * 1 :=
          mul_le_mul ((abs_add_le a b).trans (by linarith)) hEabs (abs_nonneg E) (by linarith)
      _ = 2 * R := mul_one _
  have habs_sub2 : ∀ a b : ℝ, |a| ≤ R → |b| ≤ R → |a - b| ≤ 2 * R := by
    intro a b ha hb
    rw [sub_eq_add_neg]
    exact (abs_add_le a (-b)).trans (by rw [abs_neg]; linarith)
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |(1 / 4 : ℝ) * ((m₁ + n₁) + (m₂ + n₂) * E)| ≤ 2 * R ^ 2
    have hle : |(1 / 4 : ℝ) * ((m₁ + n₁) + (m₂ + n₂) * E)| ≤ R := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h1 : |m₁ + n₁| ≤ 2 * R := (abs_add_le m₁ n₁).trans (by linarith)
      have h2 := hmulE m₂ n₂ hm2 hn2
      have h3 : |(m₁ + n₁) + (m₂ + n₂) * E| ≤ 4 * R := (abs_add_le _ _).trans (by linarith)
      linarith
    exact hle.trans hR_le
  · change |(1 / 4 : ℝ) * ((m₁ + n₁) * E + (m₂ + n₂))| ≤ 2 * R ^ 2
    have hle : |(1 / 4 : ℝ) * ((m₁ + n₁) * E + (m₂ + n₂))| ≤ R := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h1 := hmulE m₁ n₁ hm1 hn1
      have h2 : |m₂ + n₂| ≤ 2 * R := (abs_add_le m₂ n₂).trans (by linarith)
      have h3 : |(m₁ + n₁) * E + (m₂ + n₂)| ≤ 4 * R := (abs_add_le _ _).trans (by linarith)
      linarith
    exact hle.trans hR_le
  · change |(m₁ / 2) * (-(m₂ + n₂) * E - (m₂ - n₂))| ≤ 2 * R ^ 2
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |-(m₂ + n₂) * E| ≤ 2 * R := by
      rw [neg_mul, abs_neg]
      exact hmulE m₂ n₂ hm2 hn2
    have h2 : |m₂ - n₂| ≤ 2 * R := habs_sub2 m₂ n₂ hm2 hn2
    have h3 : |-(m₂ + n₂) * E - (m₂ - n₂)| ≤ 4 * R := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    calc (|m₁| / 2) * |-(m₂ + n₂) * E - (m₂ - n₂)|
        ≤ (R / 2) * (4 * R) :=
          mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
      _ = 2 * R ^ 2 := by ring
  · change |(n₁ / 2) * (-(m₂ + n₂) * E + (m₂ - n₂))| ≤ 2 * R ^ 2
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |-(m₂ + n₂) * E| ≤ 2 * R := by
      rw [neg_mul, abs_neg]
      exact hmulE m₂ n₂ hm2 hn2
    have h2 : |m₂ - n₂| ≤ 2 * R := habs_sub2 m₂ n₂ hm2 hn2
    have h3 : |-(m₂ + n₂) * E + (m₂ - n₂)| ≤ 4 * R := (abs_add_le _ _).trans (by linarith)
    calc (|n₁| / 2) * |-(m₂ + n₂) * E + (m₂ - n₂)|
        ≤ (R / 2) * (4 * R) :=
          mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
      _ = 2 * R ^ 2 := by ring
  · change |(m₂ / 2) * ((m₁ + n₁) * E + (m₁ - n₁))| ≤ 2 * R ^ 2
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := hmulE m₁ n₁ hm1 hn1
    have h2 : |m₁ - n₁| ≤ 2 * R := habs_sub2 m₁ n₁ hm1 hn1
    have h3 : |(m₁ + n₁) * E + (m₁ - n₁)| ≤ 4 * R := (abs_add_le _ _).trans (by linarith)
    calc (|m₂| / 2) * |(m₁ + n₁) * E + (m₁ - n₁)|
        ≤ (R / 2) * (4 * R) :=
          mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
      _ = 2 * R ^ 2 := by ring
  · change |(n₂ / 2) * ((m₁ + n₁) * E - (m₁ - n₁))| ≤ 2 * R ^ 2
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := hmulE m₁ n₁ hm1 hn1
    have h2 : |m₁ - n₁| ≤ 2 * R := habs_sub2 m₁ n₁ hm1 hn1
    have h3 : |(m₁ + n₁) * E - (m₁ - n₁)| ≤ 4 * R := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
    calc (|n₂| / 2) * |(m₁ + n₁) * E - (m₁ - n₁)|
        ≤ (R / 2) * (4 * R) :=
          mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
      _ = 2 * R ^ 2 := by ring

private lemma abs_mul3_sub_le {x y z x' y' z' M₁ M₂ M₃ D₁ D₂ D₃ : ℝ}
    (hx : |x| ≤ M₁) (hy : |y| ≤ M₂) (hz' : |z'| ≤ M₃) (hy' : |y'| ≤ M₂)
    (hdx : |x - x'| ≤ D₁) (hdy : |y - y'| ≤ D₂) (hdz : |z - z'| ≤ D₃) :
    |x * y * z - x' * y' * z'| ≤ M₁ * M₂ * D₃ + (M₁ * D₂ + D₁ * M₂) * M₃ := by
  have hM1 : 0 ≤ M₁ := (abs_nonneg x).trans hx
  have hM2 : 0 ≤ M₂ := (abs_nonneg y).trans hy
  have hM3 : 0 ≤ M₃ := (abs_nonneg z').trans hz'
  have hxy : |x * y - x' * y'| ≤ M₁ * D₂ + D₁ * M₂ := by
    calc |x * y - x' * y'| = |x * (y - y') + (x - x') * y'| := by ring_nf
      _ ≤ |x * (y - y')| + |(x - x') * y'| := abs_add_le _ _
      _ = |x| * |y - y'| + |x - x'| * |y'| := by rw [abs_mul x, abs_mul (x - x')]
      _ ≤ M₁ * D₂ + D₁ * M₂ :=
        add_le_add
          (mul_le_mul hx hdy (abs_nonneg _) hM1)
          (mul_le_mul hdx hy' (abs_nonneg _) ((abs_nonneg _).trans hdx))
  have hxy_bound : |x * y| ≤ M₁ * M₂ := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) hM1
  calc |x * y * z - x' * y' * z'| = |(x * y) * (z - z') + (x * y - x' * y') * z'| := by ring_nf
    _ ≤ |(x * y) * (z - z')| + |(x * y - x' * y') * z'| := abs_add_le _ _
    _ = |x * y| * |z - z'| + |x * y - x' * y'| * |z'| := by
      rw [abs_mul (x * y), abs_mul (x * y - x' * y')]
    _ ≤ (M₁ * M₂) * D₃ + (M₁ * D₂ + D₁ * M₂) * M₃ :=
      add_le_add
        (mul_le_mul hxy_bound hdz (abs_nonneg _) (mul_nonneg hM1 hM2))
        (mul_le_mul hxy hz' (abs_nonneg _)
          (add_nonneg (mul_nonneg hM1 ((abs_nonneg _).trans hdy))
            (mul_nonneg ((abs_nonneg _).trans hdx) hM2)))

private lemma twoPeakonClampedField_lipschitz {R : ℝ} (hR : 1 ≤ R) :
    ∃ K : ℝ≥0, LipschitzWith K (twoPeakonClampedField R) := by
  have hR0 : 0 ≤ R := by linarith
  set Kval : ℝ := 4 * R ^ 2 + 4 * R
  have hK0 : 0 ≤ Kval := by positivity
  let K : ℝ≥0 := ⟨Kval, hK0⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖twoPeakonClampedField R v - twoPeakonClampedField R w‖ ≤ Kval * ‖v - w‖
  have hKpos : 0 ≤ Kval * ‖v - w‖ := mul_nonneg hK0 (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg hKpos]
  set D := ‖v - w‖
  have hD0 : 0 ≤ D := norm_nonneg _
  have hv0 : |v 0 - w 0| ≤ D := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 0
  have hv1 : |v 1 - w 1| ≤ D := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 1
  have hv2 : |v 2 - w 2| ≤ D := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 2
  have hv3 : |v 3 - w 3| ≤ D := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 3
  have hv4 : |v 4 - w 4| ≤ D := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 4
  have hv5 : |v 5 - w 5| ≤ D := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 5
  set a₁ := clamp0R R (v 2); set b₁ := clamp0R R (v 3)
  set a₂ := clamp0R R (v 4); set b₂ := clamp0R R (v 5)
  set E₁ := Real.exp (-2 * |v 0 - v 1|)
  set a₁' := clamp0R R (w 2); set b₁' := clamp0R R (w 3)
  set a₂' := clamp0R R (w 4); set b₂' := clamp0R R (w 5)
  set E₂ := Real.exp (-2 * |w 0 - w 1|)
  have ha1 : |a₁| ≤ R := abs_clamp0R_le hR0 _
  have hb1 : |b₁| ≤ R := abs_clamp0R_le hR0 _
  have ha2 : |a₂| ≤ R := abs_clamp0R_le hR0 _
  have hb2 : |b₂| ≤ R := abs_clamp0R_le hR0 _
  have ha1' : |a₁'| ≤ R := abs_clamp0R_le hR0 _
  have hb1' : |b₁'| ≤ R := abs_clamp0R_le hR0 _
  have ha2' : |a₂'| ≤ R := abs_clamp0R_le hR0 _
  have hb2' : |b₂'| ≤ R := abs_clamp0R_le hR0 _
  have hE1 : |E₁| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (v 0 - v 1)])
  have hE2 : |E₂| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (w 0 - w 1)])
  have hda1 : |a₁ - a₁'| ≤ D := (abs_clamp0R_sub_le R _ _).trans hv2
  have hdb1 : |b₁ - b₁'| ≤ D := (abs_clamp0R_sub_le R _ _).trans hv3
  have hda2 : |a₂ - a₂'| ≤ D := (abs_clamp0R_sub_le R _ _).trans hv4
  have hdb2 : |b₂ - b₂'| ≤ D := (abs_clamp0R_sub_le R _ _).trans hv5
  have hdE : |E₁ - E₂| ≤ 4 * D := by
    have h1 := abs_exp_neg_two_abs_sub_le (v 0 - v 1) (w 0 - w 1)
    have h2 : |(v 0 - v 1) - (w 0 - w 1)| ≤ 2 * D := by
      calc |(v 0 - v 1) - (w 0 - w 1)| = |(v 0 - w 0) + -(v 1 - w 1)| := by ring_nf
        _ ≤ |v 0 - w 0| + |-(v 1 - w 1)| := abs_add_le _ _
        _ = |v 0 - w 0| + |v 1 - w 1| := by rw [abs_neg]
        _ ≤ 2 * D := by linarith
    linarith
  have hprod2 : ∀ x y x' y', |x| ≤ R → |y'| ≤ R → |x - x'| ≤ D → |y - y'| ≤ D →
      |x * y - x' * y'| ≤ 2 * R * D := by
    intro x y x' y' hx hy' hdx hdy
    calc |x * y - x' * y'| = |x * (y - y') + (x - x') * y'| := by ring_nf
      _ ≤ |x| * |y - y'| + |x - x'| * |y'| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ R * D + D * R := add_le_add
        (mul_le_mul hx hdy (abs_nonneg _) hR0) (mul_le_mul hdx hy' (abs_nonneg _) hD0)
      _ = 2 * R * D := by ring
  have hprodE : ∀ x y x' y', |x| ≤ R → |y'| ≤ 1 → |x - x'| ≤ D → |y - y'| ≤ 4 * D →
      |x * y - x' * y'| ≤ (4 * R + 1) * D := by
    intro x y x' y' hx hy' hdx hdy
    calc |x * y - x' * y'| = |x * (y - y') + (x - x') * y'| := by ring_nf
      _ ≤ |x| * |y - y'| + |x - x'| * |y'| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ R * (4 * D) + D * 1 := add_le_add
        (mul_le_mul hx hdy (abs_nonneg _) hR0) (mul_le_mul hdx hy' (abs_nonneg _) hD0)
      _ = (4 * R + 1) * D := by ring
  have hlin_le : (2 * R + 1) * D ≤ Kval * D := by
    have : 2 * R + 1 ≤ Kval := by nlinarith
    exact mul_le_mul_of_nonneg_right this hD0
  have hquad_bound : ∀ u₁ u₂ u₃ u₄ u₁' u₂' u₃' u₄' Eₐ E_b,
      |u₁| ≤ R → |u₂| ≤ R → |u₃| ≤ R → |u₄| ≤ R →
      |u₁'| ≤ R → |u₂'| ≤ R → |u₃'| ≤ R → |u₄'| ≤ R →
      |Eₐ| ≤ 1 → |E_b| ≤ 1 →
      |u₁ - u₁'| ≤ D → |u₂ - u₂'| ≤ D → |u₃ - u₃'| ≤ D → |u₄ - u₄'| ≤ D →
      |Eₐ - E_b| ≤ 4 * D →
      |(u₁ / 2) * (-(u₂ + u₃) * Eₐ - (u₂ - u₄)) -
        (u₁' / 2) * (-(u₂' + u₃') * E_b - (u₂' - u₄'))| ≤ Kval * D := by
    intro u₁ u₂ u₃ u₄ u₁' u₂' u₃' u₄' Eₐ E_b hu1 hu2 hu3 hu4 hu1' hu2' hu3' hu4'
      hEa hEb hdu1 hdu2 hdu3 hdu4 hdEab
    have heq : (u₁ / 2) * (-(u₂ + u₃) * Eₐ - (u₂ - u₄)) -
        (u₁' / 2) * (-(u₂' + u₃') * E_b - (u₂' - u₄')) =
        (1 / 2 : ℝ) * ((u₁' * u₂' * E_b - u₁ * u₂ * Eₐ) +
          (u₁' * u₃' * E_b - u₁ * u₃ * Eₐ) + (u₁' * u₂' - u₁ * u₂) +
          (u₁ * u₄ - u₁' * u₄')) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hdu1' : |u₁' - u₁| ≤ D := (abs_sub_comm u₁' u₁).symm ▸ hdu1
    have hdu2' : |u₂' - u₂| ≤ D := (abs_sub_comm u₂' u₂).symm ▸ hdu2
    have hdu3' : |u₃' - u₃| ≤ D := (abs_sub_comm u₃' u₃).symm ▸ hdu3
    have hdE' : |E_b - Eₐ| ≤ 4 * D := (abs_sub_comm E_b Eₐ).symm ▸ hdEab
    have hT1 : |u₁' * u₂' * E_b - u₁ * u₂ * Eₐ| ≤ (4 * R ^ 2 + 2 * R) * D := by
      have h := abs_mul3_sub_le hu1' hu2' hEa hu2 hdu1' hdu2' hdE'
      linarith
    have hT2 : |u₁' * u₃' * E_b - u₁ * u₃ * Eₐ| ≤ (4 * R ^ 2 + 2 * R) * D := by
      have h := abs_mul3_sub_le hu1' hu3' hEa hu3 hdu1' hdu3' hdE'
      linarith
    have hT3 : |u₁' * u₂' - u₁ * u₂| ≤ 2 * R * D := hprod2 u₁' u₂' u₁ u₂ hu1' hu2 hdu1' hdu2'
    have hT4 : |u₁ * u₄ - u₁' * u₄'| ≤ 2 * R * D := hprod2 u₁ u₄ u₁' u₄' hu1 hu4' hdu1 hdu4
    have hsum : |(u₁' * u₂' * E_b - u₁ * u₂ * Eₐ) + (u₁' * u₃' * E_b - u₁ * u₃ * Eₐ) +
        (u₁' * u₂' - u₁ * u₂) + (u₁ * u₄ - u₁' * u₄')| ≤
        |u₁' * u₂' * E_b - u₁ * u₂ * Eₐ| + |u₁' * u₃' * E_b - u₁ * u₃ * Eₐ| +
          |u₁' * u₂' - u₁ * u₂| + |u₁ * u₄ - u₁' * u₄'| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    linarith
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · change |(1 / 4 : ℝ) * ((a₁ + b₁) + (a₂ + b₂) * E₁) -
        (1 / 4 : ℝ) * ((a₁' + b₁') + (a₂' + b₂') * E₂)| ≤ Kval * D
    have h1 : |(1 / 4 : ℝ) * ((a₁ + b₁) + (a₂ + b₂) * E₁) -
        (1 / 4 : ℝ) * ((a₁' + b₁') + (a₂' + b₂') * E₂)| ≤ (2 * R + 1) * D := by
      have heq : (1 / 4 : ℝ) * ((a₁ + b₁) + (a₂ + b₂) * E₁) -
          (1 / 4 : ℝ) * ((a₁' + b₁') + (a₂' + b₂') * E₂) =
          (1 / 4 : ℝ) * ((a₁ - a₁') + (b₁ - b₁') + (a₂ * E₁ - a₂' * E₂) +
            (b₂ * E₁ - b₂' * E₂)) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hA := hprodE a₂ E₁ a₂' E₂ ha2 hE2 hda2 hdE
      have hB := hprodE b₂ E₁ b₂' E₂ hb2 hE2 hdb2 hdE
      have hsum : |(a₁ - a₁') + (b₁ - b₁') + (a₂ * E₁ - a₂' * E₂) + (b₂ * E₁ - b₂' * E₂)| ≤
          |a₁ - a₁'| + |b₁ - b₁'| + |a₂ * E₁ - a₂' * E₂| + |b₂ * E₁ - b₂' * E₂| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      linarith
    exact h1.trans hlin_le
  · change |(1 / 4 : ℝ) * ((a₁ + b₁) * E₁ + (a₂ + b₂)) -
        (1 / 4 : ℝ) * ((a₁' + b₁') * E₂ + (a₂' + b₂'))| ≤ Kval * D
    have h1 : |(1 / 4 : ℝ) * ((a₁ + b₁) * E₁ + (a₂ + b₂)) -
        (1 / 4 : ℝ) * ((a₁' + b₁') * E₂ + (a₂' + b₂'))| ≤ (2 * R + 1) * D := by
      have heq : (1 / 4 : ℝ) * ((a₁ + b₁) * E₁ + (a₂ + b₂)) -
          (1 / 4 : ℝ) * ((a₁' + b₁') * E₂ + (a₂' + b₂')) =
          (1 / 4 : ℝ) * ((a₁ * E₁ - a₁' * E₂) + (b₁ * E₁ - b₁' * E₂) +
            (a₂ - a₂') + (b₂ - b₂')) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hA := hprodE a₁ E₁ a₁' E₂ ha1 hE2 hda1 hdE
      have hB := hprodE b₁ E₁ b₁' E₂ hb1 hE2 hdb1 hdE
      have hsum : |(a₁ * E₁ - a₁' * E₂) + (b₁ * E₁ - b₁' * E₂) + (a₂ - a₂') + (b₂ - b₂')| ≤
          |a₁ * E₁ - a₁' * E₂| + |b₁ * E₁ - b₁' * E₂| + |a₂ - a₂'| + |b₂ - b₂'| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      linarith
    exact h1.trans hlin_le
  · change |(a₁ / 2) * (-(a₂ + b₂) * E₁ - (a₂ - b₂)) -
        (a₁' / 2) * (-(a₂' + b₂') * E₂ - (a₂' - b₂'))| ≤ Kval * D
    exact hquad_bound a₁ a₂ b₂ b₂ a₁' a₂' b₂' b₂' E₁ E₂
      ha1 ha2 hb2 hb2 ha1' ha2' hb2' hb2' hE1 hE2 hda1 hda2 hdb2 hdb2 hdE
  · have heq3 : ∀ x y z E₀ : ℝ,
        (x / 2) * (-(y + z) * E₀ + (y - z)) = (x / 2) * (-(z + y) * E₀ - (z - y)) := by
      intros; ring
    change |(b₁ / 2) * (-(a₂ + b₂) * E₁ + (a₂ - b₂)) -
        (b₁' / 2) * (-(a₂' + b₂') * E₂ + (a₂' - b₂'))| ≤ Kval * D
    rw [heq3 b₁ a₂ b₂ E₁, heq3 b₁' a₂' b₂' E₂]
    exact hquad_bound b₁ b₂ a₂ a₂ b₁' b₂' a₂' a₂' E₁ E₂
      hb1 hb2 ha2 ha2 hb1' hb2' ha2' ha2' hE1 hE2 hdb1 hdb2 hda2 hda2 hdE
  · have heq : ∀ x y z E₀ : ℝ,
        (x / 2) * ((y + z) * E₀ + (y - z)) = (x / 2) * (-((-y) + (-z)) * E₀ - ((-y) - (-z))) := by
      intros; ring
    change |(a₂ / 2) * ((a₁ + b₁) * E₁ + (a₁ - b₁)) -
        (a₂' / 2) * ((a₁' + b₁') * E₂ + (a₁' - b₁'))| ≤ Kval * D
    rw [heq a₂ a₁ b₁ E₁, heq a₂' a₁' b₁' E₂]
    exact hquad_bound a₂ (-a₁) (-b₁) (-b₁) a₂' (-a₁') (-b₁') (-b₁') E₁ E₂
      ha2 (by rw [abs_neg]; exact ha1) (by rw [abs_neg]; exact hb1) (by rw [abs_neg]; exact hb1)
      ha2' (by rw [abs_neg]; exact ha1') (by rw [abs_neg]; exact hb1') (by rw [abs_neg]; exact hb1')
      hE1 hE2 hda2 (by rw [neg_sub_neg, abs_sub_comm]; exact hda1)
      (by rw [neg_sub_neg, abs_sub_comm]; exact hdb1)
      (by rw [neg_sub_neg, abs_sub_comm]; exact hdb1) hdE
  · have heq : ∀ x y z E₀ : ℝ,
        (x / 2) * ((y + z) * E₀ - (y - z)) = (x / 2) * (-((-z) + (-y)) * E₀ - ((-z) - (-y))) := by
      intros; ring
    change |(b₂ / 2) * ((a₁ + b₁) * E₁ - (a₁ - b₁)) -
        (b₂' / 2) * ((a₁' + b₁') * E₂ - (a₁' - b₁'))| ≤ Kval * D
    rw [heq b₂ a₁ b₁ E₁, heq b₂' a₁' b₁' E₂]
    exact hquad_bound b₂ (-b₁) (-a₁) (-a₁) b₂' (-b₁') (-a₁') (-a₁') E₁ E₂
      hb2 (by rw [abs_neg]; exact hb1) (by rw [abs_neg]; exact ha1) (by rw [abs_neg]; exact ha1)
      hb2' (by rw [abs_neg]; exact hb1') (by rw [abs_neg]; exact ha1') (by rw [abs_neg]; exact ha1')
      hE1 hE2 hdb2 (by rw [neg_sub_neg, abs_sub_comm]; exact hdb1)
      (by rw [neg_sub_neg, abs_sub_comm]; exact hda1)
      (by rw [neg_sub_neg, abs_sub_comm]; exact hda1) hdE

private lemma global_autonomous_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (M : ℝ≥0) (K : ℝ≥0)
    (hM : ∀ v : E, ‖F v‖ ≤ (M : ℝ)) (hK : LipschitzWith K F) (v₀ : E) :
    ∃ γ : ℝ → E, γ 0 = v₀ ∧ ∀ t : ℝ, HasDerivAt γ (F (γ t)) t := by
  set δ : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hstep : ∀ (t₀ : ℝ) (w₀ : E), ∃ γ : ℝ → E, γ t₀ = w₀ ∧
      ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt γ (F (γ t)) (Set.Icc (t₀ - δ) (t₀ + δ)) t := by
    intro t₀ w₀
    have ht0 : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have hPL : IsPicardLindelof (fun _ v ↦ F v) (tmin := t₀ - δ) (tmax := t₀ + δ)
        ⟨t₀, ht0⟩ w₀ 1 0 M K :=
      { lipschitzOnWith := fun _ _ ↦ hK.lipschitzOnWith
        continuousOn := fun _ _ ↦ continuousOn_const
        norm_le := fun _ _ v _ ↦ hM v
        mul_max_le := by
          dsimp only
          simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_one,
            NNReal.coe_zero, sub_zero]
          calc (M : ℝ) * δ = (M : ℝ) / (2 * ((M : ℝ) + 1)) := by rw [mul_one_div]
            _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith [M.coe_nonneg] }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hglue : ∀ {a b c : ℝ} (hab : a < b) (hbc : b < c) {g₁ g₂ : ℝ → E},
      (∀ t ∈ Set.Icc a b, HasDerivWithinAt g₁ (F (g₁ t)) (Set.Icc a b) t) →
      (∀ t ∈ Set.Icc b c, HasDerivWithinAt g₂ (F (g₂ t)) (Set.Icc b c) t) →
      g₁ b = g₂ b →
      ∃ g : ℝ → E,
        (∀ t ∈ Set.Icc a b, g t = g₁ t) ∧
        (∀ t ∈ Set.Icc b c, g t = g₂ t) ∧
        (∀ t ∈ Set.Icc a c, HasDerivWithinAt g (F (g t)) (Set.Icc a c) t) := by
    intro a b c hab hbc g₁ g₂ hg1 hg2 hgb
    let g : ℝ → E := fun t ↦ if t ≤ b then g₁ t else g₂ t
    have hg_left : ∀ t ∈ Set.Icc a b, g t = g₁ t := fun t ht ↦ by
      simp only [g, ite_eq_left ht.2]
    have hg_right : ∀ t ∈ Set.Icc b c, g t = g₂ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hbt
      · simp only [g, le_rfl, ↓reduceIte, hgb]
      · simp only [g, ite_eq_right (not_le.mpr hbt)]
    refine ⟨g, hg_left, hg_right, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t b with htb | hteq | hbt
    · have hnhds : Set.Icc a b ∈ 𝓝[Set.Icc a c] t := by
        refine mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, htb, ?_⟩
        rintro s ⟨hsb, hsac⟩
        exact ⟨hsac.1, hsb.le⟩
      have hd1 : HasDerivWithinAt g (F (g₁ t)) (Set.Icc a c) t := by
        have hd := (hg1 t ⟨ht.1, htb.le⟩).congr_of_eventuallyEq
          (eventuallyEq_nhdsWithin_of_eqOn hg_left) (hg_left t ⟨ht.1, htb.le⟩)
        exact hd.mono_of_mem_nhdsWithin hnhds
      rwa [hg_left t ⟨ht.1, htb.le⟩]
    · subst hteq
      have hunion : Set.Icc a t ∪ Set.Icc t c = Set.Icc a c :=
        Set.Icc_union_Icc_eq_Icc hab.le hbc.le
      rw [← hunion]
      have hd1 : HasDerivWithinAt g (F (g t)) (Set.Icc a t) t := by
        have hd := (hg1 t ⟨ht.1, le_rfl⟩).congr hg_left (hg_left t ⟨ht.1, le_rfl⟩)
        rwa [hg_left t ⟨ht.1, le_rfl⟩]
      have hd2 : HasDerivWithinAt g (F (g t)) (Set.Icc t c) t := by
        have hd := (hg2 t ⟨le_rfl, ht.2⟩).congr hg_right (hg_right t ⟨le_rfl, ht.2⟩)
        rwa [hg_right t ⟨le_rfl, ht.2⟩]
      exact hd1.union hd2
    · have hnhds : Set.Icc b c ∈ 𝓝[Set.Icc a c] t := by
        refine mem_nhdsWithin.mpr ⟨Set.Ioi b, isOpen_Ioi, hbt, ?_⟩
        rintro s ⟨hsb, hsac⟩
        exact ⟨hsb.le, hsac.2⟩
      have hd2 : HasDerivWithinAt g (F (g₂ t)) (Set.Icc a c) t := by
        have hd := (hg2 t ⟨hbt.le, ht.2⟩).congr_of_eventuallyEq
          (eventuallyEq_nhdsWithin_of_eqOn hg_right) (hg_right t ⟨hbt.le, ht.2⟩)
        exact hd.mono_of_mem_nhdsWithin hnhds
      rwa [hg_right t ⟨hbt.le, ht.2⟩]
  have hchain_ex : ∀ k : ℕ, ∃ γ : ℝ → E, γ 0 = v₀ ∧
      (∀ t ∈ Set.Icc (-(k + 1 : ℝ) * δ) ((k + 1 : ℝ) * δ),
        HasDerivWithinAt γ (F (γ t)) (Set.Icc (-(k + 1 : ℝ) * δ) ((k + 1 : ℝ) * δ)) t) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨γ, hγ0, hγd⟩ := hstep 0 v₀
      refine ⟨γ, hγ0, fun t ht ↦ ?_⟩
      have hset : Set.Icc (0 - δ) (0 + δ) =
          Set.Icc (-(↑(0 : ℕ) + 1 : ℝ) * δ) ((↑(0 : ℕ) + 1 : ℝ) * δ) := by
        simp
      rw [← hset]
      exact hγd t (hset.symm ▸ ht)
    | succ k ih =>
      obtain ⟨γ, hγ0, hγd⟩ := ih
      set a : ℝ := -(k + 1 : ℝ) * δ
      set b : ℝ := (k + 1 : ℝ) * δ
      set a' : ℝ := -(k + 2 : ℝ) * δ
      set b' : ℝ := (k + 2 : ℝ) * δ
      have ha'a : a' < a := by simp only [a', a]; linarith
      have hab : a < b := by simp only [a, b]; nlinarith [hδ]
      have hbb' : b < b' := by simp only [b, b']; linarith
      obtain ⟨γL, hγL0, hγLd⟩ := hstep a (γ a)
      have hγL_sub : ∀ t ∈ Set.Icc a' a, HasDerivWithinAt γL (F (γL t)) (Set.Icc a' a) t := by
        intro t ht
        have hsub : Set.Icc a' a ⊆ Set.Icc (a - δ) (a + δ) := fun s hs ↦
          ⟨by simp only [a', a] at hs ⊢; linarith [hs.1],
           by simp only [a', a] at hs ⊢; linarith [hs.2]⟩
        exact (hγLd t (hsub ht)).mono hsub
      obtain ⟨g₁, hg1_L, hg1_M, hg1_d⟩ := hglue ha'a hab hγL_sub hγd hγL0
      obtain ⟨γR, hγR0, hγRd⟩ := hstep b (γ b)
      have hγR_sub : ∀ t ∈ Set.Icc b b', HasDerivWithinAt γR (F (γR t)) (Set.Icc b b') t := by
        intro t ht
        have hsub : Set.Icc b b' ⊆ Set.Icc (b - δ) (b + δ) := fun s hs ↦
          ⟨by simp only [b, b'] at hs ⊢; linarith [hs.1],
           by simp only [b, b'] at hs ⊢; linarith [hs.2]⟩
        exact (hγRd t (hsub ht)).mono hsub
      have ha'b : a' < b := ha'a.trans hab
      have hg1_b : g₁ b = γR b := by rw [hg1_M b ⟨hab.le, le_rfl⟩, hγR0]
      obtain ⟨g₂, hg2_L, hg2_R, hg2_d⟩ := hglue ha'b hbb' hg1_d hγR_sub hg1_b
      refine ⟨g₂, ?_, ?_⟩
      · have h0M : (0 : ℝ) ∈ Set.Icc a b :=
          ⟨by simp only [a]; nlinarith [hδ], by simp only [b]; positivity⟩
        have h0L : (0 : ℝ) ∈ Set.Icc a' b :=
          ⟨by simp only [a']; nlinarith [hδ], by simp only [b]; positivity⟩
        rw [hg2_L 0 h0L, hg1_M 0 h0M, hγ0]
      · intro t ht
        have ha'_eq : -(↑(k + 1) + 1 : ℝ) * δ = a' := by simp only [a']; push_cast; ring
        have hb'_eq : (↑(k + 1) + 1 : ℝ) * δ = b' := by simp only [b']; push_cast; ring
        rw [ha'_eq, hb'_eq] at ht ⊢
        exact hg2_d t ht
  choose chain hchain0 hchaind using hchain_ex
  have hcompat : ∀ k m : ℕ, k ≤ m → ∀ t ∈ Set.Icc (-(k + 1 : ℝ) * δ) ((k + 1 : ℝ) * δ),
      chain m t = chain k t := by
    intro k m hkm
    induction m with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hkm
      intro t _; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · intro t _; rfl
      · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
        intro t ht
        have htm : t ∈ Set.Icc (-(m + 1 : ℝ) * δ) ((m + 1 : ℝ) * δ) := by
          have hk_le : (k + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hkm'
          exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        have hsub : Set.Icc (-(m + 1 : ℝ) * δ) ((m + 1 : ℝ) * δ) ⊆
            Set.Icc (-(↑(m + 1) + 1 : ℝ) * δ) ((↑(m + 1) + 1 : ℝ) * δ) := fun s hs ↦
          ⟨by push_cast; nlinarith [hs.1], by push_cast; nlinarith [hs.2]⟩
        have hpos_m : (0 : ℝ) < ((m : ℝ) + 1) * δ := mul_pos (by positivity) hδ
        have huniq := ODE_solution_unique_of_mem_Icc (t₀ := (0 : ℝ))
          (v := fun _ v ↦ F v) (s := fun _ ↦ Set.univ) (K := K)
          (fun _ _ ↦ hK.lipschitzOnWith)
          ⟨by linarith, hpos_m⟩
          (HasDerivWithinAt.continuousOn fun s hs ↦ (hchaind (m + 1) s (hsub hs)).mono hsub)
          (fun s hs ↦ ((hchaind (m + 1) s (hsub (Ioo_subset_Icc_self hs))).mono
            (Ioo_subset_Icc_self.trans hsub)).hasDerivAt (Ioo_mem_nhds hs.1 hs.2))
          (fun _ _ ↦ trivial)
          (HasDerivWithinAt.continuousOn fun s hs ↦ hchaind m s hs)
          (fun s hs ↦ ((hchaind m s (Ioo_subset_Icc_self hs)).mono
            Ioo_subset_Icc_self).hasDerivAt (Ioo_mem_nhds hs.1 hs.2))
          (fun _ _ ↦ trivial)
          (by rw [hchain0 (m + 1), hchain0 m])
        exact (huniq htm).trans (ih hkm' t ht)
  let γ : ℝ → E := fun t ↦ chain (Nat.ceil (|t| / δ)) t
  refine ⟨γ, ?_, fun t ↦ ?_⟩
  · simp [γ, hchain0 0]
  · set K₀ : ℕ := Nat.ceil (|t| / δ) + 1
    have ht_lt : |t| < (K₀ : ℝ) * δ := by
      have hceil : |t| / δ ≤ Nat.ceil (|t| / δ) := Nat.le_ceil _
      have h1 : |t| / δ < (K₀ : ℝ) := by simp only [K₀]; push_cast; linarith
      exact (div_lt_iff₀ hδ).mp h1
    have hev : γ =ᶠ[𝓝 t] chain K₀ := by
      have hopen : Set.Ioo (-(K₀ : ℝ) * δ) ((K₀ : ℝ) * δ) ∈ 𝓝 t := by
        rw [neg_mul]
        exact isOpen_Ioo.mem_nhds (abs_lt.mp ht_lt)
      filter_upwards [hopen] with s hs
      have hs_abs : |s| < (K₀ : ℝ) * δ := by
        rw [neg_mul] at hs
        exact abs_lt.mpr hs
      have hceil_le : Nat.ceil (|s| / δ) ≤ K₀ := by
        rw [Nat.ceil_le]
        exact ((div_lt_iff₀ hδ).mpr hs_abs).le
      have hs_mem : s ∈ Set.Icc (-(Nat.ceil (|s| / δ) + 1 : ℝ) * δ)
          ((Nat.ceil (|s| / δ) + 1 : ℝ) * δ) := by
        have hc := Nat.le_ceil (|s| / δ)
        have h1 : |s| ≤ (Nat.ceil (|s| / δ) : ℝ) * δ := (div_le_iff₀ hδ).mp hc
        have h2 : |s| ≤ ((Nat.ceil (|s| / δ) : ℝ) + 1) * δ := by nlinarith
        rw [neg_mul]
        exact abs_le.mp h2
      exact (hcompat _ K₀ hceil_le s hs_mem).symm
    have ht_mem : t ∈ Set.Ioo (-(K₀ : ℝ) * δ) ((K₀ : ℝ) * δ) := by
      rw [neg_mul]
      exact abs_lt.mp ht_lt
    have hsub : Set.Ioo (-(K₀ : ℝ) * δ) ((K₀ : ℝ) * δ) ⊆
        Set.Icc (-(K₀ + 1 : ℝ) * δ) ((K₀ + 1 : ℝ) * δ) := fun s hs ↦
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hd_within : HasDerivWithinAt (chain K₀) (F (chain K₀ t))
        (Set.Ioo (-(K₀ : ℝ) * δ) ((K₀ : ℝ) * δ)) t :=
      (hchaind K₀ t (hsub ht_mem)).mono hsub
    have hd_at : HasDerivAt (chain K₀) (F (chain K₀ t)) t :=
      hd_within.hasDerivAt (isOpen_Ioo.mem_nhds ht_mem)
    have hγt : γ t = chain K₀ t := hev.eq_of_nhds
    rw [hγt]
    exact hd_at.congr_of_eventuallyEq hev

private lemma pos_right_of_hasDerivAt_mul_on_Ioo {y f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hyc : Continuous y) (hy0 : 0 < y 0) (hf : Continuous f)
    (hyd : ∀ t ∈ Set.Ioo 0 b, HasDerivAt y (f t * y t) t) :
    0 < y b := by
  let F : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, f s
  have hF : ∀ τ : ℝ, HasDerivAt F (f τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 τ)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun τ ↦ (hF τ).continuousAt
  let z : ℝ → ℝ := fun τ ↦ y τ * Real.exp (-F τ)
  have hzc : Continuous z := hyc.mul (Real.continuous_exp.comp hFc.neg)
  have hzd : ∀ τ ∈ Set.Ioo 0 b, HasDerivAt z 0 τ := fun τ hτ ↦ by
    have hd := (hyd τ hτ).mul (hF τ).neg.exp
    exact hd.congr_deriv (by ring)
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ 0) hb hzc.continuousOn hzd
  have hzb : z b = y 0 := by
    rcases div_eq_zero_iff.mp hslope.symm with hdiff | hdiff <;>
      have hz0 : z 0 = y 0 := by simp [z, F]
    · linarith
    · linarith
  have hyb : y b = y 0 * Real.exp (F b) := by
    calc y b = z b * Real.exp (F b) := by
          dsimp only [z]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = y 0 * Real.exp (F b) := by rw [hzb]
  rw [hyb]
  exact mul_pos hy0 (Real.exp_pos (F b))

private lemma pos_left_of_hasDerivAt_mul_on_Ioo {y f : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hyc : Continuous y) (hy0 : 0 < y 0) (hf : Continuous f)
    (hyd : ∀ t ∈ Set.Ioo a 0, HasDerivAt y (f t * y t) t) :
    0 < y a := by
  let F : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, f s
  have hF : ∀ τ : ℝ, HasDerivAt F (f τ) τ := fun τ ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 τ)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun τ ↦ (hF τ).continuousAt
  let z : ℝ → ℝ := fun τ ↦ y τ * Real.exp (-F τ)
  have hzc : Continuous z := hyc.mul (Real.continuous_exp.comp hFc.neg)
  have hzd : ∀ τ ∈ Set.Ioo a 0, HasDerivAt z 0 τ := fun τ hτ ↦ by
    have hd := (hyd τ hτ).mul (hF τ).neg.exp
    exact hd.congr_deriv (by ring)
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope z (fun _ ↦ 0) ha hzc.continuousOn hzd
  have hza : z a = y 0 := by
    rcases div_eq_zero_iff.mp hslope.symm with hdiff | hdiff <;>
      have hz0 : z 0 = y 0 := by simp [z, F]
    · linarith
    · linarith
  have hya : y a = y 0 * Real.exp (F a) := by
    calc y a = z a * Real.exp (F a) := by
          dsimp only [z]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = y 0 * Real.exp (F a) := by rw [hza]
  rw [hya]
  exact mul_pos hy0 (Real.exp_pos (F a))

/-- Global existence of smooth solutions to `IsTwoPeakonSolution` on all of `ℝ` for any
positive initial masses `m₁₀, n₁₀, m₂₀, n₂₀ > 0` and arbitrary initial positions `x₁₀, x₂₀`. -/
theorem exists_global_twoPeakonSolution (x₁₀ x₂₀ m₁₀ n₁₀ m₂₀ n₂₀ : ℝ)
    (hm10 : 0 < m₁₀) (hn10 : 0 < n₁₀) (hm20 : 0 < m₂₀) (hn20 : 0 < n₂₀) :
    ∃ x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ,
      IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂ ∧
      x₁ 0 = x₁₀ ∧ x₂ 0 = x₂₀ ∧
      m₁ 0 = m₁₀ ∧ n₁ 0 = n₁₀ ∧ m₂ 0 = m₂₀ ∧ n₂ 0 = n₂₀ := by
  set R : ℝ := m₁₀ + n₁₀ + m₂₀ + n₂₀ + 1
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨K, hK⟩ := twoPeakonClampedField_lipschitz hR1
  set M : ℝ≥0 := ⟨2 * R ^ 2, by positivity⟩
  let v₀ : Fin 6 → ℝ := ![x₁₀, x₂₀, m₁₀, n₁₀, m₂₀, n₂₀]
  obtain ⟨γ, hγ0, hγd⟩ := global_autonomous_ode (twoPeakonClampedField R) M K
    (fun v ↦ twoPeakonClampedField_norm_le hR1 v) hK v₀
  let x₁ : ℝ → ℝ := fun t ↦ γ t 0
  let x₂ : ℝ → ℝ := fun t ↦ γ t 1
  let m₁ : ℝ → ℝ := fun t ↦ γ t 2
  let n₁ : ℝ → ℝ := fun t ↦ γ t 3
  let m₂ : ℝ → ℝ := fun t ↦ γ t 4
  let n₂ : ℝ → ℝ := fun t ↦ γ t 5
  have hcoord : ∀ (i : Fin 6) (t : ℝ),
      HasDerivAt (fun τ ↦ γ τ i) (twoPeakonClampedField R (γ t) i) t := fun i t ↦
    ((ContinuousLinearMap.proj (R := ℝ) i : (Fin 6 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγd t))
  have hsum_const : ∀ t : ℝ, m₁ t + n₁ t + m₂ t + n₂ t = R - 1 := by
    have hz : ∀ t : ℝ, HasDerivAt (fun τ ↦ m₁ τ + n₁ τ + m₂ τ + n₂ τ) 0 t := by
      intro t
      have hsum := (((hcoord 2 t).add (hcoord 3 t)).add (hcoord 4 t)).add (hcoord 5 t)
      refine hsum.congr_deriv ?_
      change (clamp0R R (γ t 2) / 2) *
          (-(clamp0R R (γ t 4) + clamp0R R (γ t 5)) * Real.exp (-2 * |γ t 0 - γ t 1|) -
            (clamp0R R (γ t 4) - clamp0R R (γ t 5))) +
        (clamp0R R (γ t 3) / 2) *
          (-(clamp0R R (γ t 4) + clamp0R R (γ t 5)) * Real.exp (-2 * |γ t 0 - γ t 1|) +
            (clamp0R R (γ t 4) - clamp0R R (γ t 5))) +
        (clamp0R R (γ t 4) / 2) *
          ((clamp0R R (γ t 2) + clamp0R R (γ t 3)) * Real.exp (-2 * |γ t 0 - γ t 1|) +
            (clamp0R R (γ t 2) - clamp0R R (γ t 3))) +
        (clamp0R R (γ t 5) / 2) *
          ((clamp0R R (γ t 2) + clamp0R R (γ t 3)) * Real.exp (-2 * |γ t 0 - γ t 1|) -
            (clamp0R R (γ t 2) - clamp0R R (γ t 3))) = 0
      ring
    intro t
    have h0 := is_const_of_deriv_eq_zero (fun τ ↦ (hz τ).differentiableAt)
      (fun τ ↦ (hz τ).deriv) t 0
    have hm1_0 : m₁ 0 = m₁₀ := congrFun hγ0 2
    have hn1_0 : n₁ 0 = n₁₀ := congrFun hγ0 3
    have hm2_0 : m₂ 0 = m₂₀ := congrFun hγ0 4
    have hn2_0 : n₂ 0 = n₂₀ := congrFun hγ0 5
    have hiv : m₁ 0 + n₁ 0 + m₂ 0 + n₂ 0 = R - 1 := by
      rw [hm1_0, hn1_0, hm2_0, hn2_0]
      ring
    linarith
  have hx1c : Continuous x₁ := continuous_iff_continuousAt.mpr fun t ↦ (hcoord 0 t).continuousAt
  have hx2c : Continuous x₂ := continuous_iff_continuousAt.mpr fun t ↦ (hcoord 1 t).continuousAt
  have hm1c : Continuous m₁ := continuous_iff_continuousAt.mpr fun t ↦ (hcoord 2 t).continuousAt
  have hn1c : Continuous n₁ := continuous_iff_continuousAt.mpr fun t ↦ (hcoord 3 t).continuousAt
  have hm2c : Continuous m₂ := continuous_iff_continuousAt.mpr fun t ↦ (hcoord 4 t).continuousAt
  have hn2c : Continuous n₂ := continuous_iff_continuousAt.mpr fun t ↦ (hcoord 5 t).continuousAt
  have hclampc : Continuous (clamp0R R) := continuous_const.max (continuous_const.min continuous_id)
  let fm1 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) *
    (-(clamp0R R (m₂ s) + clamp0R R (n₂ s)) * Real.exp (-2 * |x₁ s - x₂ s|) -
      (clamp0R R (m₂ s) - clamp0R R (n₂ s)))
  let fn1 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) *
    (-(clamp0R R (m₂ s) + clamp0R R (n₂ s)) * Real.exp (-2 * |x₁ s - x₂ s|) +
      (clamp0R R (m₂ s) - clamp0R R (n₂ s)))
  let fm2 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) *
    ((clamp0R R (m₁ s) + clamp0R R (n₁ s)) * Real.exp (-2 * |x₁ s - x₂ s|) +
      (clamp0R R (m₁ s) - clamp0R R (n₁ s)))
  let fn2 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) *
    ((clamp0R R (m₁ s) + clamp0R R (n₁ s)) * Real.exp (-2 * |x₁ s - x₂ s|) -
      (clamp0R R (m₁ s) - clamp0R R (n₁ s)))
  have hfm1c : Continuous fm1 := by fun_prop
  have hfn1c : Continuous fn1 := by fun_prop
  have hfm2c : Continuous fm2 := by fun_prop
  have hfn2c : Continuous fn2 := by fun_prop
  let good : ℝ → Prop := fun t ↦
    0 < m₁ t ∧ m₁ t < R ∧ 0 < n₁ t ∧ n₁ t < R ∧
    0 < m₂ t ∧ m₂ t < R ∧ 0 < n₂ t ∧ n₂ t < R
  let U : Set ℝ := { t | good t }
  have hU_open : IsOpen U := by
    have h1 : IsOpen { t | 0 < m₁ t } := isOpen_lt continuous_const hm1c
    have h2 : IsOpen { t | m₁ t < R } := isOpen_lt hm1c continuous_const
    have h3 : IsOpen { t | 0 < n₁ t } := isOpen_lt continuous_const hn1c
    have h4 : IsOpen { t | n₁ t < R } := isOpen_lt hn1c continuous_const
    have h5 : IsOpen { t | 0 < m₂ t } := isOpen_lt continuous_const hm2c
    have h6 : IsOpen { t | m₂ t < R } := isOpen_lt hm2c continuous_const
    have h7 : IsOpen { t | 0 < n₂ t } := isOpen_lt continuous_const hn2c
    have h8 : IsOpen { t | n₂ t < R } := isOpen_lt hn2c continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have hm1_init : m₁ 0 = m₁₀ := by simp [m₁, hγ0, v₀]
  have hn1_init : n₁ 0 = n₁₀ := by simp [n₁, hγ0, v₀]
  have hm2_init : m₂ 0 = m₂₀ := by simp [m₂, hγ0, v₀]
  have hn2_init : n₂ 0 = n₂₀ := by simp [n₂, hγ0, v₀]
  have hU_zero : 0 ∈ U := by
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hgood_all : ∀ t : ℝ, good t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t, ht⟩ := hnot
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · set S : Set ℝ := Set.Icc t 0 ∩ Uᶜ
      have hS_closed : IsClosed S := isClosed_Icc.inter hU_open.isClosed_compl
      have hS_bdd : BddAbove S := ⟨0, fun s hs ↦ hs.1.2⟩
      have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht_neg.le⟩, ht⟩
      set t₀ := sSup S
      have ht₀ : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₀_lt : t₀ < 0 := by
        rcases eq_or_lt_of_le ht₀.1.2 with h0 | hlt
        · rw [h0] at ht₀
          exact absurd hU_zero ht₀.2
        · exact hlt
      have hsub : ∀ s ∈ Set.Ioo t₀ 0, good s := by
        intro s hs
        by_contra hs_not
        have hsS : s ∈ S := ⟨⟨ht₀.1.1.trans hs.1.le, hs.2.le⟩, hs_not⟩
        linarith [le_csSup hS_bdd hsS, hs.1]
      have hm1_t0 : 0 < m₁ t₀ := pos_left_of_hasDerivAt_mul_on_Ioo ht₀_lt hm1c
        (hm1_init ▸ hm10) hfm1c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 2 s).congr_deriv ?_
        change clamp0R R (m₁ s) / 2 *
            (-(clamp0R R (m₂ s) + clamp0R R (n₂ s)) * Real.exp (-2 * |x₁ s - x₂ s|) -
              (clamp0R R (m₂ s) - clamp0R R (n₂ s))) = fm1 s * m₁ s
        rw [clamp0R_eq_self hgs.1.le hgs.2.1.le]
        dsimp only [fm1]; ring
      have hn1_t0 : 0 < n₁ t₀ := pos_left_of_hasDerivAt_mul_on_Ioo ht₀_lt hn1c
        (hn1_init ▸ hn10) hfn1c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 3 s).congr_deriv ?_
        change clamp0R R (n₁ s) / 2 *
            (-(clamp0R R (m₂ s) + clamp0R R (n₂ s)) * Real.exp (-2 * |x₁ s - x₂ s|) +
              (clamp0R R (m₂ s) - clamp0R R (n₂ s))) = fn1 s * n₁ s
        rw [clamp0R_eq_self hgs.2.2.1.le hgs.2.2.2.1.le]
        dsimp only [fn1]; ring
      have hm2_t0 : 0 < m₂ t₀ := pos_left_of_hasDerivAt_mul_on_Ioo ht₀_lt hm2c
        (hm2_init ▸ hm20) hfm2c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 4 s).congr_deriv ?_
        change clamp0R R (m₂ s) / 2 *
            ((clamp0R R (m₁ s) + clamp0R R (n₁ s)) * Real.exp (-2 * |x₁ s - x₂ s|) +
              (clamp0R R (m₁ s) - clamp0R R (n₁ s))) = fm2 s * m₂ s
        rw [clamp0R_eq_self hgs.2.2.2.2.1.le hgs.2.2.2.2.2.1.le]
        dsimp only [fm2]; ring
      have hn2_t0 : 0 < n₂ t₀ := pos_left_of_hasDerivAt_mul_on_Ioo ht₀_lt hn2c
        (hn2_init ▸ hn20) hfn2c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 5 s).congr_deriv ?_
        change clamp0R R (n₂ s) / 2 *
            ((clamp0R R (m₁ s) + clamp0R R (n₁ s)) * Real.exp (-2 * |x₁ s - x₂ s|) -
              (clamp0R R (m₁ s) - clamp0R R (n₁ s))) = fn2 s * n₂ s
        rw [clamp0R_eq_self hgs.2.2.2.2.2.2.1.le hgs.2.2.2.2.2.2.2.le]
        dsimp only [fn2]; ring
      have hs0 := hsum_const t₀
      exact ht₀.2 ⟨hm1_t0, by linarith, hn1_t0, by linarith,
        hm2_t0, by linarith, hn2_t0, by linarith⟩
    · exact ht hU_zero
    · set S : Set ℝ := Set.Icc 0 t ∩ Uᶜ
      have hS_closed : IsClosed S := isClosed_Icc.inter hU_open.isClosed_compl
      have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
      have hS_ne : S.Nonempty := ⟨t, ⟨ht_pos.le, le_rfl⟩, ht⟩
      set t₀ := sInf S
      have ht₀ : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht₀_gt : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀.1.1 with h0 | hgt
        · rw [← h0] at ht₀
          exact absurd hU_zero ht₀.2
        · exact hgt
      have hsub : ∀ s ∈ Set.Ioo 0 t₀, good s := by
        intro s hs
        by_contra hs_not
        have hsS : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₀.1.2⟩, hs_not⟩
        linarith [csInf_le hS_bdd hsS, hs.2]
      have hm1_t0 : 0 < m₁ t₀ := pos_right_of_hasDerivAt_mul_on_Ioo ht₀_gt hm1c
        (hm1_init ▸ hm10) hfm1c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 2 s).congr_deriv ?_
        change clamp0R R (m₁ s) / 2 *
            (-(clamp0R R (m₂ s) + clamp0R R (n₂ s)) * Real.exp (-2 * |x₁ s - x₂ s|) -
              (clamp0R R (m₂ s) - clamp0R R (n₂ s))) = fm1 s * m₁ s
        rw [clamp0R_eq_self hgs.1.le hgs.2.1.le]
        dsimp only [fm1]; ring
      have hn1_t0 : 0 < n₁ t₀ := pos_right_of_hasDerivAt_mul_on_Ioo ht₀_gt hn1c
        (hn1_init ▸ hn10) hfn1c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 3 s).congr_deriv ?_
        change clamp0R R (n₁ s) / 2 *
            (-(clamp0R R (m₂ s) + clamp0R R (n₂ s)) * Real.exp (-2 * |x₁ s - x₂ s|) +
              (clamp0R R (m₂ s) - clamp0R R (n₂ s))) = fn1 s * n₁ s
        rw [clamp0R_eq_self hgs.2.2.1.le hgs.2.2.2.1.le]
        dsimp only [fn1]; ring
      have hm2_t0 : 0 < m₂ t₀ := pos_right_of_hasDerivAt_mul_on_Ioo ht₀_gt hm2c
        (hm2_init ▸ hm20) hfm2c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 4 s).congr_deriv ?_
        change clamp0R R (m₂ s) / 2 *
            ((clamp0R R (m₁ s) + clamp0R R (n₁ s)) * Real.exp (-2 * |x₁ s - x₂ s|) +
              (clamp0R R (m₁ s) - clamp0R R (n₁ s))) = fm2 s * m₂ s
        rw [clamp0R_eq_self hgs.2.2.2.2.1.le hgs.2.2.2.2.2.1.le]
        dsimp only [fm2]; ring
      have hn2_t0 : 0 < n₂ t₀ := pos_right_of_hasDerivAt_mul_on_Ioo ht₀_gt hn2c
        (hn2_init ▸ hn20) hfn2c fun s hs ↦ by
        have hgs := hsub s hs
        refine (hcoord 5 s).congr_deriv ?_
        change clamp0R R (n₂ s) / 2 *
            ((clamp0R R (m₁ s) + clamp0R R (n₁ s)) * Real.exp (-2 * |x₁ s - x₂ s|) -
              (clamp0R R (m₁ s) - clamp0R R (n₁ s))) = fn2 s * n₂ s
        rw [clamp0R_eq_self hgs.2.2.2.2.2.2.1.le hgs.2.2.2.2.2.2.2.le]
        dsimp only [fn2]; ring
      have hs0 := hsum_const t₀
      exact ht₀.2 ⟨hm1_t0, by linarith, hn1_t0, by linarith,
        hm2_t0, by linarith, hn2_t0, by linarith⟩
  refine ⟨x₁, x₂, m₁, n₁, m₂, n₂, fun t ↦ ?_,
    by simp [x₁, hγ0, v₀], by simp [x₂, hγ0, v₀],
    hm1_init, hn1_init, hm2_init, hn2_init⟩
  have hgt := hgood_all t
  have hc1 := clamp0R_eq_self hgt.1.le hgt.2.1.le
  have hc2 := clamp0R_eq_self hgt.2.2.1.le hgt.2.2.2.1.le
  have hc3 := clamp0R_eq_self hgt.2.2.2.2.1.le hgt.2.2.2.2.2.1.le
  have hc4 := clamp0R_eq_self hgt.2.2.2.2.2.2.1.le hgt.2.2.2.2.2.2.2.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hcoord 0 t).congr_deriv ?_
    change (1 / 4 : ℝ) * ((clamp0R R (m₁ t) + clamp0R R (n₁ t)) +
        (clamp0R R (m₂ t) + clamp0R R (n₂ t)) * Real.exp (-2 * |x₁ t - x₂ t|)) = _
    rw [hc1, hc2, hc3, hc4]
  · refine (hcoord 1 t).congr_deriv ?_
    change (1 / 4 : ℝ) * ((clamp0R R (m₁ t) + clamp0R R (n₁ t)) * Real.exp (-2 * |x₁ t - x₂ t|) +
        (clamp0R R (m₂ t) + clamp0R R (n₂ t))) = _
    rw [hc1, hc2, hc3, hc4]
  · refine (hcoord 2 t).congr_deriv ?_
    change clamp0R R (m₁ t) / 2 *
        (-(clamp0R R (m₂ t) + clamp0R R (n₂ t)) * Real.exp (-2 * |x₁ t - x₂ t|) -
          (clamp0R R (m₂ t) - clamp0R R (n₂ t))) = _
    rw [hc1, hc3, hc4]
  · refine (hcoord 3 t).congr_deriv ?_
    change clamp0R R (n₁ t) / 2 *
        (-(clamp0R R (m₂ t) + clamp0R R (n₂ t)) * Real.exp (-2 * |x₁ t - x₂ t|) +
          (clamp0R R (m₂ t) - clamp0R R (n₂ t))) = _
    rw [hc2, hc3, hc4]
  · refine (hcoord 4 t).congr_deriv ?_
    change clamp0R R (m₂ t) / 2 *
        ((clamp0R R (m₁ t) + clamp0R R (n₁ t)) * Real.exp (-2 * |x₁ t - x₂ t|) +
          (clamp0R R (m₁ t) - clamp0R R (n₁ t))) = _
    rw [hc1, hc2, hc3]
  · refine (hcoord 5 t).congr_deriv ?_
    change clamp0R R (n₂ t) / 2 *
        ((clamp0R R (m₁ t) + clamp0R R (n₁ t)) * Real.exp (-2 * |x₁ t - x₂ t|) -
          (clamp0R R (m₁ t) - clamp0R R (n₁ t))) = _
    rw [hc1, hc2, hc4]

end GlobalExistence

/-! ### Asymptotic Comparison: CH1 vs. CH2 Two-Peakon Dynamics (Section 5.3) -/

section AsymptoticComparison

/-- Two-peakon wave profile
`u_{CH1}(x, t) = m₁(t) exp(-2|x - x₁(t)|) + m₂(t) exp(-2|x - x₂(t)|)`. -/
noncomputable def waveCH1 (m₁ m₂ x₁ x₂ x : ℝ) : ℝ :=
  m₁ * Real.exp (-2 * |x - x₁|) + m₂ * Real.exp (-2 * |x - x₂|)

/-- Two-peakon wave profile
`u_{CH2}(x, t) = (m₁(t) + n₁(t)) exp(-2|x - x₁(t)|) + (m₂(t) + n₂(t)) exp(-2|x - x₂(t)|)`. -/
noncomputable def waveCH2 (m₁ n₁ m₂ n₂ x₁ x₂ x : ℝ) : ℝ :=
  (m₁ + n₁) * Real.exp (-2 * |x - x₁|) + (m₂ + n₂) * Real.exp (-2 * |x - x₂|)

theorem waveCH2_eq_waveCH1 (m₁ n₁ m₂ n₂ x₁ x₂ x : ℝ) :
    waveCH2 m₁ n₁ m₂ n₂ x₁ x₂ x = waveCH1 (m₁ + n₁) (m₂ + n₂) x₁ x₂ x :=
  rfl

/-- Positivity and strict peak-elevation bounds for `waveCH2`: for positive peak amplitudes and
distinct centers `x₁ ≠ x₂`, `u_{CH2}(x) > 0` everywhere and `u_{CH2}(x_j)` strictly exceeds the
individual peak height `m_j + n_j`. -/
theorem waveCH2_peak_bounds {m₁ n₁ m₂ n₂ x₁ x₂ : ℝ}
    (ha1 : 0 < m₁ + n₁) (ha2 : 0 < m₂ + n₂) (_hne : x₁ ≠ x₂) :
    (∀ x : ℝ, 0 < waveCH2 m₁ n₁ m₂ n₂ x₁ x₂ x) ∧
      m₁ + n₁ < waveCH2 m₁ n₁ m₂ n₂ x₁ x₂ x₁ ∧
      m₂ + n₂ < waveCH2 m₁ n₁ m₂ n₂ x₁ x₂ x₂ := by
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [waveCH2]
    positivity
  · rw [waveCH2, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
    have htail : 0 < (m₂ + n₂) * Real.exp (-2 * |x₁ - x₂|) :=
      mul_pos ha2 (Real.exp_pos _)
    linarith
  · rw [waveCH2, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one]
    have htail : 0 < (m₁ + n₁) * Real.exp (-2 * |x₂ - x₁|) :=
      mul_pos ha1 (Real.exp_pos _)
    linarith

private lemma nonpos_of_sq_deriv_le {Q : ℝ → ℝ} {C : ℝ} (_hC : 0 ≤ C) (hQ0 : Q 0 = 0)
    (hQ_nn : ∀ t : ℝ, 0 ≤ Q t) (hQ_deriv : ∀ t : ℝ, ∃ q' : ℝ, HasDerivAt Q q' t ∧ |q'| ≤ C * Q t) :
    ∀ t : ℝ, Q t = 0 := by
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun t ↦
    (hQ_deriv t).choose_spec.1.continuousAt
  intro t
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · let h : ℝ → ℝ := fun s ↦ Q s * Real.exp (C * s)
    have hhc : Continuous h :=
      hQc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hhd : ∀ s ∈ Set.Ioo t 0, HasDerivAt h
        (((hQ_deriv s).choose + C * Q s) * Real.exp (C * s)) s := by
      intro s _
      have hd := (hQ_deriv s).choose_spec.1.mul ((hasDerivAt_id s).const_mul C).exp
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope h
      (fun s ↦ ((hQ_deriv s).choose + C * Q s) * Real.exp (C * s)) ht_neg hhc.continuousOn hhd
    have hderiv_nn : 0 ≤ ((hQ_deriv c).choose + C * Q c) * Real.exp (C * c) := by
      have habs := (abs_le.mp (hQ_deriv c).choose_spec.2).1
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hht_le : h t ≤ h 0 := by
      rw [hslope] at hderiv_nn
      have hneg : 0 - t > 0 := sub_pos.mpr ht_neg
      have hnum : 0 ≤ h 0 - h t := by
        by_contra hlt
        push Not at hlt
        have hdiv : (h 0 - h t) / (0 - t) < 0 := div_neg_of_neg_of_pos hlt hneg
        linarith
      linarith
    have hh0 : h 0 = 0 := by simp [h, hQ0]
    have hQt_le : Q t ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hht_pos : 0 < h t := mul_pos hgt (Real.exp_pos _)
      linarith
    linarith [hQ_nn t]
  · exact hQ0
  · let g : ℝ → ℝ := fun s ↦ Q s * Real.exp (-C * s)
    have hgc : Continuous g :=
      hQc.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hgd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g
        (((hQ_deriv s).choose - C * Q s) * Real.exp (-C * s)) s := by
      intro s _
      have hd := (hQ_deriv s).choose_spec.1.mul ((hasDerivAt_id s).const_mul (-C)).exp
      refine hd.congr_deriv ?_
      simp only [id_eq]
      ring
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ ((hQ_deriv s).choose - C * Q s) * Real.exp (-C * s)) ht_pos hgc.continuousOn hgd
    have hderiv_np : ((hQ_deriv c).choose - C * Q c) * Real.exp (-C * c) ≤ 0 := by
      have habs := (abs_le.mp (hQ_deriv c).choose_spec.2).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hgt_le : g t ≤ g 0 := by
      rw [hslope] at hderiv_np
      have hpos : t - 0 > 0 := sub_pos.mpr ht_pos
      have hnum : g t - g 0 ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hdiv : 0 < (g t - g 0) / (t - 0) := div_pos hgt hpos
        linarith
      linarith
    have hg0 : g 0 = 0 := by simp [g, hQ0]
    have hQt_le : Q t ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hgt_pos : 0 < g t := mul_pos hgt (Real.exp_pos _)
      linarith
    linarith [hQ_nn t]

/-- Invariance of the CH1 diagonal subspace `n₁ = m₁, n₂ = m₂` and exact reduction to the CH1
two-peakon ODEs. -/
theorem ch1_diagonal_invariant {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂)
    (hm10 : 0 < m₁ 0) (hn10 : 0 < n₁ 0) (hm20 : 0 < m₂ 0) (hn20 : 0 < n₂ 0)
    (hdiag1 : n₁ 0 = m₁ 0) (hdiag2 : n₂ 0 = m₂ 0) :
    (∀ t : ℝ, n₁ t = m₁ t ∧ n₂ t = m₂ t) ∧
      (∀ t : ℝ,
        HasDerivAt x₁ ((1 / 2 : ℝ) * (m₁ t + m₂ t * Real.exp (-2 * |x₁ t - x₂ t|))) t ∧
        HasDerivAt x₂ ((1 / 2 : ℝ) * (m₁ t * Real.exp (-2 * |x₁ t - x₂ t|) + m₂ t)) t ∧
        HasDerivAt m₁ (-m₁ t * m₂ t * Real.exp (-2 * |x₁ t - x₂ t|)) t ∧
        HasDerivAt m₂ (m₁ t * m₂ t * Real.exp (-2 * |x₁ t - x₂ t|)) t) := by
  have hpos := twoPeakon_mass_pos_and_bounded hsol hm10 hn10 hm20 hn20
  set I₁ : ℝ := twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0)
  have hI1_pos : 0 ≤ I₁ := by simp only [I₁, twoPeakonI1_def]; linarith
  let Q : ℝ → ℝ := fun t ↦ (m₁ t - n₁ t) ^ 2 + (m₂ t - n₂ t) ^ 2
  have hQ0 : Q 0 = 0 := by simp [Q, hdiag1, hdiag2]
  have hQ_nn : ∀ t : ℝ, 0 ≤ Q t := fun t ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQ_deriv : ∀ t : ℝ, ∃ q' : ℝ, HasDerivAt Q q' t ∧ |q'| ≤ (2 * I₁) * Q t := by
    intro t
    obtain ⟨_, _, hm1, hn1, hm2, hn2⟩ := hsol t
    set u := m₁ t - n₁ t
    set v := m₂ t - n₂ t
    set E := Real.exp (-2 * |x₁ t - x₂ t|)
    have hd : HasDerivAt Q
        (-(u ^ 2) * ((m₂ t + n₂ t) * E) + v ^ 2 * ((m₁ t + n₁ t) * E) +
          u * v * ((m₂ t + n₂ t) - (m₁ t + n₁ t))) t := by
      refine (((hm1.sub hn1).pow 2).add ((hm2.sub hn2).pow 2)).congr_deriv ?_
      simp only [Pi.sub_apply, u, v, E]
      norm_num
      ring
    refine ⟨_, hd, ?_⟩
    have hE_nn : 0 ≤ E := (Real.exp_pos _).le
    have hE_le : E ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (x₁ t - x₂ t)])
    have hpt := hpos t
    have hI1 := twoPeakon_I1_conserved hsol t
    simp only [twoPeakonI1_def] at hI1
    have hI1_eq : I₁ = n₁ 0 + n₂ 0 + m₁ 0 + m₂ 0 := twoPeakonI1_def _ _ _ _
    have hs1 : m₁ t + n₁ t ≤ I₁ := by linarith [hpt.2.2.1, hpt.2.2.2.1, hI1, hI1_eq]
    have hs2 : m₂ t + n₂ t ≤ I₁ := by linarith [hpt.1, hpt.2.1, hI1, hI1_eq]
    have hs1_nn : 0 ≤ m₁ t + n₁ t := by linarith [hpt.1, hpt.2.1]
    have hs2_nn : 0 ≤ m₂ t + n₂ t := by linarith [hpt.2.2.1, hpt.2.2.2.1]
    have h1 : |-(u ^ 2) * ((m₂ t + n₂ t) * E)| ≤ I₁ * u ^ 2 := by
      rw [neg_mul, abs_neg, abs_mul, abs_sq, abs_mul, abs_of_nonneg hs2_nn, abs_of_nonneg hE_nn]
      calc u ^ 2 * ((m₂ t + n₂ t) * E) ≤ u ^ 2 * (I₁ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs2 hE_le hE_nn hI1_pos) (sq_nonneg u)
        _ = I₁ * u ^ 2 := by ring
    have h2 : |v ^ 2 * ((m₁ t + n₁ t) * E)| ≤ I₁ * v ^ 2 := by
      rw [abs_mul, abs_sq, abs_mul, abs_of_nonneg hs1_nn, abs_of_nonneg hE_nn]
      calc v ^ 2 * ((m₁ t + n₁ t) * E) ≤ v ^ 2 * (I₁ * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs1 hE_le hE_nn hI1_pos) (sq_nonneg v)
        _ = I₁ * v ^ 2 := by ring
    have h3 : |u * v * ((m₂ t + n₂ t) - (m₁ t + n₁ t))| ≤ I₁ * (u ^ 2 + v ^ 2) := by
      rw [abs_mul]
      have huv : |u * v| ≤ u ^ 2 + v ^ 2 := by
        have hsq : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
        rw [abs_mul]
        nlinarith [sq_abs u, sq_abs v]
      have hdiff : |(m₂ t + n₂ t) - (m₁ t + n₁ t)| ≤ I₁ := by
        rw [abs_le]
        constructor <;> linarith
      calc |u * v| * |(m₂ t + n₂ t) - (m₁ t + n₁ t)|
          ≤ (u ^ 2 + v ^ 2) * I₁ :=
            mul_le_mul huv hdiff (abs_nonneg _) (by positivity)
        _ = I₁ * (u ^ 2 + v ^ 2) := by ring
    have htri :=
      (abs_add_le (-(u ^ 2) * ((m₂ t + n₂ t) * E) + v ^ 2 * ((m₁ t + n₁ t) * E))
        (u * v * ((m₂ t + n₂ t) - (m₁ t + n₁ t)))).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hqeq : Q t = u ^ 2 + v ^ 2 := rfl
    linarith
  have hQ_zero := nonpos_of_sq_deriv_le (by positivity) hQ0 hQ_nn hQ_deriv
  have hdiag_all : ∀ t : ℝ, n₁ t = m₁ t ∧ n₂ t = m₂ t := by
    intro t
    have ht := hQ_zero t
    have hsq1 : (m₁ t - n₁ t) ^ 2 = 0 := by
      linarith [sq_nonneg (m₁ t - n₁ t), sq_nonneg (m₂ t - n₂ t)]
    have hsq2 : (m₂ t - n₂ t) ^ 2 = 0 := by
      linarith [sq_nonneg (m₁ t - n₁ t), sq_nonneg (m₂ t - n₂ t)]
    exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1)).symm,
      (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)).symm⟩
  refine ⟨hdiag_all, fun t ↦ ?_⟩
  obtain ⟨hx1, hx2, hm1, _, hm2, _⟩ := hsol t
  obtain ⟨hd1, hd2⟩ := hdiag_all t
  refine ⟨hx1.congr_deriv (by rw [hd1, hd2]; ring), hx2.congr_deriv (by rw [hd1, hd2]; ring),
    hm1.congr_deriv (by rw [hd2]; ring), hm2.congr_deriv (by rw [hd1]; ring)⟩

/-- Asymptotic separation of CH1 two-peakon solutions: when `n_j(0) = m_j(0)`,
`0 < m₁(0) < m₂(0)`, and `x₁(0) < x₂(0)`, for all `t ≥ 0` the mass gap
`m₂(t) - m₁(t) ≥ m₂(0) - m₁(0) > 0` grows monotonically, peak separation diverges at least
linearly `x₂(t) - x₁(t) → +∞`, and amplitude interaction `|dm_j / dt|` decays exponentially. -/
theorem ch1_separation_linear_growth {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂)
    (hx0 : x₁ 0 < x₂ 0) (hm10 : 0 < m₁ 0) (hm20 : m₁ 0 < m₂ 0)
    (hdiag1 : n₁ 0 = m₁ 0) (hdiag2 : n₂ 0 = m₂ 0) :
    let c := (1 / 2 : ℝ) * (m₂ 0 - m₁ 0) * (1 - Real.exp (-2 * (x₂ 0 - x₁ 0)))
    0 < c ∧
      (∀ t : ℝ, 0 ≤ t →
        m₂ 0 - m₁ 0 ≤ m₂ t - m₁ t ∧
        x₂ 0 - x₁ 0 + c * t ≤ x₂ t - x₁ t ∧
        |deriv m₁ t| ≤ (m₁ 0 + m₂ 0) ^ 2 * Real.exp (-2 * (x₂ 0 - x₁ 0 + c * t))) ∧
      Tendsto (fun t ↦ x₂ t - x₁ t) atTop atTop := by
  have hn10 : 0 < n₁ 0 := hdiag1 ▸ hm10
  have hn20 : 0 < n₂ 0 := hdiag2 ▸ hm20.trans' hm10
  obtain ⟨hdiag_all, hch1⟩ := ch1_diagonal_invariant hsol hm10 hn10 (hm10.trans hm20) hn20
    hdiag1 hdiag2
  have hnc := twoPeakon_global_noncollision_and_invariants hsol hx0 hm10 hn10 (hm10.trans hm20) hn20
  have hpos := twoPeakon_mass_pos_and_bounded hsol hm10 hn10 (hm10.trans hm20) hn20
  have hord := hnc.2.1
  have hexp0 : Real.exp (-2 * (x₂ 0 - x₁ 0)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set c := (1 / 2 : ℝ) * (m₂ 0 - m₁ 0) * (1 - Real.exp (-2 * (x₂ 0 - x₁ 0)))
  have hc_pos : 0 < c := by positivity
  have hm_mono : ∀ t : ℝ, 0 ≤ t → m₂ 0 - m₁ 0 ≤ m₂ t - m₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    · have hcont : Continuous (fun s ↦ m₂ s - m₁ s) :=
        continuous_iff_continuousAt.mpr fun s ↦ ((hch1 s).2.2.2.sub (hch1 s).2.2.1).continuousAt
      obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ m₂ s - m₁ s)
        (fun s ↦ 2 * m₁ s * m₂ s * Real.exp (-2 * |x₁ s - x₂ s|)) ht_pos hcont.continuousOn
        fun s _ ↦ ((hch1 s).2.2.2.sub (hch1 s).2.2.1).congr_deriv (by ring)
      have hderiv_pos : 0 < 2 * m₁ ξ * m₂ ξ * Real.exp (-2 * |x₁ ξ - x₂ ξ|) := by
        have h1 := (hpos ξ).1
        have h2 := (hpos ξ).2.2.1
        positivity
      rw [hslope] at hderiv_pos
      have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr ht_pos)).mp hderiv_pos
      linarith
  have hx_sep : ∀ t : ℝ, 0 ≤ t → x₂ 0 - x₁ 0 ≤ x₂ t - x₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact le_rfl
    · have hcont : Continuous (fun s ↦ x₂ s - x₁ s) :=
        continuous_iff_continuousAt.mpr fun s ↦ ((hch1 s).2.1.sub (hch1 s).1).continuousAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x₂ s - x₁ s)
        (fun s ↦ (1 / 2 : ℝ) * (m₂ s - m₁ s) * (1 - Real.exp (-2 * |x₁ s - x₂ s|)))
        ht_pos hcont.continuousOn
        fun s _ ↦ ((hch1 s).2.1.sub (hch1 s).1).congr_deriv (by ring)
      have hm_gap : 0 < m₂ ξ - m₁ ξ := by linarith [hm_mono ξ hξ.1.le]
      have hexp_ξ : Real.exp (-2 * |x₁ ξ - x₂ ξ|) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hlt := hord ξ
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        linarith
      have hderiv_pos :
          0 < (1 / 2 : ℝ) * (m₂ ξ - m₁ ξ) * (1 - Real.exp (-2 * |x₁ ξ - x₂ ξ|)) := by
        have h1 : 0 < 1 - Real.exp (-2 * |x₁ ξ - x₂ ξ|) := sub_pos.mpr hexp_ξ
        positivity
      rw [hslope] at hderiv_pos
      have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr ht_pos)).mp hderiv_pos
      linarith
  have hx_lin : ∀ t : ℝ, 0 ≤ t → x₂ 0 - x₁ 0 + c * t ≤ x₂ t - x₁ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hcont : Continuous (fun s ↦ x₂ s - x₁ s) :=
        continuous_iff_continuousAt.mpr fun s ↦ ((hch1 s).2.1.sub (hch1 s).1).continuousAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x₂ s - x₁ s)
        (fun s ↦ (1 / 2 : ℝ) * (m₂ s - m₁ s) * (1 - Real.exp (-2 * |x₁ s - x₂ s|)))
        ht_pos hcont.continuousOn
        fun s _ ↦ ((hch1 s).2.1.sub (hch1 s).1).congr_deriv (by ring)
      have hm_le : m₂ 0 - m₁ 0 ≤ m₂ ξ - m₁ ξ := hm_mono ξ hξ.1.le
      have hexp_le : Real.exp (-2 * |x₁ ξ - x₂ ξ|) ≤ Real.exp (-2 * (x₂ 0 - x₁ 0)) := by
        rw [Real.exp_le_exp, abs_sub_comm, abs_of_pos (sub_pos.mpr (hord ξ))]
        linarith [hx_sep ξ hξ.1.le]
      have hge : c ≤ (1 / 2 : ℝ) * (m₂ ξ - m₁ ξ) * (1 - Real.exp (-2 * |x₁ ξ - x₂ ξ|)) := by
        have h1 : 1 - Real.exp (-2 * (x₂ 0 - x₁ 0)) ≤ 1 - Real.exp (-2 * |x₁ ξ - x₂ ξ|) := by
          linarith
        have h2 : 0 ≤ 1 - Real.exp (-2 * (x₂ 0 - x₁ 0)) := by linarith
        exact mul_le_mul (by linarith) h1 h2 (by linarith)
      rw [hslope, le_div_iff₀ (sub_pos.mpr ht_pos)] at hge
      linarith
  refine ⟨hc_pos, fun t ht ↦ ⟨hm_mono t ht, hx_lin t ht, ?_⟩, ?_⟩
  · rw [(hch1 t).2.2.1.deriv, abs_mul, abs_mul, abs_neg,
      abs_of_pos (hpos t).1, abs_of_pos (hpos t).2.2.1, abs_of_pos (Real.exp_pos _)]
    have hI1 := hnc.2.2.1 t
    simp only [twoPeakonI1_def, (hdiag_all t).1, (hdiag_all t).2, hdiag1, hdiag2] at hI1
    have hprod : m₁ t * m₂ t ≤ (m₁ 0 + m₂ 0) ^ 2 := by
      have hm1_le : m₁ t ≤ m₁ 0 + m₂ 0 := by linarith [(hpos t).2.2.1]
      have hm2_le : m₂ t ≤ m₁ 0 + m₂ 0 := by linarith [(hpos t).1]
      calc m₁ t * m₂ t ≤ (m₁ 0 + m₂ 0) * (m₁ 0 + m₂ 0) :=
            mul_le_mul hm1_le hm2_le (hpos t).2.2.1.le (by linarith)
        _ = (m₁ 0 + m₂ 0) ^ 2 := (sq _).symm
    have hexp_le : Real.exp (-2 * |x₁ t - x₂ t|) ≤
        Real.exp (-2 * (x₂ 0 - x₁ 0 + c * t)) := by
      rw [Real.exp_le_exp, abs_sub_comm, abs_of_pos (sub_pos.mpr (hord t))]
      linarith [hx_lin t ht]
    exact mul_le_mul hprod hexp_le (Real.exp_pos _).le (sq_nonneg _)
  · rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max 0 ((B - (x₂ 0 - x₁ 0)) / c), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have htc : (B - (x₂ 0 - x₁ 0)) / c ≤ t := (le_max_right _ _).trans ht
    have hmul : B - (x₂ 0 - x₁ 0) ≤ c * t := by
      rw [mul_comm]
      exact (div_le_iff₀ hc_pos).mp htc
    linarith [hx_lin t ht0]

/-- Exact opposite-phase amplitude exchange equation in CH2: along any two-peakon solution,
`d(m₁ + n₁)/dt = -d(m₂ + n₂)/dt` with the long-range non-local coupling term
`-(1/2)(m₁ - n₁)(m₂ - n₂)` that does not decay with peak separation. -/
theorem twoPeakon_amplitude_exchange_eq {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂) (t : ℝ) :
    HasDerivAt (fun τ ↦ m₁ τ + n₁ τ)
      (-(1 / 2 : ℝ) * (m₁ t + n₁ t) * (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) -
        (1 / 2 : ℝ) * (m₁ t - n₁ t) * (m₂ t - n₂ t)) t ∧
    HasDerivAt (fun τ ↦ m₂ τ + n₂ τ)
      ((1 / 2 : ℝ) * (m₁ t + n₁ t) * (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
        (1 / 2 : ℝ) * (m₁ t - n₁ t) * (m₂ t - n₂ t)) t ∧
    deriv (fun τ ↦ m₁ τ + n₁ τ) t + deriv (fun τ ↦ m₂ τ + n₂ τ) t = 0 := by
  obtain ⟨_, _, hm1, hn1, hm2, hn2⟩ := hsol t
  have h1 : HasDerivAt (fun τ ↦ m₁ τ + n₁ τ)
      (-(1 / 2 : ℝ) * (m₁ t + n₁ t) * (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) -
        (1 / 2 : ℝ) * (m₁ t - n₁ t) * (m₂ t - n₂ t)) t :=
    (hm1.add hn1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ ↦ m₂ τ + n₂ τ)
      ((1 / 2 : ℝ) * (m₁ t + n₁ t) * (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
        (1 / 2 : ℝ) * (m₁ t - n₁ t) * (m₂ t - n₂ t)) t :=
    (hm2.add hn2).congr_deriv (by ring)
  refine ⟨h1, h2, ?_⟩
  rw [h1.deriv, h2.deriv]
  ring

/-- Concrete non-vacuity benchmark witness for the CH2 two-peakon system: establishes existence of
a global smooth two-peakon solution with `x₁(t) < x₂(t)` and `m_j(t), n_j(t) > 0` for all `t ∈ ℝ`,
strictly positive spectral invariant `I₃ > 0`, exact conservation of `I₁, I₂, I₃`, and active
opposite-phase amplitude exchange at `t = 0`. -/
theorem twoPeakon_nonvacuity_witness :
    ∃ x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ,
      IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂ ∧
      0 < twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) ∧
      (∀ t : ℝ, x₁ t < x₂ t ∧ 0 < m₁ t ∧ 0 < n₁ t ∧ 0 < m₂ t ∧ 0 < n₂ t) ∧
      (∀ t : ℝ,
        twoPeakonI1 (m₁ t) (n₁ t) (m₂ t) (n₂ t) = 127 / 10 ∧
        twoPeakonI2 (x₁ t) (x₂ t) (m₁ t) (n₁ t) (m₂ t) (n₂ t) =
          twoPeakonI2 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) ∧
        twoPeakonI3 (x₁ t) (x₂ t) (m₁ t) (n₁ t) (m₂ t) (n₂ t) =
          twoPeakonI3 (x₁ 0) (x₂ 0) (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0)) ∧
      deriv (fun t ↦ m₁ t + n₁ t) 0 < 0 ∧
      0 < deriv (fun t ↦ m₂ t + n₂ t) 0 := by
  obtain ⟨x₁, x₂, m₁, n₁, m₂, n₂, hsol, hx1, hx2, hm1, hn1, hm2, hn2⟩ :=
    exists_global_twoPeakonSolution 0 1 7 (7 / 2) (3 / 2) (7 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnc := twoPeakon_global_noncollision_and_invariants hsol
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos := twoPeakon_mass_pos_and_bounded hsol
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hex := twoPeakon_amplitude_exchange_eq hsol 0
  have hd1 : deriv (fun t ↦ m₁ t + n₁ t) 0 < 0 := by
    rw [hex.1.deriv, hx1, hx2, hm1, hn1, hm2, hn2]
    have hexp_pos : 0 < (1 / 2 : ℝ) * (7 + 7 / 2) * (3 / 2 + 7 / 10) *
        Real.exp (-2 * |(0 : ℝ) - 1|) := by positivity
    linarith
  have hd2 : 0 < deriv (fun t ↦ m₂ t + n₂ t) 0 := by
    linarith [hex.2.2]
  have hI1_0 : twoPeakonI1 (m₁ 0) (n₁ 0) (m₂ 0) (n₂ 0) = 127 / 10 := by
    simp [twoPeakonI1_def, hm1, hn1, hm2, hn2]
    norm_num
  refine ⟨x₁, x₂, m₁, n₁, m₂, n₂, hsol, hnc.1,
    fun t ↦ ⟨hnc.2.1 t, (hpos t).1, (hpos t).2.1, (hpos t).2.2.1, (hpos t).2.2.2.1⟩,
    fun t ↦ ⟨(hnc.2.2.1 t).trans hI1_0, hnc.2.2.2.1 t, hnc.2.2.2.2 t⟩, hd1, hd2⟩

/-- Spectral transition evolution `A_t = J_+ A + A J_-` for the two-peakon transition matrix
`twoPeakonA` along any ordered two-peakon solution `x₁(t) < x₂(t)` with `λ ≠ 0`. -/
theorem twoPeakonA_hasDerivAt_lax {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂) {t lam : ℝ}
    (hord : x₁ t < x₂ t) (hlam : lam ≠ 0) :
    let e₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let e₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let v_plus : Matrix (Fin 2) (Fin 2) ℝ :=
      (-(((m₁ t - n₁ t) + (m₂ t - n₂ t)) / 2)) • e₂
    let A_fun : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun τ ↦ twoPeakonA (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ) lam
    HasDerivAt A_fun
      (laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam) t := by
  intro e₁ e₂ v_plus A_fun
  obtain ⟨hx1, hx2, hm1, hn1, hm2, hn2⟩ := hsol t
  have habs : |x₁ t - x₂ t| = x₂ t - x₁ t := by
    rw [abs_of_neg (sub_neg.mpr hord), neg_sub]
  set E : ℝ → ℝ := fun τ ↦ Real.exp (-2 * (x₂ τ - x₁ τ))
  have hlin : HasDerivAt (fun τ ↦ -2 * (x₂ τ - x₁ τ))
      (-2 * ((1 / 4 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) + (m₂ t + n₂ t)) -
        (1 / 4 : ℝ) * ((m₁ t + n₁ t) +
          (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|)))) t :=
    (hx2.fun_sub hx1).const_mul (-2 : ℝ)
  have hE : HasDerivAt E (-2 * (((1 / 4 : ℝ) * ((m₁ t + n₁ t) * Real.exp (-2 * |x₁ t - x₂ t|) +
      (m₂ t + n₂ t))) - ((1 / 4 : ℝ) * ((m₁ t + n₁ t) +
      (m₂ t + n₂ t) * Real.exp (-2 * |x₁ t - x₂ t|)))) * E t) t := by
    refine hlin.exp.congr_deriv ?_
    dsimp only [E]
    ring
  let B_rhs : Matrix (Fin 2) (Fin 2) ℝ :=
    laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam
  have h00 : HasDerivAt (fun τ ↦ A_fun τ 0 0) (B_rhs 0 0) t := by
    have hfn : (fun τ ↦ A_fun τ 0 0) =
        fun τ ↦ 1 + (lam / 2) ^ 2 * ((1 - E τ) * n₂ τ * m₁ τ) := by
      ext τ; simp [A_fun, twoPeakonA_eq, E]; ring
    rw [hfn]
    have hd := (hasDerivAt_const t (1 : ℝ)).fun_add
      (((((hasDerivAt_const t (1 : ℝ)).fun_sub hE).fun_mul hn2).fun_mul hm1).const_mul
        ((lam / 2) ^ 2))
    refine hd.congr_deriv ?_
    simp only [B_rhs, laxJPlus_def, laxJMinus_def, A_fun, twoPeakonA_eq, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, e₁, e₂, v_plus, E, habs]
    field_simp [hlam]
    ring
  have h01 : HasDerivAt (fun τ ↦ A_fun τ 0 1) (B_rhs 0 1) t := by
    have hfn : (fun τ ↦ A_fun τ 0 1) = fun τ ↦ (lam / 2) * (n₁ τ + n₂ τ) := by
      ext τ; simp [A_fun, twoPeakonA_eq]
    rw [hfn]
    refine ((hn1.fun_add hn2).const_mul (lam / 2)).congr_deriv ?_
    simp only [B_rhs, laxJPlus_def, laxJMinus_def, A_fun, twoPeakonA_eq, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, e₁, e₂, v_plus, habs]
    field_simp [hlam]
    ring
  have h10 : HasDerivAt (fun τ ↦ A_fun τ 1 0) (B_rhs 1 0) t := by
    have hfn : (fun τ ↦ A_fun τ 1 0) = fun τ ↦ (lam / 2) * (m₁ τ + m₂ τ) := by
      ext τ; simp [A_fun, twoPeakonA_eq]
    rw [hfn]
    refine ((hm1.fun_add hm2).const_mul (lam / 2)).congr_deriv ?_
    simp only [B_rhs, laxJPlus_def, laxJMinus_def, A_fun, twoPeakonA_eq, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, e₁, e₂, v_plus, habs]
    field_simp [hlam]
    ring
  have h11 : HasDerivAt (fun τ ↦ A_fun τ 1 1) (B_rhs 1 1) t := by
    have hfn : (fun τ ↦ A_fun τ 1 1) =
        fun τ ↦ 1 + (lam / 2) ^ 2 * ((1 - E τ) * m₂ τ * n₁ τ) := by
      ext τ; simp [A_fun, twoPeakonA_eq, E]; ring
    rw [hfn]
    have hd := (hasDerivAt_const t (1 : ℝ)).fun_add
      (((((hasDerivAt_const t (1 : ℝ)).fun_sub hE).fun_mul hm2).fun_mul hn1).const_mul
        ((lam / 2) ^ 2))
    refine hd.congr_deriv ?_
    simp only [B_rhs, laxJPlus_def, laxJMinus_def, A_fun, twoPeakonA_eq, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul, e₁, e₂, v_plus, E, habs]
    field_simp [hlam]
    ring
  change HasDerivAt (fun τ i j ↦ A_fun τ i j) (fun i j ↦ B_rhs i j) t
  rw [hasDerivAt_pi]
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [hasDerivAt_pi]; exact Fin.forall_fin_two.mpr ⟨h00, h01⟩
  · rw [hasDerivAt_pi]; exact Fin.forall_fin_two.mpr ⟨h10, h11⟩

/-- Spectral Lax pair equation `S_t = [J_+, S]` for `S(t, λ) = A(t, λ) e₁` along any
ordered two-peakon solution `x₁(t) < x₂(t)` with `λ ≠ 0`. -/
theorem twoPeakonS_hasDerivAt_lax {x₁ x₂ m₁ n₁ m₂ n₂ : ℝ → ℝ}
    (hsol : IsTwoPeakonSolution x₁ x₂ m₁ n₁ m₂ n₂) {t lam : ℝ}
    (hord : x₁ t < x₂ t) (hlam : lam ≠ 0) :
    let e₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let e₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let v_plus : Matrix (Fin 2) (Fin 2) ℝ :=
      (-(((m₁ t - n₁ t) + (m₂ t - n₂ t)) / 2)) • e₂
    let S_fun : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun τ ↦ twoPeakonS (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ) lam
    let Jp : Matrix (Fin 2) (Fin 2) ℝ := laxJPlus e₁ v_plus lam
    HasDerivAt S_fun (Jp * S_fun t - S_fun t * Jp) t := by
  intro e₁ e₂ v_plus S_fun Jp
  let A_fun : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ twoPeakonA (x₁ τ) (x₂ τ) (m₁ τ) (n₁ τ) (m₂ τ) (n₂ τ) lam
  have hA := twoPeakonA_hasDerivAt_lax hsol hord hlam
  have hJm_e1 : laxJMinus e₁ v_plus lam * e₁ = -(e₁ * Jp) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [laxJMinus_def, laxJPlus_def, Jp, e₁, e₂, v_plus, Matrix.mul_apply, Fin.sum_univ_two]
  have hderiv_eq : (laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam) * e₁ =
      Jp * S_fun t - S_fun t * Jp := by
    simp only [S_fun, twoPeakonS_def, A_fun, Jp]
    rw [add_mul, mul_assoc (twoPeakonA _ _ _ _ _ _ _) _ e₁, hJm_e1, mul_neg,
      sub_eq_add_neg, mul_assoc, mul_assoc]
  rw [← hderiv_eq]
  change HasDerivAt (fun τ i j ↦ (A_fun τ * e₁) i j)
    (fun i j ↦
      ((laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam) * e₁) i j) t
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have hi0 : HasDerivAt (fun τ ↦ A_fun τ i 0)
      ((laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam) i 0) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) 0
  have hi1 : HasDerivAt (fun τ ↦ A_fun τ i 1)
      ((laxJPlus e₁ v_plus lam * A_fun t + A_fun t * laxJMinus e₁ v_plus lam) i 1) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) 1
  exact (hi0.mul_const (e₁ 0 j)).fun_add (hi1.mul_const (e₁ 1 j))

end AsymptoticComparison

end Papers.arxiv_2509_14639
