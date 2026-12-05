module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr inequalities for holomorphic mappings in higher-dimensional complex Banach
   spaces", arXiv:2511.18953, https://arxiv.org/abs/2511.18953. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18953.KeyLemmas

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Powered Bohr Inequality, Counterexamples, Repairs, and Example 3.1 (`arXiv:2511.18953`)

Formalizes Theorem 3.1 and Example 3.1 of Vasudevarao Allu,
Raju Biswas, and Rajib Mandal, *Bohr inequalities for holomorphic mappings in higher-dimensional
complex Banach spaces* (`arXiv:2511.18953`), including explicit counterexamples for `m ≥ 2`,
faithful repairs, sharpness, joint non-vacuity, and Example 3.1.

## Main declarations

- Counterexamples to Theorem 3.1 for `m ≥ 2`:
  `Papers.arxiv_2511_18953.theorem1_counterexample_fin2`,
  `Papers.arxiv_2511_18953.theorem1_counterexample_of_two_le`.
- Repairs and sharpness of Theorem 3.1:
  `Papers.arxiv_2511_18953.theorem1_componentwise`,
  `Papers.arxiv_2511_18953.theorem1_fin1`,
  `Papers.arxiv_2511_18953.theorem1_commonMaxCoord`,
  `Papers.arxiv_2511_18953.theorem1_sharpness`,
  `Papers.arxiv_2511_18953.theorem1_joint_nonvacuity`.
- Example 3.1 and radial monotonicity:
  `Papers.arxiv_2511_18953.antitoneOn_one_sub_sq_mul_pow`,
  `Papers.arxiv_2511_18953.example_3_1`.

## Source correspondence

- `P14_Allu_Biswas_Mandal.tex` (`arXiv:2511.18953`):
  - Section 3, Theorem 3.1 (`\label{Th1}`, `L152-L197`):
    `theorem1_counterexample_fin2`, `theorem1_counterexample_of_two_le`,
    `theorem1_componentwise`, `theorem1_fin1`, `theorem1_commonMaxCoord`,
    `theorem1_sharpness`, `theorem1_joint_nonvacuity`.
  - Section 3, Example 3.1 (`\label{Exam1}`, `L200-L219`):
    `antitoneOn_one_sub_sq_mul_pow`, `example_3_1`.

## Formalization Notes

- Theorem 3.1 (`\label{Th1}`, `L152-L197`):
  1. For `m ≥ 2`, inequality `(\ref{a1})` fails under `|a_i| = ‖a‖_∞` (`∀ i`) alone: in
     `L166-L167`, the proof assumes a single coordinate index `k` maximizes `|(P_n)_i(z₀)|`
     simultaneously for all `n ≥ 1`. Explicit counterexample `theorem1_counterexample_fin2`
     (and `theorem1_counterexample_of_two_le` for all `m ≥ 2` and nontrivial `X`) yields sum
     at least `3340521 / 3211264 > 1` at `r = 5 / 8 ≤ √(11 / 27)`. The inequality holds
     componentwise (`theorem1_componentwise`), for `m = 1` (`theorem1_fin1`), and for all `m`
     under a common maximizing coordinate for `P_n(z)` (`theorem1_commonMaxCoord`).
  2. At `L179`, the proof derives `∂G₁/∂r ≥ 0` and writes "monotonically decreasing" rather than
     monotonically increasing.
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2511_18953

section Helpers

private lemma taylorCoeffZero_eq_atZero (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero f n = Complex.taylorCoeffAtZero f n := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm]

private lemma poweredBohr_algebra_identity {r x : ℝ} (h1 : 1 + r * x ≠ 0)
    (h3 : 1 - r * x ≠ 0) :
    (r + x) ^ 2 / (1 + r * x) ^ 2 + r ^ 2 * (1 - x ^ 2) ^ 2 / (1 - x ^ 2 * r ^ 2) - 1 =
      (1 - x ^ 2) *
          (2 * (r ^ 2 - 11 / 27) - (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27) /
        ((1 - r * x) * (1 + r * x) ^ 2) := by
  rw [show 1 - x ^ 2 * r ^ 2 = (1 - r * x) * (1 + r * x) by ring]
  field_simp [h1, h3]
  ring

private lemma differentiableOn_blaschkeNeg {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (fun t : ℂ ↦ Complex.blaschkeInvol a (-t)) (Metric.ball (0 : ℂ) 1) :=
  (Complex.differentiableOn_blaschkeInvol ha).comp differentiable_neg.differentiableOn
    fun t ht ↦ by simpa [mem_ball_zero_iff] using ht

private lemma mapsTo_closedBall_blaschkeNeg {a : ℝ} (ha : |a| < 1) :
    Set.MapsTo (fun t : ℂ ↦ Complex.blaschkeInvol a (-t)) (Metric.ball (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1) :=
  fun t ht ↦ Complex.mapsTo_closedBall_blaschkeInvol ha (by simpa [mem_ball_zero_iff] using ht)

private lemma blaschkeNeg_apply (a : ℝ) (t : ℂ) :
    Complex.blaschkeInvol a (-t) = ((a : ℂ) + t) / (1 + (a : ℂ) * t) := by
  rw [Complex.blaschkeInvol_apply]
  ring

private lemma taylorCoeffZero_blaschkeNeg {a : ℝ} (ha : |a| < 1) {n : ℕ} (hn : 1 ≤ n) :
    Complex.taylorCoeffZero (fun t : ℂ ↦ Complex.blaschkeInvol a (-t)) n =
      (-1 : ℂ) ^ n * (-((a : ℂ) ^ (n - 1) * (1 - (a : ℂ) ^ 2))) := by
  rw [taylorCoeffZero_eq_atZero,
    show (fun t : ℂ ↦ Complex.blaschkeInvol a (-t)) =
      fun t : ℂ ↦ Complex.blaschkeInvol a ((-1 : ℂ) * t) from funext fun t ↦ by ring_nf,
    Complex.taylorCoeffAtZero_comp_mul (Complex.differentiableOn_blaschkeInvol ha)
      (by simp) n,
    ← taylorCoeffZero_eq_atZero, Complex.taylorCoeffZero_blaschkeInvol a hn]

private lemma norm_taylorCoeffZero_blaschkeNeg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.taylorCoeffZero (fun t : ℂ ↦ Complex.blaschkeInvol a (-t)) n‖ =
      (1 - a ^ 2) * a ^ (n - 1) := by
  have ha : |a| < 1 := by rwa [abs_of_nonneg ha0]
  rw [taylorCoeffZero_blaschkeNeg ha hn, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_neg, norm_mul, norm_pow, Complex.norm_of_nonneg ha0,
    show (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by nlinarith), mul_comm]

private lemma differentiableOn_blaschkeNegSq {a : ℝ} (ha : |a| < 1) :
    DifferentiableOn ℂ (fun t : ℂ ↦ Complex.blaschkeInvol a (-(t ^ 2)))
      (Metric.ball (0 : ℂ) 1) := by
  refine (Complex.differentiableOn_blaschkeInvol ha).comp
    (differentiable_id.pow 2).neg.differentiableOn fun t ht ↦ ?_
  rw [mem_ball_zero_iff] at ht ⊢
  rw [norm_neg, norm_pow]
  exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero

private lemma mapsTo_closedBall_blaschkeNegSq {a : ℝ} (ha : |a| < 1) :
    Set.MapsTo (fun t : ℂ ↦ Complex.blaschkeInvol a (-(t ^ 2))) (Metric.ball (0 : ℂ) 1)
      (Metric.closedBall (0 : ℂ) 1) := by
  intro t ht
  refine Complex.mapsTo_closedBall_blaschkeInvol ha ?_
  rw [mem_ball_zero_iff] at ht ⊢
  rw [norm_neg, norm_pow]
  exact pow_lt_one₀ (norm_nonneg t) ht two_ne_zero

private lemma taylorCoeffZero_half_sq_one :
    Complex.taylorCoeffZero (fun t : ℂ ↦ Complex.blaschkeInvol (1 / 2) (-(t ^ 2))) 1 = 0 ∧
      Complex.taylorCoeffZero (fun t : ℂ ↦ Complex.blaschkeInvol (1 / 2) (-(t ^ 2))) 2 =
        (3 / 4 : ℂ) := by
  let h : ℂ → ℂ := fun t ↦ (3 / 4 : ℂ) / (1 + (1 / 2 : ℂ) * t ^ 2)
  have hden : ∀ t ∈ Metric.ball (0 : ℂ) 1, 1 + (1 / 2 : ℂ) * t ^ 2 ≠ 0 := by
    intro t ht h0
    have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
    have hnorm : ‖(1 / 2 : ℂ) * t ^ 2‖ = 1 := by
      have heq : (1 / 2 : ℂ) * t ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
      rw [heq, norm_neg, norm_one]
    rw [norm_mul, norm_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by norm_num)] at hnorm
    nlinarith [norm_nonneg t, sq_nonneg ‖t‖]
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const _).div
      ((differentiableOn_const _).add ((differentiable_id.pow 2).differentiableOn.const_mul _))
      hden
  have hmul_diff : DifferentiableOn ℂ (fun t : ℂ ↦ t * h t) (Metric.ball (0 : ℂ) 1) :=
    differentiable_id.differentiableOn.mul hh_diff
  have heq : EqOn (fun t : ℂ ↦ Complex.blaschkeInvol (1 / 2) (-(t ^ 2)))
      (fun t : ℂ ↦ (1 / 2 : ℂ) + t * (t * h t)) (Metric.ball (0 : ℂ) 1) := by
    intro t ht
    dsimp only [h]
    rw [Complex.blaschkeInvol_apply]
    have hd := hden t ht
    have hd2 : (2 : ℂ) + t ^ 2 ≠ 0 := fun h0 ↦ hd (by linear_combination (1 / 2 : ℂ) * h0)
    rw [show ((1 / 2 : ℝ) : ℂ) - -(t ^ 2) = (1 / 2 : ℂ) + t ^ 2 by push_cast; ring,
      show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * -(t ^ 2) = 1 + (1 / 2 : ℂ) * t ^ 2 by push_cast; ring]
    field_simp [hd, hd2]
    ring
  have h1 : Complex.taylorCoeffZero (fun t : ℂ ↦ Complex.blaschkeInvol (1 / 2) (-(t ^ 2))) 1 =
      Complex.taylorCoeffZero (fun t : ℂ ↦ (1 / 2 : ℂ) + t * (t * h t)) 1 :=
    Complex.taylorCoeffZero_congr_on_ball heq 1
  have h2 : Complex.taylorCoeffZero (fun t : ℂ ↦ Complex.blaschkeInvol (1 / 2) (-(t ^ 2))) 2 =
      Complex.taylorCoeffZero (fun t : ℂ ↦ (1 / 2 : ℂ) + t * (t * h t)) 2 :=
    Complex.taylorCoeffZero_congr_on_ball heq 2
  have hc_diff : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 / 2 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_const _
  have hmm_diff : DifferentiableOn ℂ (fun t : ℂ ↦ t * (t * h t)) (Metric.ball (0 : ℂ) 1) :=
    differentiable_id.differentiableOn.mul hmul_diff
  have hadd : (fun t : ℂ ↦ (1 / 2 : ℂ) + t * (t * h t)) =
      (fun _ : ℂ ↦ (1 / 2 : ℂ)) + (fun t : ℂ ↦ t * (t * h t)) := rfl
  rw [h1, hadd, Complex.taylorCoeffZero_add hc_diff hmm_diff 1,
    Complex.taylorCoeffZero_const_of_ne_zero _ one_ne_zero, zero_add,
    Complex.taylorCoeffZero_id_mul_succ hmul_diff 0, Complex.taylorCoeffZero_id_mul_zero]
  refine ⟨rfl, ?_⟩
  rw [h2, hadd, Complex.taylorCoeffZero_add hc_diff hmm_diff 2,
    Complex.taylorCoeffZero_const_of_ne_zero _ (by decide), zero_add,
    Complex.taylorCoeffZero_id_mul_succ hmul_diff 1,
    Complex.taylorCoeffZero_id_mul_succ hh_diff 0,
    Complex.taylorCoeffZero_def]
  simp [h]

private lemma norm_taylorHomogPoly_one_two_le_tsum {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z : X} (hz : z ∈ Metric.ball (0 : X) 1) :
    ‖Complex.taylorHomogPoly F 1 z‖ ^ 2 +
        ‖Complex.taylorHomogPoly F 2 z‖ ^ 2 ≤
      ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  have hsum := summable_norm_taylorHomogPoly_sq hF hmaps hz
  have h2 : ∑ n ∈ Finset.range 2, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 =
      ‖Complex.taylorHomogPoly F 1 z‖ ^ 2 +
        ‖Complex.taylorHomogPoly F 2 z‖ ^ 2 := by
    simp [Finset.sum_range_succ]
  rw [← h2]
  exact hsum.sum_le_tsum (Finset.range 2) fun _ _ ↦ sq_nonneg _

private lemma pi_norm_eq_of_forall_coord_norm_eq {m : ℕ} [NeZero m] {y : Fin m → ℂ} {c : ℝ}
    (hc : ∀ i : Fin m, ‖y i‖ = c) : ‖y‖ = c := by
  obtain ⟨j, hj⟩ := (IsGreatest.pi_norm y).1
  dsimp only at hj
  rw [← hj, hc j]

private lemma forall_coord_norm_eq_pi_norm {m : ℕ} [NeZero m] {y : Fin m → ℂ} {c : ℝ}
    (hc : ∀ i : Fin m, ‖y i‖ = c) : ∀ i : Fin m, ‖y i‖ = ‖y‖ := by
  have hnorm : ‖y‖ = c := pi_norm_eq_of_forall_coord_norm_eq hc
  intro i
  rw [hc i, hnorm]

end Helpers

section Counterexamples

/-- Explicit `Fin 2`-valued counterexample on `ℂ` to the unrefined higher-dimensional
powered Bohr inequality: `F 0 = (1 / 2, 1 / 2)` satisfies uniform initial modulus, `‖z‖ ≤
√(11 / 27)`, yet `‖F z‖ ^ 2 + ∑' n, ‖taylorHomogPoly F (n + 1) z‖ ^ 2 > 1` (the `n = 0, 1`
terms already sum to `3340521 / 3211264 > 1`). -/
theorem theorem1_counterexample_fin2 :
    let F : ℂ → Fin 2 → ℂ := fun w ↦
      ![((1 / 2 : ℂ) + w) / (1 + (1 / 2 : ℂ) * w),
        ((1 / 2 : ℂ) + w ^ 2) / (1 + (1 / 2 : ℂ) * w ^ 2)]
    let z : ℂ := ((5 / 8 : ℝ) : ℂ)
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
      (∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖) ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      ‖z‖ ≤ Real.sqrt (11 / 27) ∧
      1 < ‖F z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  intro F z
  let g : Fin 2 → ℂ → ℂ := fun i t ↦
    if i = 0 then Complex.blaschkeInvol (1 / 2) (-t)
    else Complex.blaschkeInvol (1 / 2) (-(t ^ 2))
  have hF_eq : F = piCompDual g (ContinuousLinearMap.id ℂ ℂ) := by
    ext w i
    fin_cases i <;> simp [F, g]
  have ha_abs : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hg_diff : ∀ i : Fin 2, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1) := fun i ↦ by
    fin_cases i
    · simpa [g] using differentiableOn_blaschkeNeg ha_abs
    · simpa [g] using differentiableOn_blaschkeNegSq ha_abs
  have hg_maps : ∀ i : Fin 2,
      Set.MapsTo (g i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := fun i ↦ by
    fin_cases i
    · simpa [g] using mapsTo_closedBall_blaschkeNeg ha_abs
    · simpa [g] using mapsTo_closedBall_blaschkeNegSq ha_abs
  have hid_norm : ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := by simp
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) := by
    rw [hF_eq]
    exact differentiableOn_piCompDual hg_diff hid_norm
  have hF_maps : Set.MapsTo F (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) := by
    rw [hF_eq]
    exact mapsTo_piCompDual_closedBall hg_maps hid_norm
  have hF0 : ∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖ :=
    forall_coord_norm_eq_pi_norm (c := 1 / 2) fun i ↦ by fin_cases i <;> simp [F]
  have hz_norm : ‖z‖ = 5 / 8 := by simp [z]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_rad : ‖z‖ ≤ Real.sqrt (11 / 27) := by
    rw [hz_norm]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hFz0 : 6 / 7 ≤ ‖F z‖ := by
    have h0 : F z 0 = ((6 / 7 : ℝ) : ℂ) := by
      dsimp only [F, z]
      push_cast
      norm_num
    have hle := norm_le_pi_norm (F z) 0
    rwa [h0, Complex.norm_of_nonneg (by norm_num)] at hle
  have hP1 : 15 / 32 ≤ ‖Complex.taylorHomogPoly F 1 z‖ := by
    have hc : Complex.taylorHomogPoly F 1 z 0 = ((15 / 32 : ℝ) : ℂ) := by
      rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hid_norm 1 z 0]
      simp only [g, ↓reduceIte, taylorCoeffZero_blaschkeNeg ha_abs le_rfl,
        ContinuousLinearMap.id_apply, z]
      push_cast
      norm_num
    have hle := norm_le_pi_norm (Complex.taylorHomogPoly F 1 z) 0
    rwa [hc, Complex.norm_of_nonneg (by norm_num)] at hle
  have hP2 : 75 / 256 ≤ ‖Complex.taylorHomogPoly F 2 z‖ := by
    have hc : Complex.taylorHomogPoly F 2 z 1 = ((75 / 256 : ℝ) : ℂ) := by
      rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hid_norm 2 z 1]
      simp only [g, one_ne_zero, ↓reduceIte, taylorCoeffZero_half_sq_one.2,
        ContinuousLinearMap.id_apply, z]
      push_cast
      norm_num
    have hle := norm_le_pi_norm (Complex.taylorHomogPoly F 2 z) 1
    rwa [hc, Complex.norm_of_nonneg (by norm_num)] at hle
  have htail := norm_taylorHomogPoly_one_two_le_tsum hF_diff hF_maps hz_ball
  have hsq0 : (6 / 7 : ℝ) ^ 2 ≤ ‖F z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hFz0 2
  have hsq1 : (15 / 32 : ℝ) ^ 2 ≤ ‖Complex.taylorHomogPoly F 1 z‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hP1 2
  have hsq2 : (75 / 256 : ℝ) ^ 2 ≤ ‖Complex.taylorHomogPoly F 2 z‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hP2 2
  refine ⟨hF_diff, hF_maps, hF0, hz_ball, hz_rad, ?_⟩
  linarith [show (1 : ℝ) < (6 / 7) ^ 2 + (15 / 32) ^ 2 + (75 / 256) ^ 2 by norm_num]

/-- For every nontrivial complex normed space `X` and every dimension `m ≥ 2`, there exist a
holomorphic map `F : Metric.ball (0 : X) 1 → Metric.closedBall (0 : Fin m → ℂ) 1` with uniform
initial coordinate moduli `‖F 0 i‖ = ‖F 0‖` and a point `z` with `‖z‖ ≤ √(11 / 27)` violating
`‖F z‖ ^ 2 + ∑' n, ‖taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1`. -/
theorem theorem1_counterexample_of_two_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] {m : ℕ} (hm : 2 ≤ m) :
    ∃ (F : X → Fin m → ℂ) (z : X),
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) ∧
      (∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖) ∧
      z ∈ Metric.ball (0 : X) 1 ∧
      ‖z‖ ≤ Real.sqrt (11 / 27) ∧
      1 < ‖F z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let z₀ : X := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hz₀_norm : ‖z₀‖ = 1 := by
    simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le),
      inv_mul_cancel₀ hx₀_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  obtain ⟨l, hl⟩ := nonempty_supportingSet hz₀_ne
  rw [mem_supportingSet_iff, hz₀_norm, Complex.ofReal_one] at hl
  let g : Fin m → ℂ → ℂ := fun i t ↦
    if i.val = 0 then Complex.blaschkeInvol (1 / 2) (-t)
    else Complex.blaschkeInvol (1 / 2) (-(t ^ 2))
  let F : X → Fin m → ℂ := piCompDual g l
  let z : X := ((5 / 8 : ℝ) : ℂ) • z₀
  have ha_abs : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1) := fun i ↦ by
    dsimp only [g]
    split_ifs
    · exact differentiableOn_blaschkeNeg ha_abs
    · exact differentiableOn_blaschkeNegSq ha_abs
  have hg_maps : ∀ i : Fin m,
      Set.MapsTo (g i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := fun i ↦ by
    dsimp only [g]
    split_ifs
    · exact mapsTo_closedBall_blaschkeNeg ha_abs
    · exact mapsTo_closedBall_blaschkeNegSq ha_abs
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) :=
    differentiableOn_piCompDual hg_diff hl.1.le
  have hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) :=
    mapsTo_piCompDual_closedBall hg_maps hl.1.le
  have hF0 : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖ :=
    forall_coord_norm_eq_pi_norm (c := 1 / 2) fun i ↦ by
      simp only [F, piCompDual_apply, map_zero, g]
      split_ifs <;> simp
  have hz_norm : ‖z‖ = 5 / 8 := by simp [z, norm_smul, hz₀_norm]
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; norm_num
  have hz_rad : ‖z‖ ≤ Real.sqrt (11 / 27) := by
    rw [hz_norm]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hlz : l z = ((5 / 8 : ℝ) : ℂ) := by
    simp [z, hl.2]
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi₀_val : i₀.val = 0 := rfl
  have hi₁_val : i₁.val ≠ 0 := by simp [i₁]
  have hFz0 : 6 / 7 ≤ ‖F z‖ := by
    have h0 : F z i₀ = ((6 / 7 : ℝ) : ℂ) := by
      simp only [F, piCompDual_apply, hlz, g, hi₀_val, ↓reduceIte, blaschkeNeg_apply]
      push_cast
      norm_num
    have hle := norm_le_pi_norm (F z) i₀
    rwa [h0, Complex.norm_of_nonneg (by norm_num)] at hle
  have hP1 : 15 / 32 ≤ ‖Complex.taylorHomogPoly F 1 z‖ := by
    have hc : Complex.taylorHomogPoly F 1 z i₀ = ((15 / 32 : ℝ) : ℂ) := by
      rw [taylorHomogPoly_piCompDual hg_diff hl.1.le 1 z i₀]
      simp only [g, hi₀_val, ↓reduceIte, taylorCoeffZero_blaschkeNeg ha_abs le_rfl, hlz]
      push_cast
      norm_num
    have hle := norm_le_pi_norm (Complex.taylorHomogPoly F 1 z) i₀
    rwa [hc, Complex.norm_of_nonneg (by norm_num)] at hle
  have hP2 : 75 / 256 ≤ ‖Complex.taylorHomogPoly F 2 z‖ := by
    have hc : Complex.taylorHomogPoly F 2 z i₁ = ((75 / 256 : ℝ) : ℂ) := by
      rw [taylorHomogPoly_piCompDual hg_diff hl.1.le 2 z i₁]
      simp only [g, hi₁_val, ↓reduceIte, taylorCoeffZero_half_sq_one.2, hlz]
      push_cast
      norm_num
    have hle := norm_le_pi_norm (Complex.taylorHomogPoly F 2 z) i₁
    rwa [hc, Complex.norm_of_nonneg (by norm_num)] at hle
  have htail := norm_taylorHomogPoly_one_two_le_tsum hF_diff hF_maps hz_ball
  have hsq0 : (6 / 7 : ℝ) ^ 2 ≤ ‖F z‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hFz0 2
  have hsq1 : (15 / 32 : ℝ) ^ 2 ≤ ‖Complex.taylorHomogPoly F 1 z‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hP1 2
  have hsq2 : (75 / 256 : ℝ) ^ 2 ≤ ‖Complex.taylorHomogPoly F 2 z‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hP2 2
  refine ⟨F, z, hF_diff, hF_maps, hF0, hz_ball, hz_rad, ?_⟩
  linarith [show (1 : ℝ) < (6 / 7) ^ 2 + (15 / 32) ^ 2 + (75 / 256) ^ 2 by norm_num]

end Counterexamples

section RepairsAndSharpness

/-- Componentwise powered Bohr inequality for every `m : ℕ`, complex normed space `X`,
holomorphic mapping `F : Metric.ball (0 : X) 1 → Metric.closedBall (0 : Fin m → ℂ) 1`,
`‖z‖ ≤ √(11 / 27)`, and coordinate `i : Fin m`. -/
theorem theorem1_componentwise {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    {z : X} (hz : ‖z‖ ≤ Real.sqrt (11 / 27)) (i : Fin m) :
    ‖F z i‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z i‖ ^ 2 ≤ 1 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · have hF0 : ‖F 0 i‖ ≤ 1 :=
      ((pi_norm_le_iff_of_nonneg zero_le_one).mp
        (mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos)))) i
    have hpoly0 : ∀ n : ℕ, Complex.taylorHomogPoly F (n + 1) 0 i = 0 := fun n ↦ by
      rw [(Complex.taylorHomogPoly F (n + 1)).map_zero (Nat.succ_pos n), Pi.zero_apply]
    simp only [hpoly0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero, add_zero]
    exact pow_le_one₀ (norm_nonneg _) hF0
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let z₀ : X := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    have hz₀_norm : ‖z₀‖ = 1 := by
      simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hz_eq : ((‖z‖ : ℝ) : ℂ) • z₀ = z := by
      simp [z₀, smul_smul, mul_inv_cancel₀ hz_pos.ne']
    have hg_bd : Complex.IsBoundedByOneOnDisc (coordSlice F z₀ i) :=
      ⟨differentiableOn_coordSlice hF hz₀_norm.le i,
        mapsTo_coordSlice_closedBall hmaps hz₀_norm.le i⟩
    have hr_norm : ‖((‖z‖ : ℝ) : ℂ)‖ ≤ Real.sqrt (11 / 27) := by
      rwa [Complex.norm_of_nonneg hz_pos.le]
    have hkp := hg_bd.norm_sq_add_tsum_sq_le_one hr_norm
    have hslice_val : coordSlice F z₀ i (‖z‖ : ℂ) = F z i := by
      rw [coordSlice_apply, hz_eq]
    have hterm : ∀ k : ℕ,
        ‖Complex.taylorCoeffAtZero (coordSlice F z₀ i) (k + 1)‖ ^ 2 *
            ‖((‖z‖ : ℝ) : ℂ)‖ ^ (2 * (k + 1)) =
          ‖Complex.taylorHomogPoly F (k + 1) z i‖ ^ 2 := fun k ↦ by
      have hpoly : Complex.taylorHomogPoly F (k + 1) z i =
          ((‖z‖ : ℝ) : ℂ) ^ (k + 1) * Complex.taylorHomogPoly F (k + 1) z₀ i := by
        conv_lhs => rw [← hz_eq, Complex.taylorHomogPoly_smul]
        simp [Pi.smul_apply, smul_eq_mul]
      rw [← taylorCoeffZero_eq_atZero, taylorCoeffZero_coordSlice hF z₀ i (k + 1), hpoly,
        norm_mul, norm_pow, Complex.norm_of_nonneg hz_pos.le, mul_pow, ← pow_mul,
        mul_comm (k + 1) 2, mul_comm]
    simp_rw [hslice_val, hterm] at hkp
    exact hkp

/-- Scalar-codomain (`Fin 1 → ℂ`) powered Bohr inequality for any complex normed space `X` and
`‖z‖ ≤ √(11 / 27)`. -/
theorem theorem1_fin1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X → Fin 1 → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 1 → ℂ) 1))
    {z : X} (hz : ‖z‖ ≤ Real.sqrt (11 / 27)) :
    ‖F z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1 := by
  have hnorm_eq : ∀ y : Fin 1 → ℂ, ‖y‖ = ‖y 0‖ := fun y ↦ by
    obtain ⟨j, hj⟩ := (IsGreatest.pi_norm y).1
    rw [Fin.eq_zero j] at hj
    exact hj.symm
  simpa only [hnorm_eq] using theorem1_componentwise hF hmaps hz 0

/-- General `m : ℕ` powered Bohr inequality under uniform initial coordinate moduli
`∀ i, ‖F 0 i‖ = ‖F 0‖` and a common maximizing coordinate `i₀` for `taylorHomogPoly F n z`
(`1 ≤ n`), for `‖z‖ ≤ √(11 / 27)`. -/
theorem theorem1_commonMaxCoord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : ℕ} {F : X → Fin m → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : X) 1))
    (hmaps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1))
    (ha : ∀ i : Fin m, ‖F 0 i‖ = ‖F 0‖)
    {z : X} (hz : ‖z‖ ≤ Real.sqrt (11 / 27))
    (hi₀ : ∃ i₀ : Fin m, ∀ n : ℕ, 1 ≤ n →
      ‖Complex.taylorHomogPoly F n z i₀‖ = ‖Complex.taylorHomogPoly F n z‖) :
    ‖F z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1 := by
  obtain ⟨i₀, hi₀_eq⟩ := hi₀
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr2_le : r ^ 2 ≤ 11 / 27 :=
    (pow_le_pow_left₀ hr0 hz 2).trans_eq (Real.sq_sqrt (by norm_num))
  have hr1 : r < 1 := by nlinarith
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := mem_ball_zero_iff.mpr hr1
  rcases eq_or_ne z 0 with rfl | hz0
  · have hF0 : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
    have hpoly0 : ∀ n : ℕ, Complex.taylorHomogPoly F (n + 1) 0 = 0 := fun n ↦
      (Complex.taylorHomogPoly F (n + 1)).map_zero (Nat.succ_pos n)
    simp only [hpoly0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero, add_zero]
    exact pow_le_one₀ (norm_nonneg _) hF0
  · have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have h0_le : ‖F 0‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps (mem_ball_self one_pos))
    rcases eq_or_lt_of_le h0_le with hx1 | hx_lt
    · have hpoly0 : ∀ n : ℕ, Complex.taylorHomogPoly F (n + 1) z = 0 := fun n ↦
        taylorHomogPoly_eq_zero_of_norm_zero_eq_one hF hmaps ha hx1 z (Nat.succ_pos n)
      have hFz_le : ‖F z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmaps hz_ball)
      simp only [hpoly0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        tsum_zero, add_zero]
      exact pow_le_one₀ (norm_nonneg _) hFz_le
    · set x : ℝ := ‖F 0‖
      have hx0 : 0 ≤ x := norm_nonneg _
      let z₀ : X := ((r⁻¹ : ℝ) : ℂ) • z
      have hz₀_norm : ‖z₀‖ = 1 := by
        dsimp only [z₀]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      have hz_eq : ((r : ℝ) : ℂ) • z₀ = z := by
        dsimp only [z₀]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one,
          one_smul]
      have hFz_le : ‖F z‖ ≤ (x + r) / (1 + x * r) :=
        lemma_2_4_banach_schwarzPick hF hmaps hz_ball
      have hFz_sq : ‖F z‖ ^ 2 ≤ (r + x) ^ 2 / (1 + r * x) ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hFz_le 2
        rw [div_pow] at hsq
        simpa [add_comm, mul_comm] using hsq
      have hcoord_sq : ∀ n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 =
          ‖Complex.taylorCoeffZero (coordSlice F z₀ i₀) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) :=
        fun n ↦ by
          have hpoly : Complex.taylorHomogPoly F (n + 1) z i₀ =
              ((r : ℝ) : ℂ) ^ (n + 1) * Complex.taylorHomogPoly F (n + 1) z₀ i₀ := by
            conv_lhs => rw [← hz_eq, Complex.taylorHomogPoly_smul]
            simp [Pi.smul_apply, smul_eq_mul]
          rw [← hi₀_eq (n + 1) (Nat.succ_pos n), taylorCoeffZero_coordSlice hF z₀ i₀ (n + 1),
            hpoly, norm_mul, norm_pow, Complex.norm_of_nonneg hr_pos.le, mul_pow, ← pow_mul,
            mul_comm (n + 1) 2, mul_comm]
      have hslice_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖coordSlice F z₀ i₀ w‖ ≤ 1 := fun w hw ↦
        mem_closedBall_zero_iff.mp (mapsTo_coordSlice_closedBall hmaps hz₀_norm.le i₀ hw)
      have hslice_a0 : ‖coordSlice F z₀ i₀ 0‖ < 1 := by
        simpa [coordSlice_zero, ha i₀] using hx_lt
      have hkp2 := lemma_2_2_kayumovPonnusamy_weighted_sq
        (differentiableOn_coordSlice hF hz₀_norm.le i₀) hslice_bd hslice_a0 (p := 2)
        (by decide) hr_pos hr1.le
      rw [coordSlice_zero, ha i₀] at hkp2
      have htsum_le : ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤
          r ^ 2 * (1 - x ^ 2) ^ 2 / (1 - x ^ 2 * r ^ 2) := by
        simpa only [hcoord_sq] using hkp2
      have h1 : 0 < 1 + r * x := by positivity
      have h3 : 0 < 1 - r * x := sub_pos.mpr ((mul_le_of_le_one_right hr0 hx_lt.le).trans_lt hr1)
      have hid := poweredBohr_algebra_identity h1.ne' h3.ne'
      have hnum_le : 2 * (r ^ 2 - 11 / 27) - (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27 ≤ 0 :=
        by
          have hnn : 0 ≤ (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27 :=
            div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by norm_num)
          linarith
      have hfrac_le :
          (1 - x ^ 2) *
              (2 * (r ^ 2 - 11 / 27) - (3 * (r * x) - 1) ^ 2 * (3 * (r * x) + 5) / 27) /
            ((1 - r * x) * (1 + r * x) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (pow_le_one₀ (n := 2) hx0 hx_lt.le))
            hnum_le)
          (by positivity)
      linarith

/-- Sharpness of `√(11 / 27)` for all `m ≥ 1` (`[NeZero m]`) and nontrivial complex normed
spaces `X` via `F₁(z) = ((λ + l z) / (1 + λ * l z)) • u` with `λ = √(3 / 11)`, `l ∈
supportingSet z₀`, and `∀ i, ‖u i‖ = 1`. -/
theorem theorem1_sharpness {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {m : ℕ} [NeZero m] {r : ℝ} (hr : r ∈ Set.Ioo (Real.sqrt (11 / 27)) 1) :
    ∃ (F₁ : X → Fin m → ℂ) (z : X),
      DifferentiableOn ℂ F₁ (Metric.ball (0 : X) 1) ∧
      Set.MapsTo F₁ (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) ∧
      (∀ i : Fin m, ‖F₁ 0 i‖ = ‖F₁ 0‖) ∧
      (∃ i₀ : Fin m, ∀ n : ℕ, 1 ≤ n →
        ‖Complex.taylorHomogPoly F₁ n z i₀‖ = ‖Complex.taylorHomogPoly F₁ n z‖) ∧
      z ∈ Metric.ball (0 : X) 1 ∧
      ‖z‖ = r ∧
      1 < ‖F₁ z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F₁ (n + 1) z‖ ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let z₀ : X := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hz₀_norm : ‖z₀‖ = 1 := by
    simp [z₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le),
      inv_mul_cancel₀ hx₀_pos.ne']
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; exact one_ne_zero)
  obtain ⟨l, hl⟩ := nonempty_supportingSet hz₀_ne
  rw [mem_supportingSet_iff, hz₀_norm, Complex.ofReal_one] at hl
  let lam : ℝ := Real.sqrt (3 / 11)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by norm_num)
  have hlam_lt : lam < 1 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq Real.sqrt_one
  have hlam_abs : |lam| < 1 := by rwa [abs_of_pos hlam_pos]
  have hlam_sq : lam ^ 2 = 3 / 11 := Real.sq_sqrt (by norm_num)
  let g : ℂ → ℂ := fun t ↦ Complex.blaschkeInvol lam (-t)
  let u : Fin m → ℂ := fun _ ↦ 1
  let F₁ : X → Fin m → ℂ := rankOnePolydiscMap g l u
  let z : X := (r : ℂ) • z₀
  have hr0_pos : 0 < Real.sqrt (11 / 27) := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < r := hr0_pos.trans hr.1
  have hr_lt : r < 1 := hr.2
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_blaschkeNeg hlam_abs
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    mapsTo_closedBall_blaschkeNeg hlam_abs
  have hF_diff : DifferentiableOn ℂ F₁ (Metric.ball (0 : X) 1) :=
    differentiableOn_rankOnePolydiscMap hg_diff hl.1.le u
  have hF_maps : Set.MapsTo F₁ (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin m → ℂ) 1) :=
    mapsTo_closedBall_rankOnePolydiscMap hg_maps hl.1.le (fun _ ↦ by simp [u])
  have hF0 : ∀ i : Fin m, ‖F₁ 0 i‖ = ‖F₁ 0‖ :=
    forall_coord_norm_eq_pi_norm (c := lam) fun i ↦ by
      simp [F₁, rankOnePolydiscMap_apply, g, u, abs_of_pos hlam_pos]
  have hi₀ : ∃ i₀ : Fin m, ∀ n : ℕ, 1 ≤ n →
      ‖Complex.taylorHomogPoly F₁ n z i₀‖ = ‖Complex.taylorHomogPoly F₁ n z‖ := by
    refine ⟨0, fun n _ ↦ ?_⟩
    obtain ⟨j, hj⟩ := (IsGreatest.pi_norm (Complex.taylorHomogPoly F₁ n z)).1
    rw [← hj]
    simp only [F₁, taylorHomogPoly_rankOnePolydiscMap hg_diff hl.1.le u, u, mul_one]
  have hz_norm : ‖z‖ = r := by
    simp [z, norm_smul, hz₀_norm, abs_of_pos hr_pos]
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, hz_norm]; exact hr_lt
  have hlz : l z = (r : ℂ) := by simp [z, hl.2]
  have hFz_norm : ‖F₁ z‖ = (lam + r) / (1 + lam * r) :=
    pi_norm_eq_of_forall_coord_norm_eq fun i ↦ by
      have hval : F₁ z i = (((lam + r) / (1 + lam * r) : ℝ) : ℂ) := by
        simp only [F₁, rankOnePolydiscMap_apply, g, blaschkeNeg_apply, hlz, u, mul_one]
        push_cast
        rfl
      rw [hval, Complex.norm_of_nonneg (by positivity)]
  have hP_norm : ∀ n : ℕ,
      ‖Complex.taylorHomogPoly F₁ (n + 1) z‖ ^ 2 =
        ((1 - lam ^ 2) ^ 2 * r ^ 2) * (lam ^ 2 * r ^ 2) ^ n := fun n ↦ by
    have hnorm : ‖Complex.taylorHomogPoly F₁ (n + 1) z‖ =
        (1 - lam ^ 2) * lam ^ n * r ^ (n + 1) :=
      pi_norm_eq_of_forall_coord_norm_eq fun i ↦ by
        rw [taylorHomogPoly_rankOnePolydiscMap hg_diff hl.1.le u (n + 1) z i]
        dsimp only [u]
        rw [mul_one, norm_mul, norm_pow, hlz, Complex.norm_of_nonneg hr_pos.le,
          norm_taylorCoeffZero_blaschkeNeg hlam_pos.le hlam_lt (Nat.succ_pos n), Nat.succ_sub_one]
    rw [hnorm]
    ring
  have hlr2_lt : lam ^ 2 * r ^ 2 < 1 := by nlinarith [hlam_sq, hr_pos, hr_lt]
  have htail_eq : ∑' n : ℕ, ‖Complex.taylorHomogPoly F₁ (n + 1) z‖ ^ 2 =
      r ^ 2 * (1 - lam ^ 2) ^ 2 / (1 - lam ^ 2 * r ^ 2) := by
    simp_rw [hP_norm, tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) hlr2_lt, div_eq_mul_inv]
    ring
  let r₀ : ℝ := Real.sqrt (11 / 27)
  have hr₀_sq : r₀ ^ 2 = 11 / 27 := Real.sq_sqrt (by norm_num)
  have hr₀_lam : r₀ * lam = 1 / 3 := by
    have hnn : 0 ≤ r₀ * lam := mul_nonneg hr0_pos.le hlam_pos.le
    nlinarith [hr₀_sq, hlam_sq]
  have hbase_eq :
      (r₀ + lam) ^ 2 / (1 + r₀ * lam) ^ 2 +
          r₀ ^ 2 * (1 - lam ^ 2) ^ 2 / (1 - lam ^ 2 * r₀ ^ 2) = 1 := by
    have hid := poweredBohr_algebra_identity (r := r₀) (x := lam)
      (by linarith) (by linarith)
    rw [hr₀_sq, hr₀_lam] at hid ⊢
    norm_num at hid ⊢
    linarith [hid]
  have hterm1 : (r₀ + lam) ^ 2 / (1 + r₀ * lam) ^ 2 < (lam + r) ^ 2 / (1 + lam * r) ^ 2 := by
    have hfrac : (r₀ + lam) / (1 + r₀ * lam) < (lam + r) / (1 + lam * r) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (lam + r) * (1 + r₀ * lam) - (r₀ + lam) * (1 + lam * r) =
          (1 - lam ^ 2) * (r - r₀) := by ring
      have hpos : 0 < (1 - lam ^ 2) * (r - r₀) :=
        mul_pos (by nlinarith [hlam_sq]) (sub_pos.mpr hr.1)
      linarith
    have hsq := pow_lt_pow_left₀ hfrac (by positivity) two_ne_zero
    rwa [div_pow, div_pow] at hsq
  have hterm2 :
      r₀ ^ 2 * (1 - lam ^ 2) ^ 2 / (1 - lam ^ 2 * r₀ ^ 2) <
        r ^ 2 * (1 - lam ^ 2) ^ 2 / (1 - lam ^ 2 * r ^ 2) := by
    have hr₀_lt_r2 : r₀ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr.1 hr0_pos.le two_ne_zero
    have hnum_lt : r₀ ^ 2 * (1 - lam ^ 2) ^ 2 < r ^ 2 * (1 - lam ^ 2) ^ 2 :=
      mul_lt_mul_of_pos_right hr₀_lt_r2 (by nlinarith [hlam_sq])
    have hden_pos : 0 < 1 - lam ^ 2 * r ^ 2 := by nlinarith [hlam_sq, hr_pos, hr_lt]
    have hden_le : 1 - lam ^ 2 * r ^ 2 ≤ 1 - lam ^ 2 * r₀ ^ 2 := by
      nlinarith [hlam_sq]
    exact (div_lt_div_of_pos_right hnum_lt hden_pos).trans_le'
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)
  refine ⟨F₁, z, hF_diff, hF_maps, hF0, hi₀, hz_ball, hz_norm, ?_⟩
  rw [hFz_norm, htail_eq, div_pow]
  linarith

/-- Intended-domain joint non-vacuity sanity check on `X = Fin 2 → ℂ`, `m = 2`: pulling back
the Möbius involution `(1 / 2 - t) / (1 - (1 / 2) * t)` along `ContinuousLinearMap.proj 0`
with `u = ![1, -1]` at `z = ![1 / 2, 0]` jointly satisfies all hypotheses of
`theorem1_commonMaxCoord` on a non-constant, nonzero mapping. -/
theorem theorem1_joint_nonvacuity :
    let g : ℂ → ℂ := fun t ↦ ((1 / 2 : ℂ) - t) / (1 - (1 / 2 : ℂ) * t)
    let l : StrongDual ℂ (Fin 2 → ℂ) :=
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0
    let u : Fin 2 → ℂ := ![1, -1]
    let F : (Fin 2 → ℂ) → Fin 2 → ℂ := rankOnePolydiscMap g l u
    let z : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), 0]
    DifferentiableOn ℂ F (Metric.ball (0 : Fin 2 → ℂ) 1) ∧
      Set.MapsTo F (Metric.ball (0 : Fin 2 → ℂ) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
      (∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖) ∧
      F 0 ≠ 0 ∧
      F z ≠ F 0 ∧
      ‖z‖ ≤ Real.sqrt (11 / 27) ∧
      (∃ i₀ : Fin 2, ∀ n : ℕ, 1 ≤ n →
        ‖Complex.taylorHomogPoly F n z i₀‖ = ‖Complex.taylorHomogPoly F n z‖) ∧
      ‖F z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2 ≤ 1 := by
  intro g l u F z
  have hg_eq : g = Complex.blaschkeInvol (1 / 2) := funext fun t ↦ by
    rw [Complex.blaschkeInvol_apply]
    dsimp only [g]
    push_cast
    rfl
  have ha_abs : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    rw [hg_eq]; exact Complex.differentiableOn_blaschkeInvol ha_abs
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := by
    rw [hg_eq]; exact Complex.mapsTo_closedBall_blaschkeInvol ha_abs
  have hl : ‖l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [l, one_mul] using norm_le_pi_norm v 0
  have hu : ∀ i : Fin 2, ‖u i‖ = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    differentiableOn_rankOnePolydiscMap hg_diff hl u
  have hF_maps : Set.MapsTo F (Metric.ball (0 : Fin 2 → ℂ) 1)
      (Metric.closedBall (0 : Fin 2 → ℂ) 1) :=
    mapsTo_closedBall_rankOnePolydiscMap hg_maps hl (fun i ↦ (hu i).le)
  have hF0 : ∀ i : Fin 2, ‖F 0 i‖ = ‖F 0‖ :=
    forall_coord_norm_eq_pi_norm (c := 1 / 2) fun i ↦ by
      simp [F, rankOnePolydiscMap_apply, g, hu i]
  have hF0_ne : F 0 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [F, rankOnePolydiscMap_apply, g, u] at this
  have hFz_ne : F z ≠ F 0 := by
    intro h0
    have := congrFun h0 0
    simp [F, rankOnePolydiscMap_apply, g, l, u, z] at this
  have hz_norm : ‖z‖ ≤ Real.sqrt (11 / 27) := by
    have hz_eq : ‖z‖ = 1 / 2 := by
      have hcoord : ∀ i : Fin 2, ‖z i‖ ≤ 1 / 2 := fun i ↦ by
        fin_cases i <;> simp [z]
      have h0 : 1 / 2 ≤ ‖z‖ := by
        simpa [z] using norm_le_pi_norm z 0
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr hcoord) h0
    rw [hz_eq]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hi₀ : ∃ i₀ : Fin 2, ∀ n : ℕ, 1 ≤ n →
      ‖Complex.taylorHomogPoly F n z i₀‖ = ‖Complex.taylorHomogPoly F n z‖ :=
    ⟨0, fun n _ ↦ by
      have hnorm : ‖Complex.taylorHomogPoly F n z‖ = ‖Complex.taylorHomogPoly F n z 0‖ :=
        pi_norm_eq_of_forall_coord_norm_eq fun i ↦ by
          rw [taylorHomogPoly_rankOnePolydiscMap hg_diff hl u n z i,
            taylorHomogPoly_rankOnePolydiscMap hg_diff hl u n z 0]
          simp only [norm_mul, hu, mul_one]
      exact hnorm.symm⟩
  exact ⟨hF_diff, hF_maps, hF0, hF0_ne, hFz_ne, hz_norm, hi₀,
    theorem1_commonMaxCoord hF_diff hF_maps hF0 hz_norm hi₀⟩

end RepairsAndSharpness

section ExampleSection

/-- Monotonicity of `H_k(t) = (1 - t ^ 2) * t ^ (k - 1)` on `[√((k - 1) / (k + 1)), 1]`
for every `k ≥ 1`. -/
theorem antitoneOn_one_sub_sq_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    AntitoneOn (fun t : ℝ ↦ (1 - t ^ 2) * t ^ (k - 1))
      (Set.Icc (Real.sqrt (((k : ℝ) - 1) / ((k : ℝ) + 1))) 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · intro t₁ ht₁ t₂ ht₂ hle
    simp only [Nat.cast_one, sub_self, zero_div, Real.sqrt_zero] at ht₁ ht₂
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ ht₁.1 hle 2
    linarith
  · let a : ℝ := Real.sqrt (((k : ℝ) - 1) / ((k : ℝ) + 1))
    let H : ℝ → ℝ := fun t ↦ (1 - t ^ 2) * t ^ (k - 1)
    have hcont : ContinuousOn H (Set.Icc a 1) := by
      dsimp only [H]; fun_prop
    have hdiff : DifferentiableOn ℝ H (interior (Set.Icc a 1)) := by
      dsimp only [H]; fun_prop
    have hderiv_nonpos : ∀ t ∈ interior (Set.Icc a 1), deriv H t ≤ 0 := by
      intro t ht
      rw [interior_Icc] at ht
      have hderiv_at : HasDerivAt H
          ((-2 * t) * t ^ (k - 1) + (1 - t ^ 2) * (((k - 1 : ℕ) : ℝ) * t ^ (k - 2))) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (k - 1))
            (((k - 1 : ℕ) : ℝ) * t ^ ((k - 1) - 1)) t :=
          hasDerivAt_pow (k - 1) t
        convert h1.fun_mul h2 using 2
      rw [hderiv_at.deriv]
      have ha_pos : 0 < a := Real.sqrt_pos.mpr <|
        div_pos (by exact_mod_cast (by omega : 0 < k - 1)) (by positivity)
      have ht_pos : 0 < t := ha_pos.trans ht.1
      have hpow_eq : t ^ (k - 1) = t * t ^ (k - 2) := by
        rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      have hfac : (-2 * t) * t ^ (k - 1) + (1 - t ^ 2) * (((k - 1 : ℕ) : ℝ) * t ^ (k - 2)) =
          t ^ (k - 2) * (((k : ℝ) - 1) - ((k : ℝ) + 1) * t ^ 2) := by
        rw [hpow_eq, hcast]
        ring
      have hsq_gt : ((k : ℝ) - 1) / ((k : ℝ) + 1) < t ^ 2 := by
        have hsq := pow_lt_pow_left₀ ht.1 ha_pos.le two_ne_zero
        rwa [Real.sq_sqrt (div_nonneg (by exact_mod_cast (by omega : 0 ≤ k - 1)) (by positivity))]
          at hsq
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlin : ((k : ℝ) - 1) - ((k : ℝ) + 1) * t ^ 2 ≤ 0 := by
        have hmul := (div_lt_iff₀ hk1_pos).mp hsq_gt
        linarith
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_pos.le _) hlin
    exact antitoneOn_of_deriv_nonpos (convex_Icc a 1) hcont hdiff hderiv_nonpos

/-- Necessity of uniform initial coordinate moduli (`∀ i, ‖F 0 i‖ = ‖F 0‖`): for any
complex normed space `X`, `z₀` with `‖z₀‖ = 1`, `l ∈ supportingSet z₀`, `a₁ ∈ (√(1/3), 1)`, and
`r ∈ (0, 1)`, there exists `δ ∈ (a₁, 1)` such that for all `a₂ ∈ (δ, 1)`, the polydisc mapping
`F(z) = ((a₁ + l z)/(1 + a₁ * l z), (a₂ + l z)/(1 + a₂ * l z))` is holomorphic into
`Metric.closedBall (0 : Fin 2 → ℂ) 1` and satisfies
`1 < ‖F (r • z₀)‖ ^ 2 + ∑' n, ‖taylorHomogPoly F (n + 1) (r • z₀)‖ ^ 2`. -/
theorem example_3_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {z₀ : X} (hz₀ : ‖z₀‖ = 1) {l : StrongDual ℂ X} (hl : l ∈ supportingSet z₀)
    {a₁ : ℝ} (ha₁ : a₁ ∈ Set.Ioo (Real.sqrt (1 / 3)) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Set.Ioo a₁ 1, ∀ a₂ ∈ Set.Ioo δ 1,
      let F : X → Fin 2 → ℂ := fun z ↦
        ![((a₁ : ℂ) + l z) / (1 + (a₁ : ℂ) * l z), ((a₂ : ℂ) + l z) / (1 + (a₂ : ℂ) * l z)]
      DifferentiableOn ℂ F (Metric.ball (0 : X) 1) ∧
        Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) ∧
        1 < ‖F ((r : ℂ) • z₀)‖ ^ 2 +
          ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) ((r : ℂ) • z₀)‖ ^ 2 := by
  have ha₁_pos : 0 < a₁ := (Real.sqrt_pos.mpr (by norm_num)).trans ha₁.1
  have ha₁_lt : a₁ < 1 := ha₁.2
  have ha₁_abs : |a₁| < 1 := by rwa [abs_of_pos ha₁_pos]
  have h1a₁ : 0 < 1 - a₁ ^ 2 := by nlinarith
  let c : ℝ := (1 - a₁ ^ 2) ^ 2 * r ^ 2 * (1 + a₁ ^ 2 * r ^ 2)
  have hc_pos : 0 < c := by
    have h2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
    have h3 : 0 < 1 + a₁ ^ 2 * r ^ 2 := by positivity
    positivity
  let φ : ℝ → ℝ := fun a₂ ↦ ((a₂ + r) / (1 + a₂ * r)) ^ 2 + c
  have hφ_cont : ContinuousAt φ 1 := by
    refine ((ContinuousAt.div (by fun_prop) (by fun_prop) ?_).pow 2).add continuousAt_const
    simpa using (by linarith [hr.1] : 1 + 1 * r ≠ 0)
  have hφ_one : 1 < φ 1 := by
    have hden : 1 + r ≠ 0 := by linarith [hr.1]
    simp only [φ, one_mul, div_self hden, one_pow]
    linarith
  have hev : ∀ᶠ a₂ in 𝓝 (1 : ℝ), 1 < φ a₂ :=
    hφ_cont.eventually (lt_mem_nhds hφ_one)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hev
  let δ : ℝ := max ((a₁ + 1) / 2) (1 - ε / 2)
  have hδ_gt : a₁ < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hδ_lt : δ < 1 := max_lt (by linarith) (by linarith)
  refine ⟨δ, ⟨hδ_gt, hδ_lt⟩, fun a₂ ha₂ ↦ ?_⟩
  let F : X → Fin 2 → ℂ := fun z ↦
    ![((a₁ : ℂ) + l z) / (1 + (a₁ : ℂ) * l z), ((a₂ : ℂ) + l z) / (1 + (a₂ : ℂ) * l z)]
  have ha₂_gt : a₁ < a₂ := hδ_gt.trans ha₂.1
  have ha₂_pos : 0 < a₂ := ha₁_pos.trans ha₂_gt
  have ha₂_lt : a₂ < 1 := ha₂.2
  have ha₂_abs : |a₂| < 1 := by rwa [abs_of_pos ha₂_pos]
  rw [mem_supportingSet_iff, hz₀, Complex.ofReal_one] at hl
  let g₀ : ℂ → ℂ := fun t ↦ Complex.blaschkeInvol a₁ (-t)
  let g₁ : ℂ → ℂ := fun t ↦ Complex.blaschkeInvol a₂ (-t)
  let g : Fin 2 → ℂ → ℂ := ![g₀, g₁]
  have hg0 : g 0 = g₀ := rfl
  have hg1 : g 1 = g₁ := rfl
  have hF_eq : F = piCompDual g l := by
    ext w i
    fin_cases i <;> simp [F, g, g₀, g₁]
  have hg_diff : ∀ i : Fin 2, DifferentiableOn ℂ (g i) (Metric.ball (0 : ℂ) 1) := fun i ↦ by
    fin_cases i
    · exact differentiableOn_blaschkeNeg ha₁_abs
    · exact differentiableOn_blaschkeNeg ha₂_abs
  have hg_maps : ∀ i : Fin 2,
      Set.MapsTo (g i) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) := fun i ↦ by
    fin_cases i
    · exact mapsTo_closedBall_blaschkeNeg ha₁_abs
    · exact mapsTo_closedBall_blaschkeNeg ha₂_abs
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : X) 1) := by
    rw [hF_eq]; exact differentiableOn_piCompDual hg_diff hl.1.le
  have hF_maps : Set.MapsTo F (Metric.ball (0 : X) 1) (Metric.closedBall (0 : Fin 2 → ℂ) 1) := by
    rw [hF_eq]; exact mapsTo_piCompDual_closedBall hg_maps hl.1.le
  let z : X := (r : ℂ) • z₀
  have hr_pos : 0 < r := hr.1
  have hz_ball : z ∈ Metric.ball (0 : X) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_of_nonneg hr_pos.le, hz₀, mul_one]
    exact hr.2
  have hlz : l z = (r : ℂ) := by simp [z, hl.2]
  have hanti1 := antitoneOn_one_sub_sq_mul_pow (k := 1) le_rfl
  have hanti2 := antitoneOn_one_sub_sq_mul_pow (k := 2) (by decide)
  have hH1_le : (1 - a₂ ^ 2) * a₂ ^ 0 ≤ (1 - a₁ ^ 2) * a₁ ^ 0 :=
    hanti1 ⟨by simp [ha₁_pos.le], ha₁_lt.le⟩ ⟨by simp [ha₂_pos.le], ha₂_lt.le⟩ ha₂_gt.le
  have hH2_le : (1 - a₂ ^ 2) * a₂ ^ 1 ≤ (1 - a₁ ^ 2) * a₁ ^ 1 := by
    have hlo1 : Real.sqrt (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ≤ a₁ := by
      rw [show (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) = 1 / 3 by norm_num]
      exact ha₁.1.le
    exact hanti2 ⟨hlo1, ha₁_lt.le⟩ ⟨hlo1.trans ha₂_gt.le, ha₂_lt.le⟩ ha₂_gt.le
  have hFz1 : (a₂ + r) / (1 + a₂ * r) ≤ ‖F z‖ := by
    have h1 : F z 1 = (((a₂ + r) / (1 + a₂ * r) : ℝ) : ℂ) := by
      simp only [F, hlz]
      push_cast
      rfl
    have hle := norm_le_pi_norm (F z) 1
    rwa [h1, Complex.norm_of_nonneg (by positivity)] at hle
  have hP1_0 : ‖Complex.taylorHomogPoly F 1 z 0‖ = (1 - a₁ ^ 2) * r := by
    rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hl.1.le 1 z 0, hg0]
    dsimp only [g₀]
    rw [hlz, norm_mul, norm_pow, pow_one,
      norm_taylorCoeffZero_blaschkeNeg ha₁_pos.le ha₁_lt le_rfl,
      Complex.norm_of_nonneg hr_pos.le, pow_zero, mul_one]
  have hP1_1 : ‖Complex.taylorHomogPoly F 1 z 1‖ = (1 - a₂ ^ 2) * r := by
    rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hl.1.le 1 z 1, hg1]
    dsimp only [g₁]
    rw [hlz, norm_mul, norm_pow, pow_one,
      norm_taylorCoeffZero_blaschkeNeg ha₂_pos.le ha₂_lt le_rfl,
      Complex.norm_of_nonneg hr_pos.le, pow_zero, mul_one]
  have hP1 : ‖Complex.taylorHomogPoly F 1 z‖ = (1 - a₁ ^ 2) * r := by
    have hcoord : ∀ i : Fin 2, ‖Complex.taylorHomogPoly F 1 z i‖ ≤ (1 - a₁ ^ 2) * r :=
      fun i ↦ by
        fin_cases i
        · exact hP1_0.le
        · change ‖Complex.taylorHomogPoly F 1 z 1‖ ≤ _
          rw [hP1_1]
          nlinarith [hH1_le, hr_pos]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (mul_nonneg h1a₁.le hr_pos.le)).mpr hcoord)
      (hP1_0 ▸ norm_le_pi_norm (Complex.taylorHomogPoly F 1 z) 0)
  have hP2_0 : ‖Complex.taylorHomogPoly F 2 z 0‖ = (1 - a₁ ^ 2) * a₁ * r ^ 2 := by
    rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hl.1.le 2 z 0, hg0]
    dsimp only [g₀]
    rw [hlz, norm_mul, norm_pow,
      norm_taylorCoeffZero_blaschkeNeg ha₁_pos.le ha₁_lt (by decide),
      Complex.norm_of_nonneg hr_pos.le, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
  have hP2_1 : ‖Complex.taylorHomogPoly F 2 z 1‖ = (1 - a₂ ^ 2) * a₂ * r ^ 2 := by
    rw [hF_eq, taylorHomogPoly_piCompDual hg_diff hl.1.le 2 z 1, hg1]
    dsimp only [g₁]
    rw [hlz, norm_mul, norm_pow,
      norm_taylorCoeffZero_blaschkeNeg ha₂_pos.le ha₂_lt (by decide),
      Complex.norm_of_nonneg hr_pos.le, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
  have hP2 : ‖Complex.taylorHomogPoly F 2 z‖ = (1 - a₁ ^ 2) * a₁ * r ^ 2 := by
    have hcoord : ∀ i : Fin 2,
        ‖Complex.taylorHomogPoly F 2 z i‖ ≤ (1 - a₁ ^ 2) * a₁ * r ^ 2 := fun i ↦ by
      fin_cases i
      · exact hP2_0.le
      · change ‖Complex.taylorHomogPoly F 2 z 1‖ ≤ _
        rw [hP2_1]
        nlinarith [hH2_le, sq_nonneg r]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg h1a₁.le ha₁_pos.le)
        (sq_nonneg r))).mpr hcoord)
      (hP2_0 ▸ norm_le_pi_norm (Complex.taylorHomogPoly F 2 z) 0)
  have htail := norm_taylorHomogPoly_one_two_le_tsum hF_diff hF_maps hz_ball
  have ha₂_ball : a₂ ∈ Metric.ball (1 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ha₂_lt), neg_sub]
    have : 1 - ε / 2 ≤ δ := le_max_right _ _
    linarith [ha₂.1]
  have hφ_gt : 1 < φ a₂ := hε ha₂_ball
  have hsq0 : ((a₂ + r) / (1 + a₂ * r)) ^ 2 ≤ ‖F z‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hFz1 2
  have hc_eq : ((1 - a₁ ^ 2) * r) ^ 2 + ((1 - a₁ ^ 2) * a₁ * r ^ 2) ^ 2 = c := by
    dsimp only [c]; ring
  refine ⟨hF_diff, hF_maps, ?_⟩
  change 1 < ‖F z‖ ^ 2 + ∑' n : ℕ, ‖Complex.taylorHomogPoly F (n + 1) z‖ ^ 2
  rw [hP1, hP2] at htail
  dsimp only [φ] at hφ_gt
  linarith

end ExampleSection

end Papers.arxiv_2511_18953
