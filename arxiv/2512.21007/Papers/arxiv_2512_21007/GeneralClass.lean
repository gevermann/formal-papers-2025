module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski,
   "Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of
   univalent functions", arXiv:2512.21007 (v1), https://arxiv.org/abs/2512.21007v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2512_21007.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Toeplitz and Symmetric Toeplitz Determinants on the Univalent Class $\mathcal{S}$ and Inverses

This module formalizes the coefficient estimates, forward Toeplitz and symmetric Toeplitz bounds
(cited Theorems A and B), inverse Toeplitz invariance and sharp bounds (Section 2, Theorem 1 and
Corollary 1), and inverse symmetric Toeplitz bounds (Section 3, Theorem 2) for the normalized
univalent (*schlicht*) class $\mathcal{S}$ (`Complex.IsSchlicht`) in Milutin Obradović and Nikola
Tuneski, *"Toeplitz and symmetric Toeplitz determinants for inverse functions of certain classes of
univalent functions"* (`arXiv:2512.21007v1`), formulated directly on `Complex.taylorCoeffZero`,
`toeplitzDet`, `Complex.taylorSymmToeplitzDet`, and `Function.invFunOn f (Metric.ball 0 1)`:

* **Coefficient bounds on $\mathcal{S}$**: Bieberbach's bound $|a_2| \le 2$
  (`norm_taylorCoeffZero_two_le_two`, proved under standard Lean axioms via
  `Complex.norm_iteratedDeriv_two_zero_div_two_le_two`), the Fekete–Szegö inequality at $\mu = 1$,
  $|a_3 - a_2^2| \le 1$ (`norm_taylorCoeffZero_three_sub_sq_le_one`, proved under standard Lean
  axioms by applying Gronwall's area theorem to the exterior schlicht map
  $\zeta \mapsto f(\zeta^{-1})^{-1}$ whose first negative Laurent coefficient is $a_2^2 - a_3$),
  and the general coefficient bound $|a_n| \le n$ (`norm_taylorCoeffZero_le_of_isSchlicht`)
  together with its specializations $|a_3| \le 3$ and $|a_4| \le 4$
  (`norm_taylorCoeffZero_three_le_three`, `norm_taylorCoeffZero_four_le_four`, which invoke
  de Branges' coefficient megatheorem
  `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht`).
* **Forward Toeplitz and symmetric Toeplitz bounds on $\mathcal{S}$ (Theorems A and B)**:
  $-3 \le \mathrm{Re}\,T_{2,1}(f) \le 1$ and $-1 \le \mathrm{Re}\,T_{3,1}(f) \le 8$
  (`theoremA_toeplitzDet_bounds`), and $|T^s_{2,2}(f)| \le 13$, $|T^s_{2,3}(f)| \le 25$, and
  $|T^s_{3,1}(f)| \le 24$ (`theoremB_symmToeplitzDet_bounds`, using the factorization
  $1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2 = (1 - a_3)(1 + (a_3 - a_2^2) - a_2^2)$), together with
  sharpness witnesses on `id`, `Complex.koebeFun`, `extremalF1`, and `extremalF2`.
* **Inverse Toeplitz invariance and sharp bounds (Section 2, Theorem 1 and Corollary 1)**:
  $T_{2,1}(f^{-1}) = T_{2,1}(f)$ and $T_{3,1}(f^{-1}) = T_{3,1}(f)$
  (`theorem1_toeplitzDet_invFunOn`), the resulting sharp bounds on $T_{2,1}(f^{-1})$ and
  $T_{3,1}(f^{-1})$ (`corollary1_toeplitzDet_invFunOn_bounds`), and explicit extremal evaluations
  for $k(z) = z / (1 - z)^2$, $f_1(z) = z / (1 - z + z^2)$ (`extremalF1`), and $f(z) = z$ (`id`).
* **Inverse coefficient and symmetric Toeplitz bounds (Section 3, Theorem 2)**:
  sharp inverse Taylor coefficient bounds $|A_2| \le 2$, $|A_3| \le 5$, and $|A_4| \le 14$,
  invariance $T^s_{3,1}(f^{-1}) = T^s_{3,1}(f)$ (`taylorSymmToeplitzDet_three_one_invFunOn`), sharp
  bounds $|T^s_{2,2}(f^{-1})| \le 29$, $|T^s_{2,3}(f^{-1})| \le 221$, and
  $|T^s_{3,1}(f^{-1})| \le 24$ (`theorem2_symmToeplitzDet_invFunOn_bounds`), and joint sharpness on
  $f_2(z) = z / (1 - i z)^2$ (`extremalF2`).

## Main declarations

* `Papers.arxiv_2512_21007.norm_taylorCoeffZero_le_of_isSchlicht`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_two_le_two`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_three_le_three`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_four_le_four`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_three_sub_sq_le_one`: coefficient and $\mu = 1$
  Fekete–Szegö bounds on $\mathcal{S}$.
* `Papers.arxiv_2512_21007.theoremA_toeplitzDet_bounds`,
  `Papers.arxiv_2512_21007.theoremB_symmToeplitzDet_bounds`: forward Toeplitz and symmetric
  Toeplitz determinant bounds on $\mathcal{S}$.
* `Papers.arxiv_2512_21007.extremalF1`, `Papers.arxiv_2512_21007.isSchlicht_extremalF1`,
  `Papers.arxiv_2512_21007.extremalF2`, `Papers.arxiv_2512_21007.isSchlicht_extremalF2`:
  extremal univalent maps $f_1(z) = z / (1 - z + z^2)$ and $f_2(z) = z / (1 - i z)^2$.
* `Papers.arxiv_2512_21007.toeplitzDet_two_one_invFunOn`,
  `Papers.arxiv_2512_21007.toeplitzDet_three_one_invFunOn`,
  `Papers.arxiv_2512_21007.theorem1_toeplitzDet_invFunOn`,
  `Papers.arxiv_2512_21007.koebeFun_toeplitzDet_three_one_invFunOn_ne_two_one`,
  `Papers.arxiv_2512_21007.corollary1_toeplitzDet_invFunOn_bounds`: inverse Toeplitz invariance,
  counterexample to the typographical display in Theorem 1, and sharp bounds.
* `Papers.arxiv_2512_21007.norm_taylorCoeffZero_invFunOn_two_le`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_invFunOn_three_le`,
  `Papers.arxiv_2512_21007.norm_taylorCoeffZero_invFunOn_four_le`,
  `Papers.arxiv_2512_21007.taylorSymmToeplitzDet_three_one_invFunOn`,
  `Papers.arxiv_2512_21007.theorem2_symmToeplitzDet_invFunOn_bounds`: inverse Taylor coefficient
  bounds, $T^s_{3,1}$ invariance, and sharp inverse symmetric Toeplitz bounds.

## Source correspondence

In `MONT-2025-6-v1.tex`:

* Section 1, Theorem A (lines 246–250): `theoremA_toeplitzDet_bounds`,
  `neg_three_le_re_toeplitzDet_two_one`, `re_toeplitzDet_two_one_le_one`,
  `neg_one_le_re_toeplitzDet_three_one`, `re_toeplitzDet_three_one_le_eight`.
* Section 1, Theorem B (lines 270–274): `theoremB_symmToeplitzDet_bounds`,
  `norm_taylorSymmToeplitzDet_two_two_le`, `norm_taylorSymmToeplitzDet_two_three_le`,
  `norm_taylorSymmToeplitzDet_three_one_le`.
* Section 2, Theorem 1 (`\label{25-th-1}`, lines 325–344) and Corollary 1 (lines 347–352):
  `toeplitzDet_two_one_invFunOn`, `toeplitzDet_three_one_invFunOn`,
  `theorem1_toeplitzDet_invFunOn`, `koebeFun_toeplitzDet_three_one_invFunOn_ne_two_one`,
  `corollary1_toeplitzDet_invFunOn_bounds`, `toeplitzDet_two_one_invFunOn_id`,
  `toeplitzDet_two_one_invFunOn_extremalF1`, `extremalF1`, `isSchlicht_extremalF1`.
* Section 3, Theorem 2 (`\label{25-th-2}`, lines 363–407):
  `norm_taylorCoeffZero_three_sub_sq_le_one`, `norm_taylorCoeffZero_invFunOn_two_le`,
  `norm_taylorCoeffZero_invFunOn_three_le`, `norm_taylorCoeffZero_invFunOn_four_le`,
  `taylorSymmToeplitzDet_three_one_invFunOn`, `theorem2_symmToeplitzDet_invFunOn_bounds`,
  `extremalF2`, `isSchlicht_extremalF2`.

## Formalization Notes

* **`arXiv:2512.21007v1`, Section 2, Theorem 1 (`\label{25-th-1}`, line 327)**: The displayed
  equation in Theorem 1 prints $T_{3,1}(f^{-1}) = T_{2,1}(f)$, whereas the proof immediately below
  (lines 337–341) computes $T_{3,1}(f^{-1}) = T_{3,1}(f)$ and Corollary 1 (line 349) applies
  $T_{3,1}(f^{-1}) = T_{3,1}(f)$ together with Theorem A. On the Koebe function
  $k(z) = z / (1 - z)^2 \in \mathcal{S}$, $T_{3,1}(k^{-1}) = 8 \neq -3 = T_{2,1}(k)$
  (`koebeFun_toeplitzDet_three_one_invFunOn_ne_two_one`), while the intended identity
  $T_{3,1}(f^{-1}) = T_{3,1}(f)$ holds for every $f \in \mathcal{S}$
  (`toeplitzDet_three_one_invFunOn`).
* **`arXiv:2512.21007v1`, Section 2, Corollary 1 (lines 350–351)**: The prose names $k$ and $f_1$
  as the extremal functions reaching the four boundary values $\{-3, 1, -1, 8\}$; $k$ attains $-3$
  and $8$ and $f_1$ attains $-1$, whereas $T_{2,1}(k^{-1}) = -3$ and $T_{2,1}(f_1^{-1}) = 0$
  (`corollary1_named_extremals_ne_one`), while the upper bound $T_{2,1}(f^{-1}) = 1$ is attained by
  $f(z) = z \in \mathcal{S}$ (`toeplitzDet_two_one_invFunOn_id`).
-/

public section

open Complex Filter Function Metric PaperLib Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_21007

/-! ### Part 1: Coefficient and Fekete–Szegö bounds on $\mathcal{S}$ -/

/-- For every normalized univalent function $f \in \mathcal{S}$ and integer $n \ge 1$, the $n$-th
origin Taylor coefficient satisfies $|a_n| \le n$ (via de Branges' coefficient theorem). -/
theorem norm_taylorCoeffZero_le_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {n : ℕ}
    (hn : 1 ≤ n) : ‖Complex.taylorCoeffZero f n‖ ≤ (n : ℝ) := by
  rw [Complex.taylorCoeffZero_def]
  exact Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht hf hn

/-- Bieberbach's second-coefficient bound $|a_2| \le 2$ for $f \in \mathcal{S}$, proved under
standard Lean axioms via Gronwall's area theorem. -/
theorem norm_taylorCoeffZero_two_le_two {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := by
  rw [Complex.taylorCoeffZero_two]
  exact Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf

/-- Third-coefficient bound $|a_3| \le 3$ for $f \in \mathcal{S}$. -/
theorem norm_taylorCoeffZero_three_le_three {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 3‖ ≤ 3 := by
  simpa using norm_taylorCoeffZero_le_of_isSchlicht hf (by decide : 1 ≤ 3)

/-- Fourth-coefficient bound $|a_4| \le 4$ for $f \in \mathcal{S}$. -/
theorem norm_taylorCoeffZero_four_le_four {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 4‖ ≤ 4 := by
  simpa using norm_taylorCoeffZero_le_of_isSchlicht hf (by decide : 1 ≤ 4)

/-- Exact origin Taylor coefficients of the rotated Koebe function
$k_\theta(z) = z / (1 - e^{i\theta} z)^2$ across all orders $n \in \mathbb{N}$. -/
theorem taylorCoeffZero_rotatedKoebeFun (θ : ℝ) (n : ℕ) :
    Complex.taylorCoeffZero (Complex.rotatedKoebeFun θ) n =
      if n = 0 then 0 else (n : ℂ) * Complex.exp (((n - 1 : ℕ) : ℂ) * θ * I) := by
  rw [Complex.taylorCoeffZero_def, Complex.iteratedDeriv_rotatedKoebeFun_zero_div_factorial]

/-- Exact origin Taylor coefficients $a_n = n$ of the Koebe function $k(z) = z / (1 - z)^2$ for all
$n \in \mathbb{N}$ (including $a_0 = 0$). -/
theorem taylorCoeffZero_koebeFun (n : ℕ) : Complex.taylorCoeffZero Complex.koebeFun n = n := by
  have heq : Complex.koebeFun = Complex.rotatedKoebeFun 0 :=
    funext fun z ↦ (Complex.rotatedKoebeFun_zero z).symm
  rw [heq, taylorCoeffZero_rotatedKoebeFun]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn]
    simp

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same, hf.deriv_zero]
    exact one_ne_zero
  · rw [dslope_of_ne _ hz0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
    exact div_ne_zero
      (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0

private lemma exists_taylor_rem_of_differentiableOn {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        h z = (∑ i ∈ Finset.range k, Complex.taylorCoeffZero h i * z ^ i) + z ^ k * R z := by
  let c : ℕ → ℂ := fun n ↦ Complex.taylorCoeffZero h (n + k)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let R : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) c
  have hrad_pos : 0 < p.radius := by
    let ρ : ℝ≥0 := ⟨(1 : ℝ) / 2, by positivity⟩
    have hρ_pos_real : (0 : ℝ) < (ρ : ℝ) := by change (0 : ℝ) < (1 : ℝ) / 2; norm_num
    have hρ_pos : (0 : ℝ≥0∞) < ρ := ENNReal.coe_pos.mpr (by exact_mod_cast hρ_pos_real)
    refine lt_of_lt_of_le hρ_pos (p.le_radius_of_summable_norm ?_)
    let z₀ : ℂ := ((ρ : ℝ) : ℂ)
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      change (1 : ℝ) / 2 < 1
      norm_num
    have hz₀_ne : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos_real.ne'
    have hshift := (hasSum_nat_add_iff' k).mpr
      (Complex.hasSum_taylorCoeffZero_mul_pow hh hz₀_mem)
    have hmul := hshift.mul_left ((z₀ ^ k)⁻¹)
    have hcongr : (fun n : ℕ ↦ (z₀ ^ k)⁻¹ * (Complex.taylorCoeffZero h (n + k) * z₀ ^ (n + k))) =
        fun n : ℕ ↦ c n * z₀ ^ n := by
      ext n
      dsimp [c]
      rw [pow_add]
      field_simp [pow_ne_zero k hz₀_ne]
    rw [hcongr] at hmul
    convert hmul.summable.norm using 1
    ext n
    simp [p, z₀]
  have hR_cont : ContinuousAt R 0 :=
    (p.hasFPowerSeriesOnBall hrad_pos).continuousOn.continuousAt
      (Metric.eball_mem_nhds 0 hrad_pos)
  refine ⟨R, hR_cont, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz_ne
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Finset.sum_range_succ']
    simp
  · have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz_ne
    have hshift := (hasSum_nat_add_iff' k).mpr
      (Complex.hasSum_taylorCoeffZero_mul_pow hh hz)
    have hmul := hshift.mul_left ((z ^ k)⁻¹)
    have hcongr : (fun n : ℕ ↦ (z ^ k)⁻¹ * (Complex.taylorCoeffZero h (n + k) * z ^ (n + k))) =
        fun n : ℕ ↦ c n • z ^ n := by
      ext n
      simp only [c, smul_eq_mul, pow_add]
      field_simp [hzk_ne]
    rw [hcongr] at hmul
    have hR_val : R z =
        (z ^ k)⁻¹ * (h z - ∑ i ∈ Finset.range k, Complex.taylorCoeffZero h i * z ^ i) := by
      dsimp [R]
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact hmul.tsum_eq
    have hzk_R : z ^ k * R z =
        h z - ∑ i ∈ Finset.range k, Complex.taylorCoeffZero h i * z ^ i := by
      rw [hR_val, ← mul_assoc, mul_inv_cancel₀ hzk_ne, one_mul]
    linear_combination -hzk_R

private lemma eq_zero_of_add_mul_nhdsNE_zero {c : ℂ} {K : ℂ → ℂ} (hK : ContinuousAt K 0)
    (heq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c + z * K z = 0) : c = 0 := by
  have ht : Tendsto (fun z : ℂ ↦ c + z * K z) (𝓝[≠] 0) (𝓝 (c + 0 * K 0)) :=
    (tendsto_const_nhds.add (continuousAt_id.mul hK)).mono_left nhdsWithin_le_nhds
  have hev : (fun _ : ℂ ↦ (0 : ℂ)) =ᶠ[𝓝[≠] 0] fun z : ℂ ↦ c + z * K z :=
    heq.mono fun _ hz ↦ hz.symm
  have h0 : Tendsto (fun z : ℂ ↦ c + z * K z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' hev
  simpa using tendsto_nhds_unique ht h0

private lemma hasExteriorSchlichtExpansion_inv_comp_inv {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ∃ b : ℕ → ℂ,
      Complex.HasExteriorSchlichtExpansion (fun ζ ↦ (f ζ⁻¹)⁻¹) (-Complex.taylorCoeffZero f 2) b ∧
        b 1 = Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_ne : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → f z ≠ 0 := fun hz hz0 hfz ↦
    hz0 (hf.injOn hz h0_mem (hfz.trans hf.map_zero.symm))
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hf.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (hf_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  have hg_inj : InjOn g {z : ℂ | 1 < ‖z‖} := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    inv_inj.mp (hf.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  let d : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ (d z)⁻¹
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hd_diff.inv fun z hz ↦ dslope_ne_zero_of_isSchlicht hf hz
  have hd_zero : d 0 = 1 := hf.isNormalizedAnalytic.dslope_zero
  have hq0 : Complex.taylorCoeffZero q 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero]
    simp [q, hd_zero]
  have hd_mul_z : ∀ z : ℂ, z * d z = f z := fun z ↦
    (hf.isNormalizedAnalytic.eq_mul_dslope z).symm
  obtain ⟨Rd, hRd_cont, hf_rem4⟩ :=
    exists_taylor_rem_of_differentiableOn hf.differentiableOn (by decide : 1 ≤ 4)
  have hd_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      d w = 1 + Complex.taylorCoeffZero f 2 * w + Complex.taylorCoeffZero f 3 * w ^ 2 +
        w ^ 3 * Rd w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp [hd_zero]
    · have hfw := hf_rem4 w hw
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.taylorCoeffZero_zero,
        hf.map_zero, Complex.taylorCoeffZero_one, hf.deriv_zero] at hfw
      have hmul : w * d w =
          w * (1 + Complex.taylorCoeffZero f 2 * w + Complex.taylorCoeffZero f 3 * w ^ 2 +
            w ^ 3 * Rd w) := by
        rw [hd_mul_z w, hfw]
        ring
      exact mul_left_cancel₀ hw_ne hmul
  obtain ⟨Rq, hRq_cont, hq_rem3⟩ :=
    exists_taylor_rem_of_differentiableOn hq_diff (by decide : 1 ≤ 3)
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a₃ : ℂ := Complex.taylorCoeffZero f 3
  let q₁ : ℂ := Complex.taylorCoeffZero q 1
  let q₂ : ℂ := Complex.taylorCoeffZero q 2
  have hq_exp : ∀ w ∈ Metric.ball (0 : ℂ) 1, q w = 1 + q₁ * w + q₂ * w ^ 2 + w ^ 3 * Rq w := by
    intro w hw
    have hqw := hq_rem3 w hw
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0] at hqw
    dsimp [q₁, q₂]
    linear_combination hqw
  let M : ℂ → ℂ := fun w ↦
    Rq w + Rd w + a₂ * q₂ + a₃ * q₁ +
      w * (a₂ * Rq w + a₃ * q₂ + q₁ * Rd w) +
      w ^ 2 * (a₃ * Rq w + q₂ * Rd w) + w ^ 3 * (Rd w * Rq w)
  have hM_cont : ContinuousAt M 0 := by
    dsimp [M]
    fun_prop
  have hprod_id : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (q₁ + a₂) * w + (q₂ + a₂ * q₁ + a₃) * w ^ 2 + w ^ 3 * M w = 0 := by
    intro w hw
    have hdq : d w * q w - 1 = 0 :=
      sub_eq_zero.mpr (mul_inv_cancel₀ (dslope_ne_zero_of_isSchlicht hf hw))
    rw [hd_exp w hw, hq_exp w hw] at hdq
    dsimp [a₂, a₃, q₁, q₂, M] at hdq ⊢
    linear_combination hdq
  have hmem_ne : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)
  have hq1_add : q₁ + a₂ = 0 := by
    let K₁ : ℂ → ℂ := fun w ↦ (q₂ + a₂ * q₁ + a₃) + w * M w
    have hK₁_cont : ContinuousAt K₁ 0 := by
      dsimp [K₁]
      fun_prop
    refine eq_zero_of_add_mul_nhdsNE_zero hK₁_cont ?_
    filter_upwards [hmem_ne, self_mem_nhdsWithin] with w hw hw_ne
    have hp : w * ((q₁ + a₂) + w * K₁ w) = 0 := by
      dsimp [K₁]
      linear_combination hprod_id w hw
    exact (mul_eq_zero.mp hp).resolve_left hw_ne
  have hq1 : q₁ = -a₂ := by linear_combination hq1_add
  have hq2_rel : q₂ + a₂ * q₁ + a₃ = 0 := by
    refine eq_zero_of_add_mul_nhdsNE_zero hM_cont ?_
    filter_upwards [hmem_ne, self_mem_nhdsWithin] with w hw hw_ne
    have hw_id := hprod_id w hw
    rw [hq1_add, zero_mul, zero_add] at hw_id
    have hp : w ^ 2 * ((q₂ + a₂ * q₁ + a₃) + w * M w) = 0 := by
      linear_combination hw_id
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hw_ne)
  have hq2 : q₂ = a₂ ^ 2 - a₃ := by
    rw [hq1] at hq2_rel
    linear_combination hq2_rel
  let b : ℕ → ℂ := fun n ↦ if n = 0 then 0 else Complex.taylorCoeffZero q (n + 1)
  refine ⟨b, Complex.hasExteriorSchlichtExpansion_iff.mpr ⟨hg_diff, hg_inj, ?_⟩, ?_⟩
  · intro ζ hζ
    have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans hζ
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
    have hz_mem : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := hinv_mem hζ
    have hsum_q := Complex.hasSum_taylorCoeffZero_mul_pow hq_diff hz_mem
    have hshift := (hasSum_nat_add_iff' 2).mpr hsum_q
    have hsum2 : (∑ i ∈ Finset.range 2, Complex.taylorCoeffZero q i * (ζ⁻¹) ^ i) =
        1 - a₂ * ζ⁻¹ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0]
      change 0 + 1 * (ζ⁻¹) ^ 0 + q₁ * (ζ⁻¹) ^ 1 = 1 - a₂ * ζ⁻¹
      rw [hq1]
      ring
    rw [hsum2] at hshift
    have hmul := hshift.mul_left ζ
    have hqz_val : q ζ⁻¹ = ζ⁻¹ * g ζ := by
      let z : ℂ := ζ⁻¹
      have hz0 : z ≠ 0 := inv_ne_zero hζ0
      change (d z)⁻¹ = z * (f z)⁻¹
      rw [← hd_mul_z z, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
    have hrhs : ζ * (q ζ⁻¹ - (1 - a₂ * ζ⁻¹)) = g ζ - ζ - (-a₂) := by
      rw [hqz_val]
      field_simp [hζ0]
      ring
    rw [hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    have hb_val : b (n + 1) = Complex.taylorCoeffZero q (n + 2) := by simp [b]
    rw [hb_val]
    have hzpow : ζ ^ (-((n + 1 : ℕ) : ℤ)) = (ζ⁻¹) ^ (n + 1) := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hzpow, pow_succ (ζ⁻¹) (n + 1)]
    field_simp [hζ0]
  · simp [b, q₂, a₂, a₃, hq2]

/-- **Fekete–Szegö inequality at $\mu = 1$**: for every normalized univalent function
$f \in \mathcal{S}$, $|a_3 - a_2^2| \le 1$, proved under standard Lean axioms via Gronwall's area
theorem on $\zeta \mapsto f(\zeta^{-1})^{-1}$. -/
theorem norm_taylorCoeffZero_three_sub_sq_le_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2‖ ≤ 1 := by
  obtain ⟨b, hg, hb1⟩ := hasExteriorSchlichtExpansion_inv_comp_inv hf
  have hle := Complex.norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion hg
  rw [norm_sub_rev, ← hb1]
  exact hle

/-- Every rotated Koebe function $k_\theta \in \mathcal{S}$ attains equality
$|a_3 - a_2^2| = 1$ in the $\mu = 1$ Fekete–Szegö inequality. -/
theorem norm_taylorCoeffZero_three_sub_sq_rotatedKoebeFun (θ : ℝ) :
    ‖Complex.taylorCoeffZero (Complex.rotatedKoebeFun θ) 3 -
      Complex.taylorCoeffZero (Complex.rotatedKoebeFun θ) 2 ^ 2‖ = 1 := by
  rw [taylorCoeffZero_rotatedKoebeFun, taylorCoeffZero_rotatedKoebeFun]
  simp only [show (3 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
    show (3 - 1 : ℕ) = 2 by decide, show (2 - 1 : ℕ) = 1 by decide]
  have hexp :
      ((3 : ℕ) : ℂ) * Complex.exp (((2 : ℕ) : ℂ) * θ * I) -
          (((2 : ℕ) : ℂ) * Complex.exp (((1 : ℕ) : ℂ) * θ * I)) ^ 2 =
        -Complex.exp ((((2 * θ : ℝ)) : ℂ) * I) := by
    have hsq : Complex.exp (((1 : ℕ) : ℂ) * θ * I) ^ 2 =
        Complex.exp (((2 : ℕ) : ℂ) * θ * I) := by
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (((2 : ℕ) : ℂ) * θ * I) = Complex.exp ((((2 * θ : ℝ)) : ℂ) * I) := by
      congr 1
      push_cast
      ring
    push_cast at hsq h2 ⊢
    linear_combination -4 * hsq + (-1) * h2
  rw [hexp, norm_neg, Complex.norm_exp_ofReal_mul_I]

/-! ### Part 2: Forward Toeplitz and symmetric Toeplitz bounds on $\mathcal{S}$ -/

/-- For every $f \in \mathcal{S}$ and $q \in \mathbb{N}$, the Hermitian Toeplitz determinant
$T_{q,1}(f)$ is real ($\mathrm{Im}\,T_{q,1}(f) = 0$). -/
theorem im_toeplitzDet_one_of_isSchlicht (q : ℕ) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (toeplitzDet f q 1).im = 0 :=
  im_toeplitzDet_one_eq_zero q hf.isNormalizedAnalytic.taylorCoeffZero_eq_one

/-- For every $f \in \mathcal{S}$ and $q \in \mathbb{N}$, $T_{q,1}(f)$ equals the real cast of its
real part. -/
theorem toeplitzDet_one_eq_ofReal_re (q : ℕ) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    toeplitzDet f q 1 = ((toeplitzDet f q 1).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [im_toeplitzDet_one_of_isSchlicht q hf]

/-- Lower bound $-3 \le \mathrm{Re}\,T_{2,1}(f)$ on $\mathcal{S}$, proved under standard Lean
axioms. -/
theorem neg_three_le_re_toeplitzDet_two_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (-3 : ℝ) ≤ (toeplitzDet f 2 1).re := by
  rw [re_toeplitzDet_two_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one]
  have h2 := norm_taylorCoeffZero_two_le_two hf
  nlinarith [norm_nonneg (Complex.taylorCoeffZero f 2)]

/-- Upper bound $\mathrm{Re}\,T_{2,1}(f) \le 1$ on $\mathcal{S}$, proved under standard Lean
axioms. -/
theorem re_toeplitzDet_two_one_le_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (toeplitzDet f 2 1).re ≤ 1 := by
  rw [re_toeplitzDet_two_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one]
  nlinarith [sq_nonneg ‖Complex.taylorCoeffZero f 2‖]

private lemma re_toeplitzDet_three_one_eq_sq_sub_norm_sq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (toeplitzDet f 3 1).re =
      (‖Complex.taylorCoeffZero f 2‖ ^ 2 - 1) ^ 2 -
        ‖Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2‖ ^ 2 := by
  rw [re_toeplitzDet_three_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one]
  let u : ℂ := Complex.taylorCoeffZero f 2 ^ 2
  let d : ℂ := Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2
  have ha3 : Complex.taylorCoeffZero f 3 = u + d := by
    dsimp [u, d]
    ring
  have hu_norm : (‖Complex.taylorCoeffZero f 2‖ ^ 2) ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    have h1 : ‖u‖ = ‖Complex.taylorCoeffZero f 2‖ ^ 2 := norm_pow (Complex.taylorCoeffZero f 2) 2
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  have ha3_norm : ‖Complex.taylorCoeffZero f 3‖ ^ 2 = (u.re + d.re) ^ 2 + (u.im + d.im) ^ 2 := by
    rw [ha3, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hd_norm : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : (Complex.taylorCoeffZero f 2 ^ 2 * starRingEnd ℂ (Complex.taylorCoeffZero f 3)).re =
      u.re * (u.re + d.re) + u.im * (u.im + d.im) := by
    change (u * starRingEnd ℂ (Complex.taylorCoeffZero f 3)).re = _
    rw [ha3, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
    ring
  change 2 * (Complex.taylorCoeffZero f 2 ^ 2 * starRingEnd ℂ (Complex.taylorCoeffZero f 3)).re -
      2 * ‖Complex.taylorCoeffZero f 2‖ ^ 2 - ‖Complex.taylorCoeffZero f 3‖ ^ 2 + 1 =
    (‖Complex.taylorCoeffZero f 2‖ ^ 2 - 1) ^ 2 - ‖d‖ ^ 2
  rw [hre, ha3_norm, hd_norm]
  linear_combination -hu_norm

/-- Lower bound $-1 \le \mathrm{Re}\,T_{3,1}(f)$ on $\mathcal{S}$, proved under standard Lean
axioms via the identity $\mathrm{Re}\,T_{3,1}(f) = (|a_2|^2 - 1)^2 - |a_3 - a_2^2|^2$ and the
$\mu = 1$ Fekete–Szegö bound. -/
theorem neg_one_le_re_toeplitzDet_three_one {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (-1 : ℝ) ≤ (toeplitzDet f 3 1).re := by
  rw [re_toeplitzDet_three_one_eq_sq_sub_norm_sq hf]
  have hfs := norm_taylorCoeffZero_three_sub_sq_le_one hf
  nlinarith [sq_nonneg (‖Complex.taylorCoeffZero f 2‖ ^ 2 - 1),
    norm_nonneg (Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2)]

/-- Upper bound $\mathrm{Re}\,T_{3,1}(f) \le 8$ on $\mathcal{S}$. -/
theorem re_toeplitzDet_three_one_le_eight {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (toeplitzDet f 3 1).re ≤ 8 := by
  rw [re_toeplitzDet_three_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one]
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a₃ : ℂ := Complex.taylorCoeffZero f 3
  have hx : ‖a₂‖ ≤ 2 := norm_taylorCoeffZero_two_le_two hf
  have hy : ‖a₃‖ ≤ 3 := norm_taylorCoeffZero_three_le_three hf
  have hre : (a₂ ^ 2 * starRingEnd ℂ a₃).re ≤ ‖a₂‖ ^ 2 * ‖a₃‖ := by
    calc
      (a₂ ^ 2 * starRingEnd ℂ a₃).re ≤ ‖a₂ ^ 2 * starRingEnd ℂ a₃‖ := Complex.re_le_norm _
      _ = ‖a₂‖ ^ 2 * ‖a₃‖ := by rw [norm_mul, norm_pow, Complex.norm_conj]
  have hx2 : ‖a₂‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg a₂]
  change 2 * (a₂ ^ 2 * starRingEnd ℂ a₃).re - 2 * ‖a₂‖ ^ 2 - ‖a₃‖ ^ 2 + 1 ≤ 8
  rcases le_total ‖a₃‖ 1 with hy1 | hy1 <;>
    nlinarith [sq_nonneg ‖a₂‖, norm_nonneg a₃]

/-- Forward Hermitian Toeplitz determinant bounds on $\mathcal{S}$: for every $f \in \mathcal{S}$,
$-3 \le \mathrm{Re}\,T_{2,1}(f) \le 1$ and $-1 \le \mathrm{Re}\,T_{3,1}(f) \le 8$. -/
theorem theoremA_toeplitzDet_bounds {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (-3 : ℝ) ≤ (toeplitzDet f 2 1).re ∧ (toeplitzDet f 2 1).re ≤ 1 ∧
      (-1 : ℝ) ≤ (toeplitzDet f 3 1).re ∧ (toeplitzDet f 3 1).re ≤ 8 :=
  ⟨neg_three_le_re_toeplitzDet_two_one hf, re_toeplitzDet_two_one_le_one hf,
    neg_one_le_re_toeplitzDet_three_one hf, re_toeplitzDet_three_one_le_eight hf⟩

/-- Bound $|T^s_{2,2}(f)| \le 13$ on $\mathcal{S}$. -/
theorem norm_taylorSymmToeplitzDet_two_two_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet f 2 2‖ ≤ 13 := by
  rw [taylorSymmToeplitzDet_two_two]
  have h2 := norm_taylorCoeffZero_two_le_two hf
  have h3 := norm_taylorCoeffZero_three_le_three hf
  calc
    ‖Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3 ^ 2‖
        ≤ ‖Complex.taylorCoeffZero f 2 ^ 2‖ + ‖Complex.taylorCoeffZero f 3 ^ 2‖ := norm_sub_le _ _
    _ = ‖Complex.taylorCoeffZero f 2‖ ^ 2 + ‖Complex.taylorCoeffZero f 3‖ ^ 2 := by
        rw [norm_pow, norm_pow]
    _ ≤ 13 := by
        nlinarith [norm_nonneg (Complex.taylorCoeffZero f 2),
          norm_nonneg (Complex.taylorCoeffZero f 3)]

/-- Bound $|T^s_{2,3}(f)| \le 25$ on $\mathcal{S}$. -/
theorem norm_taylorSymmToeplitzDet_two_three_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet f 2 3‖ ≤ 25 := by
  rw [taylorSymmToeplitzDet_two_three]
  have h3 := norm_taylorCoeffZero_three_le_three hf
  have h4 := norm_taylorCoeffZero_four_le_four hf
  calc
    ‖Complex.taylorCoeffZero f 3 ^ 2 - Complex.taylorCoeffZero f 4 ^ 2‖
        ≤ ‖Complex.taylorCoeffZero f 3 ^ 2‖ + ‖Complex.taylorCoeffZero f 4 ^ 2‖ := norm_sub_le _ _
    _ = ‖Complex.taylorCoeffZero f 3‖ ^ 2 + ‖Complex.taylorCoeffZero f 4‖ ^ 2 := by
        rw [norm_pow, norm_pow]
    _ ≤ 25 := by
        nlinarith [norm_nonneg (Complex.taylorCoeffZero f 3),
          norm_nonneg (Complex.taylorCoeffZero f 4)]

/-- Bound $|T^s_{3,1}(f)| \le 24$ on $\mathcal{S}$, proved via the polynomial factorization
$1 - 2 a_2^2 + 2 a_2^2 a_3 - a_3^2 = (1 - a_3)(1 + (a_3 - a_2^2) - a_2^2)$ combined with
$|a_3| \le 3$, $|a_3 - a_2^2| \le 1$, and $|a_2| \le 2$. -/
theorem norm_taylorSymmToeplitzDet_three_one_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet f 3 1‖ ≤ 24 := by
  rw [taylorSymmToeplitzDet_three_one_of_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one]
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a₃ : ℂ := Complex.taylorCoeffZero f 3
  have hfac : 1 - 2 * a₂ ^ 2 + 2 * a₂ ^ 2 * a₃ - a₃ ^ 2 =
      (1 - a₃) * (1 + (a₃ - a₂ ^ 2) - a₂ ^ 2) := by ring
  change ‖1 - 2 * a₂ ^ 2 + 2 * a₂ ^ 2 * a₃ - a₃ ^ 2‖ ≤ 24
  rw [hfac, norm_mul]
  have h1 : ‖1 - a₃‖ ≤ 4 := by
    calc
      ‖1 - a₃‖ ≤ ‖(1 : ℂ)‖ + ‖a₃‖ := norm_sub_le _ _
      _ = 1 + ‖a₃‖ := by simp
      _ ≤ 4 := by linarith [norm_taylorCoeffZero_three_le_three hf]
  have h2 : ‖1 + (a₃ - a₂ ^ 2) - a₂ ^ 2‖ ≤ 6 := by
    have ha2 : ‖a₂‖ ≤ 2 := norm_taylorCoeffZero_two_le_two hf
    have hfs : ‖a₃ - a₂ ^ 2‖ ≤ 1 := norm_taylorCoeffZero_three_sub_sq_le_one hf
    calc
      ‖1 + (a₃ - a₂ ^ 2) - a₂ ^ 2‖ ≤ ‖1 + (a₃ - a₂ ^ 2)‖ + ‖a₂ ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖a₃ - a₂ ^ 2‖ + ‖a₂‖ ^ 2 := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_pow]
      _ = 1 + ‖a₃ - a₂ ^ 2‖ + ‖a₂‖ ^ 2 := by simp
      _ ≤ 6 := by nlinarith [norm_nonneg a₂]
  nlinarith [norm_nonneg (1 - a₃), norm_nonneg (1 + (a₃ - a₂ ^ 2) - a₂ ^ 2)]

/-- Forward symmetric Toeplitz determinant bounds on $\mathcal{S}$: for every $f \in \mathcal{S}$,
$|T^s_{2,2}(f)| \le 13$, $|T^s_{2,3}(f)| \le 25$, and $|T^s_{3,1}(f)| \le 24$. -/
theorem theoremB_symmToeplitzDet_bounds {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet f 2 2‖ ≤ 13 ∧ ‖Complex.taylorSymmToeplitzDet f 2 3‖ ≤ 25 ∧
      ‖Complex.taylorSymmToeplitzDet f 3 1‖ ≤ 24 :=
  ⟨norm_taylorSymmToeplitzDet_two_two_le hf, norm_taylorSymmToeplitzDet_two_three_le hf,
    norm_taylorSymmToeplitzDet_three_one_le hf⟩

/-! ### Part 3: Extremal functions `extremalF1` and `extremalF2`, Koebe and `id` evaluations -/

/-- The extremal univalent rational function $f_1(z) = z / (1 - z + z^2)$ attaining the lower bound
$T_{3,1}(f_1) = T_{3,1}(f_1^{-1}) = -1$. -/
noncomputable def extremalF1 (z : ℂ) : ℂ :=
  z / (1 - z + z ^ 2)

/-- Definitional formula for `extremalF1`. -/
theorem extremalF1_def : extremalF1 = fun z : ℂ ↦ z / (1 - z + z ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `extremalF1`. -/
@[simp, grind =] theorem extremalF1_apply (z : ℂ) : extremalF1 z = z / (1 - z + z ^ 2) := by
  rfl

private lemma one_sub_add_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z + z ^ 2 ≠ 0 := by
  intro h0
  have hcube : 1 + z ^ 3 = 0 := by linear_combination (1 + z) * h0
  have hnorm : ‖z‖ ^ 3 = 1 := by
    rw [← norm_pow, show z ^ 3 = -1 by linear_combination hcube, norm_neg, norm_one]
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

private lemma hasDerivAt_extremalF1 {z : ℂ} (hz : 1 - z + z ^ 2 ≠ 0) :
    HasDerivAt extremalF1 ((1 - z ^ 2) / (1 - z + z ^ 2) ^ 2) z := by
  rw [extremalF1_def]
  have hd_num : HasDerivAt (fun w : ℂ ↦ w) 1 z := hasDerivAt_id z
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w + w ^ 2) (-1 + 2 * z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
    simpa using h1.fun_add h2
  exact (hd_num.div hd_den hz).congr_deriv (by ring)

/-- The function `extremalF1` ($z \mapsto z / (1 - z + z^2)$) belongs to $\mathcal{S}$. -/
theorem isSchlicht_extremalF1 : Complex.IsSchlicht extremalF1 := by
  refine Complex.isSchlicht_iff.mpr ⟨fun z hz ↦
    (hasDerivAt_extremalF1 (one_sub_add_sq_ne_zero hz)).differentiableAt.differentiableWithinAt,
    ?_, by simp, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have hd₁ := one_sub_add_sq_ne_zero hz₁
    have hd₂ := one_sub_add_sq_ne_zero hz₂
    simp only [extremalF1_apply] at heq
    rw [div_eq_div_iff hd₁ hd₂] at heq
    have hfac : (z₁ - z₂) * (1 - z₁ * z₂) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hn : ‖z₁ * z₂‖ = 1 := by rw [(sub_eq_zero.mp hprod).symm, norm_one]
      rw [norm_mul] at hn
      nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂,
        norm_nonneg z₁, norm_nonneg z₂]
  · simpa using (hasDerivAt_extremalF1 (one_sub_add_sq_ne_zero (mem_ball_self one_pos))).deriv

private lemma extremalF1_taylor_two_three_four :
    Complex.taylorCoeffZero extremalF1 2 = 1 ∧
      Complex.taylorCoeffZero extremalF1 3 = 0 ∧
      Complex.taylorCoeffZero extremalF1 4 = -1 := by
  let f := extremalF1
  have hf : Complex.IsSchlicht f := isSchlicht_extremalF1
  obtain ⟨R, hR_cont, hf_rem5⟩ :=
    exists_taylor_rem_of_differentiableOn hf.differentiableOn (by decide : 1 ≤ 5)
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a₃ : ℂ := Complex.taylorCoeffZero f 3
  let a₄ : ℂ := Complex.taylorCoeffZero f 4
  have hf_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + z ^ 5 * R z := by
    intro z hz
    have hfz := hf_rem5 z hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Complex.taylorCoeffZero_zero,
      hf.map_zero, Complex.taylorCoeffZero_one, hf.deriv_zero] at hfz
    dsimp [a₂, a₃, a₄]
    linear_combination hfz
  let H : ℂ → ℂ := fun z ↦ a₃ - a₄ + a₄ * z + (1 - z + z ^ 2) * R z
  have hH_cont : ContinuousAt H 0 := by
    dsimp [H]
    fun_prop
  have hid : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (a₂ - 1) * z ^ 2 + (a₃ - a₂ + 1) * z ^ 3 + (a₄ - a₃ + a₂) * z ^ 4 + z ^ 5 * H z = 0 := by
    intro z hz
    have hden := one_sub_add_sq_ne_zero hz
    have hmul : (1 - z + z ^ 2) * f z - z = 0 := by
      dsimp [f]
      rw [extremalF1_apply, mul_div_cancel₀ _ hden, sub_self]
    rw [hf_exp z hz] at hmul
    dsimp [H]
    linear_combination hmul
  have hmem_ne : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)
  have hc2 : a₂ - 1 = 0 := by
    let K₂ : ℂ → ℂ := fun z ↦ (a₃ - a₂ + 1) + (a₄ - a₃ + a₂) * z + z ^ 2 * H z
    have hK₂_cont : ContinuousAt K₂ 0 := by
      dsimp [K₂]
      fun_prop
    refine eq_zero_of_add_mul_nhdsNE_zero hK₂_cont ?_
    filter_upwards [hmem_ne, self_mem_nhdsWithin] with z hz hz_ne
    have hp : z ^ 2 * ((a₂ - 1) + z * K₂ z) = 0 := by
      dsimp [K₂]
      linear_combination hid z hz
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 2 hz_ne)
  have ha2 : a₂ = 1 := sub_eq_zero.mp hc2
  have hc3 : a₃ - a₂ + 1 = 0 := by
    let K₃ : ℂ → ℂ := fun z ↦ (a₄ - a₃ + a₂) + z * H z
    have hK₃_cont : ContinuousAt K₃ 0 := by
      dsimp [K₃]
      fun_prop
    refine eq_zero_of_add_mul_nhdsNE_zero hK₃_cont ?_
    filter_upwards [hmem_ne, self_mem_nhdsWithin] with z hz hz_ne
    have hz_id := hid z hz
    rw [hc2, zero_mul, zero_add] at hz_id
    have hp : z ^ 3 * ((a₃ - a₂ + 1) + z * K₃ z) = 0 := by
      dsimp [K₃]
      linear_combination hz_id
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 3 hz_ne)
  have ha3 : a₃ = 0 := by linear_combination hc3 + ha2
  have hc4 : a₄ - a₃ + a₂ = 0 := by
    refine eq_zero_of_add_mul_nhdsNE_zero hH_cont ?_
    filter_upwards [hmem_ne, self_mem_nhdsWithin] with z hz hz_ne
    have hz_id := hid z hz
    rw [hc2, hc3, zero_mul, zero_add, zero_mul, zero_add] at hz_id
    have hp : z ^ 4 * ((a₄ - a₃ + a₂) + z * H z) = 0 := by
      linear_combination hz_id
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero 4 hz_ne)
  have ha4 : a₄ = -1 := by linear_combination hc4 + ha3 - ha2
  exact ⟨ha2, ha3, ha4⟩

/-- Second Taylor coefficient $a_2 = 1$ of `extremalF1`. -/
theorem taylorCoeffZero_extremalF1_two : Complex.taylorCoeffZero extremalF1 2 = 1 :=
  extremalF1_taylor_two_three_four.1

/-- Third Taylor coefficient $a_3 = 0$ of `extremalF1`. -/
theorem taylorCoeffZero_extremalF1_three : Complex.taylorCoeffZero extremalF1 3 = 0 :=
  extremalF1_taylor_two_three_four.2.1

/-- Fourth Taylor coefficient $a_4 = -1$ of `extremalF1`. -/
theorem taylorCoeffZero_extremalF1_four : Complex.taylorCoeffZero extremalF1 4 = -1 :=
  extremalF1_taylor_two_three_four.2.2

/-- Second inverse Taylor coefficient $A_2 = -1$ of
`Function.invFunOn extremalF1 (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalF1_two :
    Complex.taylorCoeffZero (Function.invFunOn extremalF1 (Metric.ball 0 1)) 2 = -1 := by
  rw [taylorCoeffZero_invFunOn_two isSchlicht_extremalF1, taylorCoeffZero_extremalF1_two]

/-- Third inverse Taylor coefficient $A_3 = 2$ of
`Function.invFunOn extremalF1 (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalF1_three :
    Complex.taylorCoeffZero (Function.invFunOn extremalF1 (Metric.ball 0 1)) 3 = 2 := by
  rw [taylorCoeffZero_invFunOn_three isSchlicht_extremalF1, taylorCoeffZero_extremalF1_two,
    taylorCoeffZero_extremalF1_three]
  norm_num

/-- Fourth inverse Taylor coefficient $A_4 = -4$ of
`Function.invFunOn extremalF1 (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalF1_four :
    Complex.taylorCoeffZero (Function.invFunOn extremalF1 (Metric.ball 0 1)) 4 = -4 := by
  rw [taylorCoeffZero_invFunOn_four isSchlicht_extremalF1, taylorCoeffZero_extremalF1_two,
    taylorCoeffZero_extremalF1_three, taylorCoeffZero_extremalF1_four]
  norm_num

/-- The extremal rotated Koebe function $f_2(z) = z / (1 - i z)^2$ attaining equality in all three
symmetric Toeplitz determinant bounds both on $\mathcal{S}$ and for inverse functions. -/
noncomputable def extremalF2 (z : ℂ) : ℂ :=
  z / (1 - I * z) ^ 2

/-- Definitional formula for `extremalF2`. -/
theorem extremalF2_def : extremalF2 = fun z : ℂ ↦ z / (1 - I * z) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `extremalF2`. -/
@[simp, grind =] theorem extremalF2_apply (z : ℂ) : extremalF2 z = z / (1 - I * z) ^ 2 := by
  rfl

/-- Identification of `extremalF2` with the rotated Koebe function at angle $\pi / 2$. -/
theorem extremalF2_eq_rotatedKoebeFun :
    extremalF2 = Complex.rotatedKoebeFun (Real.pi / 2) := by
  ext z
  rw [extremalF2_apply, Complex.rotatedKoebeFun_apply, ofReal_div, ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

/-- The function `extremalF2` ($z \mapsto z / (1 - i z)^2$) belongs to $\mathcal{S}$. -/
theorem isSchlicht_extremalF2 : Complex.IsSchlicht extremalF2 := by
  rw [extremalF2_eq_rotatedKoebeFun]
  exact Complex.isSchlicht_rotatedKoebeFun (Real.pi / 2)

/-- Second Taylor coefficient $a_2 = 2 i$ of `extremalF2`. -/
theorem taylorCoeffZero_extremalF2_two : Complex.taylorCoeffZero extremalF2 2 = 2 * I := by
  rw [extremalF2_eq_rotatedKoebeFun, taylorCoeffZero_rotatedKoebeFun]
  simp [ofReal_div, Complex.exp_pi_div_two_mul_I]

/-- Third Taylor coefficient $a_3 = -3$ of `extremalF2`. -/
theorem taylorCoeffZero_extremalF2_three : Complex.taylorCoeffZero extremalF2 3 = -3 := by
  rw [extremalF2_eq_rotatedKoebeFun, taylorCoeffZero_rotatedKoebeFun]
  simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, show (3 - 1 : ℕ) = 2 by decide]
  have hexp : Complex.exp (((2 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * I) = -1 := by
    have h1 : (((2 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast
      ring
    rw [h1, Complex.exp_pi_mul_I]
  rw [hexp]
  norm_num

/-- Fourth Taylor coefficient $a_4 = -4 i$ of `extremalF2`. -/
theorem taylorCoeffZero_extremalF2_four : Complex.taylorCoeffZero extremalF2 4 = -4 * I := by
  rw [extremalF2_eq_rotatedKoebeFun, taylorCoeffZero_rotatedKoebeFun]
  simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, show (4 - 1 : ℕ) = 3 by decide]
  have hexp : Complex.exp (((3 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
    have hsplit : (((3 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * I) =
        (Real.pi : ℂ) * I + (Real.pi : ℂ) / 2 * I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  rw [hexp]
  ring

/-- Second inverse Taylor coefficient $A_2 = -2 i$ of
`Function.invFunOn extremalF2 (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalF2_two :
    Complex.taylorCoeffZero (Function.invFunOn extremalF2 (Metric.ball 0 1)) 2 = -2 * I := by
  rw [taylorCoeffZero_invFunOn_two isSchlicht_extremalF2, taylorCoeffZero_extremalF2_two]
  ring

/-- Third inverse Taylor coefficient $A_3 = -5$ of
`Function.invFunOn extremalF2 (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalF2_three :
    Complex.taylorCoeffZero (Function.invFunOn extremalF2 (Metric.ball 0 1)) 3 = -5 := by
  rw [taylorCoeffZero_invFunOn_three isSchlicht_extremalF2, taylorCoeffZero_extremalF2_two,
    taylorCoeffZero_extremalF2_three]
  calc
    -(-3 : ℂ) + 2 * (2 * I) ^ 2 = 3 + 8 * I ^ 2 := by ring
    _ = -5 := by rw [Complex.I_sq]; norm_num

/-- Fourth inverse Taylor coefficient $A_4 = 14 i$ of
`Function.invFunOn extremalF2 (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_extremalF2_four :
    Complex.taylorCoeffZero (Function.invFunOn extremalF2 (Metric.ball 0 1)) 4 = 14 * I := by
  rw [taylorCoeffZero_invFunOn_four isSchlicht_extremalF2, taylorCoeffZero_extremalF2_two,
    taylorCoeffZero_extremalF2_three, taylorCoeffZero_extremalF2_four]
  calc
    -(-4 * I) + 5 * (2 * I) * (-3) - 5 * (2 * I) ^ 3
        = (-26 - 40 * I ^ 2) * I := by ring
    _ = 14 * I := by rw [Complex.I_sq]; ring

/-- Second inverse Taylor coefficient $A_2 = -2$ of
`Function.invFunOn Complex.koebeFun (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_koebeFun_two :
    Complex.taylorCoeffZero (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 2 = -2 := by
  rw [taylorCoeffZero_invFunOn_two Complex.isSchlicht_koebeFun, taylorCoeffZero_koebeFun]
  norm_num

/-- Third inverse Taylor coefficient $A_3 = 5$ of
`Function.invFunOn Complex.koebeFun (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_koebeFun_three :
    Complex.taylorCoeffZero (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 3 = 5 := by
  rw [taylorCoeffZero_invFunOn_three Complex.isSchlicht_koebeFun, taylorCoeffZero_koebeFun,
    taylorCoeffZero_koebeFun]
  norm_num

/-- Fourth inverse Taylor coefficient $A_4 = -14$ of
`Function.invFunOn Complex.koebeFun (Metric.ball 0 1)`. -/
theorem taylorCoeffZero_invFunOn_koebeFun_four :
    Complex.taylorCoeffZero (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 4 = -14 := by
  rw [taylorCoeffZero_invFunOn_four Complex.isSchlicht_koebeFun, taylorCoeffZero_koebeFun,
    taylorCoeffZero_koebeFun, taylorCoeffZero_koebeFun]
  norm_num

/-- Sharpness of the upper bound $T_{2,1}(f) \le 1$ at the identity map $f = \mathrm{id}$. -/
theorem toeplitzDet_two_one_id : toeplitzDet id 2 1 = 1 := by
  rw [toeplitzDet_two_one Complex.isNormalizedAnalytic_id.taylorCoeffZero_eq_one]
  have ha2 : Complex.taylorCoeffZero (id : ℂ → ℂ) 2 = 0 := by
    rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    simp [hd]
  simp [ha2]

/-- Sharpness of the lower bound $T_{2,1}(f) \ge -3$ at the Koebe function (`T_{2,1}(k) = -3`). -/
theorem toeplitzDet_two_one_koebeFun : toeplitzDet Complex.koebeFun 2 1 = -3 := by
  rw [toeplitzDet_two_one Complex.isSchlicht_koebeFun.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_koebeFun]
  norm_num

/-- Sharpness of the upper bound $T_{3,1}(f) \le 8$ at the Koebe function (`T_{3,1}(k) = 8`). -/
theorem toeplitzDet_three_one_koebeFun : toeplitzDet Complex.koebeFun 3 1 = 8 := by
  rw [toeplitzDet_three_one Complex.isSchlicht_koebeFun.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_koebeFun, taylorCoeffZero_koebeFun]
  norm_num

/-- Sharpness of the lower bound $T_{3,1}(f) \ge -1$ at `extremalF1` (`T_{3,1}(f_1) = -1`). -/
theorem toeplitzDet_three_one_extremalF1 : toeplitzDet extremalF1 3 1 = -1 := by
  rw [toeplitzDet_three_one isSchlicht_extremalF1.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_extremalF1_two, taylorCoeffZero_extremalF1_three]
  norm_num

/-- Sharpness of $|T^s_{2,2}(f)| \le 13$ at `extremalF2`. -/
theorem norm_taylorSymmToeplitzDet_two_two_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet extremalF2 2 2‖ = 13 := by
  rw [taylorSymmToeplitzDet_two_two, taylorCoeffZero_extremalF2_two,
    taylorCoeffZero_extremalF2_three]
  have hval : (2 * I) ^ 2 - (-3 : ℂ) ^ 2 = -13 := by
    calc
      (2 * I) ^ 2 - (-3 : ℂ) ^ 2 = 4 * I ^ 2 - 9 := by ring
      _ = -13 := by rw [Complex.I_sq]; norm_num
  rw [hval]
  norm_num

/-- Sharpness of $|T^s_{2,3}(f)| \le 25$ at `extremalF2`. -/
theorem norm_taylorSymmToeplitzDet_two_three_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet extremalF2 2 3‖ = 25 := by
  rw [taylorSymmToeplitzDet_two_three, taylorCoeffZero_extremalF2_three,
    taylorCoeffZero_extremalF2_four]
  have hval : (-3 : ℂ) ^ 2 - (-4 * I) ^ 2 = 25 := by
    calc
      (-3 : ℂ) ^ 2 - (-4 * I) ^ 2 = 9 - 16 * I ^ 2 := by ring
      _ = 25 := by rw [Complex.I_sq]; norm_num
  rw [hval]
  norm_num

/-- Sharpness of $|T^s_{3,1}(f)| \le 24$ at `extremalF2`. -/
theorem norm_taylorSymmToeplitzDet_three_one_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet extremalF2 3 1‖ = 24 := by
  rw [taylorSymmToeplitzDet_three_one_of_one
    isSchlicht_extremalF2.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_extremalF2_two, taylorCoeffZero_extremalF2_three]
  have hval : 1 - 2 * (2 * I) ^ 2 + 2 * (2 * I) ^ 2 * (-3 : ℂ) - (-3 : ℂ) ^ 2 = 24 := by
    calc
      1 - 2 * (2 * I) ^ 2 + 2 * (2 * I) ^ 2 * (-3 : ℂ) - (-3 : ℂ) ^ 2
          = -8 - 32 * I ^ 2 := by ring
      _ = 24 := by rw [Complex.I_sq]; norm_num
  rw [hval]
  norm_num

/-! ### Part 4: Section 2 — Inverse Hermitian Toeplitz invariance and sharp bounds -/

/-- For every $f \in \mathcal{S}$ and $q \in \mathbb{N}$, the inverse Hermitian Toeplitz determinant
$T_{q,1}(f^{-1})$ has zero imaginary part. -/
theorem im_toeplitzDet_one_invFunOn (q : ℕ) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) q 1).im = 0 :=
  im_toeplitzDet_one_eq_zero q (taylorCoeffZero_invFunOn_one hf)

/-- For every $f \in \mathcal{S}$ and $q \in \mathbb{N}$, $T_{q,1}(f^{-1})$ equals the real cast of
its real part. -/
theorem toeplitzDet_one_invFunOn_eq_ofReal_re (q : ℕ) {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) q 1 =
      ((toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) q 1).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [im_toeplitzDet_one_invFunOn q hf]

/-- Invariance of the second Hermitian Toeplitz determinant under inversion on $\mathcal{S}$:
$T_{2,1}(f^{-1}) = T_{2,1}(f)$, proved under standard Lean axioms. -/
theorem toeplitzDet_two_one_invFunOn {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 1 = toeplitzDet f 2 1 := by
  rw [toeplitzDet_two_one (taylorCoeffZero_invFunOn_one hf),
    toeplitzDet_two_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_invFunOn_two hf, norm_neg]

/-- Invariance of the third Hermitian Toeplitz determinant under inversion on $\mathcal{S}$:
$T_{3,1}(f^{-1}) = T_{3,1}(f)$, proved under standard Lean axioms. -/
theorem toeplitzDet_three_one_invFunOn {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1 = toeplitzDet f 3 1 := by
  rw [toeplitzDet_three_one (taylorCoeffZero_invFunOn_one hf),
    toeplitzDet_three_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_invFunOn_two hf, taylorCoeffZero_invFunOn_three hf, norm_neg, neg_sq]
  congr 1
  let u : ℂ := Complex.taylorCoeffZero f 2 ^ 2
  let v : ℂ := Complex.taylorCoeffZero f 3
  have h2u_re : (2 * u).re = 2 * u.re := by simp [two_mul]
  have h2u_im : (2 * u).im = 2 * u.im := by simp [two_mul]
  have hv_norm : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdiff_norm : ‖-v + 2 * u‖ ^ 2 = (-v.re + 2 * u.re) ^ 2 + (-v.im + 2 * u.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.neg_re, h2u_re,
      Complex.add_im, Complex.neg_im, h2u_im]
    ring
  have hre1 : (u * starRingEnd ℂ (-v + 2 * u)).re =
      u.re * (-v.re + 2 * u.re) + u.im * (-v.im + 2 * u.im) := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.neg_re, h2u_re,
      Complex.add_im, Complex.neg_im, h2u_im]
    ring
  have hre2 : (u * starRingEnd ℂ v).re = u.re * v.re + u.im * v.im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  change 2 * (u * starRingEnd ℂ (-v + 2 * u)).re - 2 * ‖Complex.taylorCoeffZero f 2‖ ^ 2 -
      ‖-v + 2 * u‖ ^ 2 + 1 =
    2 * (u * starRingEnd ℂ v).re - 2 * ‖Complex.taylorCoeffZero f 2‖ ^ 2 - ‖v‖ ^ 2 + 1
  rw [hre1, hdiff_norm, hre2, hv_norm]
  ring

/-- Combined inverse Hermitian Toeplitz invariance on $\mathcal{S}$:
$T_{2,1}(f^{-1}) = T_{2,1}(f)$ and $T_{3,1}(f^{-1}) = T_{3,1}(f)$, proved under standard Lean
axioms. -/
theorem theorem1_toeplitzDet_invFunOn {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 1 = toeplitzDet f 2 1 ∧
      toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1 = toeplitzDet f 3 1 :=
  ⟨toeplitzDet_two_one_invFunOn hf, toeplitzDet_three_one_invFunOn hf⟩

/-- Evaluation $T_{2,1}(k^{-1}) = -3$ for the inverse of the Koebe function. -/
theorem toeplitzDet_two_one_invFunOn_koebeFun :
    toeplitzDet (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 2 1 = -3 := by
  rw [toeplitzDet_two_one_invFunOn Complex.isSchlicht_koebeFun, toeplitzDet_two_one_koebeFun]

/-- Evaluation $T_{3,1}(k^{-1}) = 8$ for the inverse of the Koebe function. -/
theorem toeplitzDet_three_one_invFunOn_koebeFun :
    toeplitzDet (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 3 1 = 8 := by
  rw [toeplitzDet_three_one_invFunOn Complex.isSchlicht_koebeFun, toeplitzDet_three_one_koebeFun]

/-- Counterexample on $\mathcal{S}$ to the typographical equation $T_{3,1}(f^{-1}) = T_{2,1}(f)$:
the Koebe function $k \in \mathcal{S}$ satisfies $T_{3,1}(k^{-1}) = 8 \neq -3 = T_{2,1}(k)$. -/
theorem koebeFun_toeplitzDet_three_one_invFunOn_ne_two_one :
    Complex.IsSchlicht Complex.koebeFun ∧
      toeplitzDet (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 3 1 ≠
        toeplitzDet Complex.koebeFun 2 1 := by
  refine ⟨Complex.isSchlicht_koebeFun, ?_⟩
  rw [toeplitzDet_three_one_invFunOn_koebeFun, toeplitzDet_two_one_koebeFun]
  norm_num

/-- Sharp Hermitian Toeplitz determinant bounds for inverse functions on $\mathcal{S}$: for every
$f \in \mathcal{S}$, $-3 \le \mathrm{Re}\,T_{2,1}(f^{-1}) \le 1$ and
$-1 \le \mathrm{Re}\,T_{3,1}(f^{-1}) \le 8$. -/
theorem corollary1_toeplitzDet_invFunOn_bounds {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    (-3 : ℝ) ≤ (toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 1).re ∧
      (toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 1).re ≤ 1 ∧
      (-1 : ℝ) ≤ (toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1).re ∧
      (toeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1).re ≤ 8 := by
  rw [toeplitzDet_two_one_invFunOn hf, toeplitzDet_three_one_invFunOn hf]
  exact theoremA_toeplitzDet_bounds hf

/-- Sharpness of $\mathrm{Re}\,T_{2,1}(f^{-1}) \le 1$ at $f = \mathrm{id}$
($T_{2,1}(\mathrm{id}^{-1}) = 1$). -/
theorem toeplitzDet_two_one_invFunOn_id :
    toeplitzDet (Function.invFunOn (id : ℂ → ℂ) (Metric.ball 0 1)) 2 1 = 1 := by
  rw [toeplitzDet_two_one_invFunOn Complex.isSchlicht_id, toeplitzDet_two_one_id]

/-- Evaluation $T_{2,1}(f_1^{-1}) = 0$ at `extremalF1` ($f_1(z) = z / (1 - z + z^2)$). -/
theorem toeplitzDet_two_one_invFunOn_extremalF1 :
    toeplitzDet (Function.invFunOn extremalF1 (Metric.ball 0 1)) 2 1 = 0 := by
  rw [toeplitzDet_two_one (taylorCoeffZero_invFunOn_one isSchlicht_extremalF1),
    taylorCoeffZero_invFunOn_extremalF1_two]
  norm_num

/-- Neither $k$ nor $f_1$ attains the upper bound $T_{2,1}(f^{-1}) = 1$
($T_{2,1}(k^{-1}) = -3 \neq 1$ and $T_{2,1}(f_1^{-1}) = 0 \neq 1$). -/
theorem corollary1_named_extremals_ne_one :
    Complex.IsSchlicht Complex.koebeFun ∧ Complex.IsSchlicht extremalF1 ∧
      toeplitzDet (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 2 1 ≠ 1 ∧
      toeplitzDet (Function.invFunOn extremalF1 (Metric.ball 0 1)) 2 1 ≠ 1 := by
  refine ⟨Complex.isSchlicht_koebeFun, isSchlicht_extremalF1, ?_, ?_⟩
  · rw [toeplitzDet_two_one_invFunOn_koebeFun]; norm_num
  · rw [toeplitzDet_two_one_invFunOn_extremalF1]; norm_num

/-- Sharpness of $\mathrm{Re}\,T_{3,1}(f^{-1}) \ge -1$ at `extremalF1`
($T_{3,1}(f_1^{-1}) = -1$). -/
theorem toeplitzDet_three_one_invFunOn_extremalF1 :
    toeplitzDet (Function.invFunOn extremalF1 (Metric.ball 0 1)) 3 1 = -1 := by
  rw [toeplitzDet_three_one_invFunOn isSchlicht_extremalF1, toeplitzDet_three_one_extremalF1]

/-! ### Part 5: Section 3 — Inverse coefficient bounds and symmetric Toeplitz bounds -/

/-- Sharp bound $|A_2| \le 2$ for the second inverse Taylor coefficient of $f \in \mathcal{S}$,
proved under standard Lean axioms. -/
theorem norm_taylorCoeffZero_invFunOn_two_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 2‖ ≤ 2 := by
  rw [taylorCoeffZero_invFunOn_two hf, norm_neg]
  exact norm_taylorCoeffZero_two_le_two hf

/-- Sharp bound $|A_3| \le 5$ for the third inverse Taylor coefficient of $f \in \mathcal{S}$,
proved under standard Lean axioms from $|a_2| \le 2$ and $|a_3 - a_2^2| \le 1$. -/
theorem norm_taylorCoeffZero_invFunOn_three_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 3‖ ≤ 5 := by
  rw [taylorCoeffZero_invFunOn_three hf]
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a₃ : ℂ := Complex.taylorCoeffZero f 3
  have hsplit : -a₃ + 2 * a₂ ^ 2 = a₂ ^ 2 - (a₃ - a₂ ^ 2) := by ring
  change ‖-a₃ + 2 * a₂ ^ 2‖ ≤ 5
  rw [hsplit]
  have ha2 : ‖a₂‖ ≤ 2 := norm_taylorCoeffZero_two_le_two hf
  have hfs : ‖a₃ - a₂ ^ 2‖ ≤ 1 := norm_taylorCoeffZero_three_sub_sq_le_one hf
  calc
    ‖a₂ ^ 2 - (a₃ - a₂ ^ 2)‖ ≤ ‖a₂ ^ 2‖ + ‖a₃ - a₂ ^ 2‖ := norm_sub_le _ _
    _ = ‖a₂‖ ^ 2 + ‖a₃ - a₂ ^ 2‖ := by rw [norm_pow]
    _ ≤ 5 := by nlinarith [norm_nonneg a₂]

/-- Sharp bound $|A_4| \le 14$ for the fourth inverse Taylor coefficient of $f \in \mathcal{S}$
via $A_4 = -a_4 + 5 a_2 (a_3 - a_2^2)$. -/
theorem norm_taylorCoeffZero_invFunOn_four_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) 4‖ ≤ 14 := by
  rw [taylorCoeffZero_invFunOn_four hf]
  let a₂ : ℂ := Complex.taylorCoeffZero f 2
  let a₃ : ℂ := Complex.taylorCoeffZero f 3
  let a₄ : ℂ := Complex.taylorCoeffZero f 4
  have hsplit : -a₄ + 5 * a₂ * a₃ - 5 * a₂ ^ 3 = -a₄ + 5 * a₂ * (a₃ - a₂ ^ 2) := by ring
  change ‖-a₄ + 5 * a₂ * a₃ - 5 * a₂ ^ 3‖ ≤ 14
  rw [hsplit]
  have ha2 : ‖a₂‖ ≤ 2 := norm_taylorCoeffZero_two_le_two hf
  have ha4 : ‖a₄‖ ≤ 4 := norm_taylorCoeffZero_four_le_four hf
  have hfs : ‖a₃ - a₂ ^ 2‖ ≤ 1 := norm_taylorCoeffZero_three_sub_sq_le_one hf
  calc
    ‖-a₄ + 5 * a₂ * (a₃ - a₂ ^ 2)‖ ≤ ‖-a₄‖ + ‖5 * a₂ * (a₃ - a₂ ^ 2)‖ := norm_add_le _ _
    _ = ‖a₄‖ + 5 * ‖a₂‖ * ‖a₃ - a₂ ^ 2‖ := by
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]
    _ ≤ 14 := by nlinarith [norm_nonneg a₂, norm_nonneg (a₃ - a₂ ^ 2)]

/-- Sharpness of $|A_2| \le 2$ on the inverse of the Koebe function. -/
theorem norm_taylorCoeffZero_invFunOn_koebeFun_two :
    ‖Complex.taylorCoeffZero (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 2‖ = 2 := by
  rw [taylorCoeffZero_invFunOn_koebeFun_two]
  norm_num

/-- Sharpness of $|A_3| \le 5$ on the inverse of the Koebe function. -/
theorem norm_taylorCoeffZero_invFunOn_koebeFun_three :
    ‖Complex.taylorCoeffZero (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 3‖ = 5 := by
  rw [taylorCoeffZero_invFunOn_koebeFun_three]
  norm_num

/-- Sharpness of $|A_4| \le 14$ on the inverse of the Koebe function. -/
theorem norm_taylorCoeffZero_invFunOn_koebeFun_four :
    ‖Complex.taylorCoeffZero (Function.invFunOn Complex.koebeFun (Metric.ball 0 1)) 4‖ = 14 := by
  rw [taylorCoeffZero_invFunOn_koebeFun_four]
  norm_num

/-- Invariance of the third symmetric Toeplitz determinant under inversion on $\mathcal{S}$:
$T^s_{3,1}(f^{-1}) = T^s_{3,1}(f)$, proved under standard Lean axioms. -/
theorem taylorSymmToeplitzDet_three_one_invFunOn {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1 =
      Complex.taylorSymmToeplitzDet f 3 1 := by
  rw [taylorSymmToeplitzDet_three_one_of_one (taylorCoeffZero_invFunOn_one hf),
    taylorSymmToeplitzDet_three_one_of_one hf.isNormalizedAnalytic.taylorCoeffZero_eq_one,
    taylorCoeffZero_invFunOn_two hf, taylorCoeffZero_invFunOn_three hf]
  ring

/-- Sharp bound $|T^s_{2,2}(f^{-1})| \le 29$ for $f \in \mathcal{S}$, proved under standard Lean
axioms. -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 29 := by
  let g := Function.invFunOn f (Metric.ball 0 1)
  change ‖Complex.taylorSymmToeplitzDet g 2 2‖ ≤ 29
  rw [taylorSymmToeplitzDet_two_two]
  have h2 : ‖Complex.taylorCoeffZero g 2‖ ≤ 2 := norm_taylorCoeffZero_invFunOn_two_le hf
  have h3 : ‖Complex.taylorCoeffZero g 3‖ ≤ 5 := norm_taylorCoeffZero_invFunOn_three_le hf
  calc
    ‖Complex.taylorCoeffZero g 2 ^ 2 - Complex.taylorCoeffZero g 3 ^ 2‖
        ≤ ‖Complex.taylorCoeffZero g 2 ^ 2‖ + ‖Complex.taylorCoeffZero g 3 ^ 2‖ :=
          norm_sub_le _ _
    _ = ‖Complex.taylorCoeffZero g 2‖ ^ 2 + ‖Complex.taylorCoeffZero g 3‖ ^ 2 := by
        rw [norm_pow, norm_pow]
    _ ≤ 29 := by
        nlinarith [norm_nonneg (Complex.taylorCoeffZero g 2),
          norm_nonneg (Complex.taylorCoeffZero g 3)]

/-- Sharp bound $|T^s_{2,3}(f^{-1})| \le 221$ for $f \in \mathcal{S}$. -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 221 := by
  let g := Function.invFunOn f (Metric.ball 0 1)
  change ‖Complex.taylorSymmToeplitzDet g 2 3‖ ≤ 221
  rw [taylorSymmToeplitzDet_two_three]
  have h3 : ‖Complex.taylorCoeffZero g 3‖ ≤ 5 := norm_taylorCoeffZero_invFunOn_three_le hf
  have h4 : ‖Complex.taylorCoeffZero g 4‖ ≤ 14 := norm_taylorCoeffZero_invFunOn_four_le hf
  calc
    ‖Complex.taylorCoeffZero g 3 ^ 2 - Complex.taylorCoeffZero g 4 ^ 2‖
        ≤ ‖Complex.taylorCoeffZero g 3 ^ 2‖ + ‖Complex.taylorCoeffZero g 4 ^ 2‖ :=
          norm_sub_le _ _
    _ = ‖Complex.taylorCoeffZero g 3‖ ^ 2 + ‖Complex.taylorCoeffZero g 4‖ ^ 2 := by
        rw [norm_pow, norm_pow]
    _ ≤ 221 := by
        nlinarith [norm_nonneg (Complex.taylorCoeffZero g 3),
          norm_nonneg (Complex.taylorCoeffZero g 4)]

/-- Sharp bound $|T^s_{3,1}(f^{-1})| \le 24$ for $f \in \mathcal{S}$. -/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_le {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 24 := by
  rw [taylorSymmToeplitzDet_three_one_invFunOn hf]
  exact norm_taylorSymmToeplitzDet_three_one_le hf

/-- Sharp symmetric Toeplitz determinant bounds for inverse functions on $\mathcal{S}$: for every
$f \in \mathcal{S}$, $|T^s_{2,2}(f^{-1})| \le 29$, $|T^s_{2,3}(f^{-1})| \le 221$, and
$|T^s_{3,1}(f^{-1})| \le 24$. -/
theorem theorem2_symmToeplitzDet_invFunOn_bounds {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 2‖ ≤ 29 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 2 3‖ ≤ 221 ∧
      ‖Complex.taylorSymmToeplitzDet (Function.invFunOn f (Metric.ball 0 1)) 3 1‖ ≤ 24 :=
  ⟨norm_taylorSymmToeplitzDet_two_two_invFunOn_le hf,
    norm_taylorSymmToeplitzDet_two_three_invFunOn_le hf,
    norm_taylorSymmToeplitzDet_three_one_invFunOn_le hf⟩

/-- Sharpness of $|T^s_{2,2}(f^{-1})| \le 29$ at `extremalF2` ($f_2(z) = z / (1 - i z)^2$). -/
theorem norm_taylorSymmToeplitzDet_two_two_invFunOn_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn extremalF2 (Metric.ball 0 1)) 2 2‖ = 29 := by
  rw [taylorSymmToeplitzDet_two_two, taylorCoeffZero_invFunOn_extremalF2_two,
    taylorCoeffZero_invFunOn_extremalF2_three]
  have hval : (-2 * I) ^ 2 - (-5 : ℂ) ^ 2 = -29 := by
    calc
      (-2 * I) ^ 2 - (-5 : ℂ) ^ 2 = 4 * I ^ 2 - 25 := by ring
      _ = -29 := by rw [Complex.I_sq]; norm_num
  rw [hval]
  norm_num

/-- Sharpness of $|T^s_{2,3}(f^{-1})| \le 221$ at `extremalF2` ($f_2(z) = z / (1 - i z)^2$). -/
theorem norm_taylorSymmToeplitzDet_two_three_invFunOn_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn extremalF2 (Metric.ball 0 1)) 2 3‖ = 221 := by
  rw [taylorSymmToeplitzDet_two_three, taylorCoeffZero_invFunOn_extremalF2_three,
    taylorCoeffZero_invFunOn_extremalF2_four]
  have hval : (-5 : ℂ) ^ 2 - (14 * I) ^ 2 = 221 := by
    calc
      (-5 : ℂ) ^ 2 - (14 * I) ^ 2 = 25 - 196 * I ^ 2 := by ring
      _ = 221 := by rw [Complex.I_sq]; norm_num
  rw [hval]
  norm_num

/-- Sharpness of $|T^s_{3,1}(f^{-1})| \le 24$ at `extremalF2` ($f_2(z) = z / (1 - i z)^2$). -/
theorem norm_taylorSymmToeplitzDet_three_one_invFunOn_extremalF2 :
    ‖Complex.taylorSymmToeplitzDet (Function.invFunOn extremalF2 (Metric.ball 0 1)) 3 1‖ = 24 := by
  rw [taylorSymmToeplitzDet_three_one_invFunOn isSchlicht_extremalF2]
  exact norm_taylorSymmToeplitzDet_three_one_extremalF2

end Papers.arxiv_2512_21007
