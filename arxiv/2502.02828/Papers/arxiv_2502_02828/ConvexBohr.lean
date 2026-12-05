module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanqing Hou, Qihan Wang, Boyong Long,
   "Several generalized Bohr-type inequalities with two parameters", arXiv:2502.02828,
   https://arxiv.org/abs/2502.02828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02828.Lemmas

import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex-Combination Two-Parameter Bohr-Type Inequalities

This module formalizes under standard Lean axioms Theorems 3.3 and 3.4 of Wanqing Hou,
Qihan Wang, and Boyong Long, *Several generalized Bohr-type inequalities with two parameters*
(`arXiv:2502.02828`), establishing:

1. The convex-combination Bohr inequality on the open unit disk $\mathbb{D} = B(0, 1)$ for
   $t \in (0, 1)$ and $p \in (0, 1]$,
   $$t |f(z)|^p + (1 - t) \sum_{k=0}^{\infty} |a_k| |z|^k \le 1 \qquad (|z| \le R_{t,p}),$$
   together with positivity, unit-interval containment, root and sign properties of the sharp
   radius $R_{t,p}$, its limit $R_{t,p} \to 1/3$ as $t \to 0^+$, and full Möbius sharpness for
   every $r \in (R_{t,p}, 1)$.
2. The convex-combination higher-derivative Bohr inequality at $z$ for $t \in (0, 1)$,
   $$t |f(z)| + (1 - t) \sum_{k=1}^{\infty} \left|\frac{f^{(k)}(z)}{k!}\right| |z|^k +
     (1 - t) |f(0)| \le 1 \qquad (|z| \le r_t < 1/2),$$
   where $r_t = \min(r_{1,t}, r_{2,t})$ transitions across the unique root $t_* \in (0, 1)$ of
   $t^4 - 8t^3 + 7t^2 + 4t - 4 = 0$, proven uniformly for all $t \in (0, 1)$ including both
   $t = t_*$ and $t \in (t_*, 1)$.

## Main declarations

- `Papers.arxiv_2502_02828.convexQ`,
  `Papers.arxiv_2502_02828.convexBohrRadius`,
  `Papers.arxiv_2502_02828.convexBohrRadius_eq_sqrt_div`,
  `Papers.arxiv_2502_02828.convexBohrRadius_pos`,
  `Papers.arxiv_2502_02828.convexBohrRadius_lt_one`,
  `Papers.arxiv_2502_02828.convexBohrRadius_mem_Ioo`,
  `Papers.arxiv_2502_02828.convexBohrRadius_root`,
  `Papers.arxiv_2502_02828.strictAntiOn_convexQ`,
  `Papers.arxiv_2502_02828.convexQ_nonneg_iff`,
  `Papers.arxiv_2502_02828.convexBohr_le_one`,
  `Papers.arxiv_2502_02828.convexBohr_sharp`,
  `Papers.arxiv_2502_02828.tendsto_convexBohrRadius_zero_right`.
- `Papers.arxiv_2502_02828.convexDerivBohrRadius`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_eq_min`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_of_lt_tStar`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_of_tStar_lt`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_tStar`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_pos`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_lt_half`,
  `Papers.arxiv_2502_02828.convexDerivBohrRadius_mem_Ioo`,
  `Papers.arxiv_2502_02828.convexDerivBohr_le_one`.

## Source correspondence

In `main.tex` (Section 3, lines 454--575):

- Theorem 3.3 (lines 454--515) and following Remark (lines 516--518):
  `convexQ`, `convexBohrRadius`, `convexBohrRadius_eq_sqrt_div`, `convexBohrRadius_pos`,
  `convexBohrRadius_lt_one`, `convexBohrRadius_mem_Ioo`, `convexBohrRadius_root`,
  `strictAntiOn_convexQ`, `convexQ_nonneg_iff`, `convexBohr_le_one`, `convexBohr_sharp`,
  `tendsto_convexBohrRadius_zero_right`.
- Theorem 3.4 (lines 524--575): `convexDerivBohrRadius`,
  `convexDerivBohrRadius_eq_min`, `convexDerivBohrRadius_of_lt_tStar`,
  `convexDerivBohrRadius_of_tStar_lt`, `convexDerivBohrRadius_tStar`,
  `convexDerivBohrRadius_pos`, `convexDerivBohrRadius_lt_half`,
  `convexDerivBohrRadius_mem_Ioo`, `convexDerivBohr_le_one`.

At the crossover parameter $t = t_*$ omitted from the open-interval branch listing in
Theorem 3.4, the two branch radii coincide (`r₁_eq_r₂_tStar`), so Theorem 3.4 holds cleanly on
the entire interval $(0, 1)$ including $t_*$.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2502_02828

/-! ### Convex-combination Bohr inequality and sharp radius $R_{t,p}$ -/

section ConvexBohr

/-- The quadratic function $Q(r) = t p (1 - r)^2 + (1 - t)(1 - 3r)(1 + r)$ whose unique root in
`(0, 1)` is `convexBohrRadius t p`. -/
noncomputable def convexQ (t p r : ℝ) : ℝ :=
  t * p * (1 - r) ^ 2 + (1 - t) * (1 - 3 * r) * (1 + r)

/-- Explicit function-level formula for `convexQ`. -/
theorem convexQ_def (t p : ℝ) :
    convexQ t p = fun r : ℝ ↦ t * p * (1 - r) ^ 2 + (1 - t) * (1 - 3 * r) * (1 + r) := by
  rfl

/-- Pointwise evaluation of `convexQ`. -/
@[simp, grind =] theorem convexQ_apply (t p r : ℝ) :
    convexQ t p r = t * p * (1 - r) ^ 2 + (1 - t) * (1 - 3 * r) * (1 + r) := by
  rfl

/-- The sharp convex-combination Bohr radius $R_{t,p}$ for parameters `t ∈ (0, 1)` and
`p ∈ (0, 1]`. -/
noncomputable def convexBohrRadius (t p : ℝ) : ℝ :=
  if t = 3 / (p + 3) then 1 / 2
  else
    (1 - t + t * p - 2 * Real.sqrt ((1 - t) * (t * p + 1 - t))) / (t * p - 3 + 3 * t)

/-- Explicit function-level formula for `convexBohrRadius`. -/
theorem convexBohrRadius_def :
    convexBohrRadius = fun t p : ℝ ↦
      if t = 3 / (p + 3) then 1 / 2
      else
        (1 - t + t * p - 2 * Real.sqrt ((1 - t) * (t * p + 1 - t))) / (t * p - 3 + 3 * t) := by
  rfl

/-- Pointwise evaluation of `convexBohrRadius`. -/
@[simp, grind =] theorem convexBohrRadius_apply (t p : ℝ) :
    convexBohrRadius t p =
      if t = 3 / (p + 3) then 1 / 2
      else
        (1 - t + t * p - 2 * Real.sqrt ((1 - t) * (t * p + 1 - t))) /
          (t * p - 3 + 3 * t) := by
  rfl

/-- Rationalized square-root representation of `convexBohrRadius t p` valid uniformly for all
`t ∈ (0, 1)` and `0 < p`, eliminating the removable singularity at `t = 3 / (p + 3)`. -/
theorem convexBohrRadius_eq_sqrt_div {t p : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) :
    convexBohrRadius t p =
      Real.sqrt (t * p + 1 - t) /
        (Real.sqrt (t * p + 1 - t) + 2 * Real.sqrt (1 - t)) := by
  set sA : ℝ := Real.sqrt (t * p + 1 - t)
  set sB : ℝ := Real.sqrt (1 - t)
  have hA_pos : 0 < t * p + 1 - t := by nlinarith [ht.1, ht.2, hp]
  have hB_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hsA_pos : 0 < sA := Real.sqrt_pos.mpr hA_pos
  have hsB_pos : 0 < sB := Real.sqrt_pos.mpr hB_pos
  have hsA_sq : sA ^ 2 = t * p + 1 - t := Real.sq_sqrt hA_pos.le
  have hsB_sq : sB ^ 2 = 1 - t := Real.sq_sqrt hB_pos.le
  have hden_pos : 0 < sA + 2 * sB := by positivity
  have hp3 : p + 3 ≠ 0 := by linarith
  rw [convexBohrRadius_apply]
  split_ifs with hcase
  · have hlin : t * p + 1 - t = 4 * (1 - t) := by
      rw [hcase]
      field_simp [hp3]
      ring
    have hs_eq : sA = 2 * sB := by
      change Real.sqrt (t * p + 1 - t) = 2 * Real.sqrt (1 - t)
      rw [hlin, show (4 : ℝ) * (1 - t) = 2 ^ 2 * (1 - t) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hs_eq]
    field_simp [hsB_pos.ne']
    ring
  · have hden2 : t * p - 3 + 3 * t ≠ 0 := by
      intro h
      apply hcase
      field_simp [hp3]
      linarith
    have hsqrt_mul : Real.sqrt ((1 - t) * (t * p + 1 - t)) = sB * sA :=
      Real.sqrt_mul hB_pos.le _
    rw [hsqrt_mul, div_eq_div_iff hden2 hden_pos.ne']
    linear_combination -2 * sB * hsA_sq - 4 * sA * hsB_sq

/-- Positivity of `convexBohrRadius t p` for `t ∈ (0, 1)` and `0 < p`. -/
theorem convexBohrRadius_pos {t p : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) :
    0 < convexBohrRadius t p := by
  rw [convexBohrRadius_eq_sqrt_div ht hp]
  have hA_pos : 0 < t * p + 1 - t := by nlinarith [ht.1, ht.2, hp]
  have hB_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hsA_pos : 0 < Real.sqrt (t * p + 1 - t) := Real.sqrt_pos.mpr hA_pos
  have hsB_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hB_pos
  positivity

/-- Upper bound `convexBohrRadius t p < 1` for `t ∈ (0, 1)` and `0 < p`. -/
theorem convexBohrRadius_lt_one {t p : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) :
    convexBohrRadius t p < 1 := by
  rw [convexBohrRadius_eq_sqrt_div ht hp]
  have hA_pos : 0 < t * p + 1 - t := by nlinarith [ht.1, ht.2, hp]
  have hB_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hsA_pos : 0 < Real.sqrt (t * p + 1 - t) := Real.sqrt_pos.mpr hA_pos
  have hsB_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr hB_pos
  rw [div_lt_one (by positivity)]
  linarith

/-- Membership `convexBohrRadius t p ∈ (0, 1)` for `t ∈ (0, 1)` and `0 < p`. -/
theorem convexBohrRadius_mem_Ioo {t p : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) :
    convexBohrRadius t p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨convexBohrRadius_pos ht hp, convexBohrRadius_lt_one ht hp⟩

/-- `convexBohrRadius t p` is a root of `convexQ t p` for `t ∈ (0, 1)` and `0 < p`. -/
theorem convexBohrRadius_root {t p : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) :
    convexQ t p (convexBohrRadius t p) = 0 := by
  rw [convexBohrRadius_eq_sqrt_div ht hp, convexQ_apply]
  set sA : ℝ := Real.sqrt (t * p + 1 - t)
  set sB : ℝ := Real.sqrt (1 - t)
  have hA_pos : 0 < t * p + 1 - t := by nlinarith [ht.1, ht.2, hp]
  have hB_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hsA_pos : 0 < sA := Real.sqrt_pos.mpr hA_pos
  have hsB_pos : 0 < sB := Real.sqrt_pos.mpr hB_pos
  have hsA_sq : sA ^ 2 = t * p + 1 - t := Real.sq_sqrt hA_pos.le
  have hsB_sq : sB ^ 2 = 1 - t := Real.sq_sqrt hB_pos.le
  have hden_pos : 0 < sA + 2 * sB := by positivity
  field_simp [hden_pos.ne']
  linear_combination 4 * (t * p + 1 - t) * hsB_sq - 4 * (1 - t) * hsA_sq

/-- `convexQ t p` is strictly decreasing on `[0, 1]` for `t ∈ (0, 1)` and `0 < p`. -/
theorem strictAntiOn_convexQ {t p : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p) :
    StrictAntiOn (convexQ t p) (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hdiff : convexQ t p r₁ - convexQ t p r₂ =
      (r₂ - r₁) * (t * p * (2 - r₁ - r₂) + (1 - t) * (2 + 3 * (r₁ + r₂))) := by
    rw [convexQ_apply, convexQ_apply]
    ring
  have h1 : 0 ≤ t * p * (2 - r₁ - r₂) :=
    mul_nonneg (mul_pos ht.1 hp).le (by linarith [hr₁.2, hr₂.2])
  have h2 : 0 < (1 - t) * (2 + 3 * (r₁ + r₂)) :=
    mul_pos (sub_pos.mpr ht.2) (by linarith [hr₁.1, hr₂.1])
  have hpos : 0 < convexQ t p r₁ - convexQ t p r₂ := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hlt) (by linarith)
  linarith

/-- Sign characterization of `convexQ t p` on `[0, 1)`: `0 ≤ convexQ t p r` if and only if
`r ≤ convexBohrRadius t p`. -/
theorem convexQ_nonneg_iff {t p r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 ≤ convexQ t p r ↔ r ≤ convexBohrRadius t p := by
  have hanti := strictAntiOn_convexQ ht hp
  have hR_mem : convexBohrRadius t p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(convexBohrRadius_pos ht hp).le, (convexBohrRadius_lt_one ht hp).le⟩
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  constructor
  · intro hnn
    by_contra hgt
    push Not at hgt
    have hlt := hanti hR_mem hr_mem hgt
    linarith [convexBohrRadius_root ht hp]
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [convexBohrRadius_root ht hp]
    · have hgt := hanti hr_mem hR_mem hlt
      linarith [convexBohrRadius_root ht hp]

/-- Strict negativity of `convexQ t p r` for `r ∈ (convexBohrRadius t p, 1)`. -/
theorem convexQ_neg_of_gt {t p r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : 0 < p)
    (hr : r ∈ Set.Ioo (convexBohrRadius t p) 1) :
    convexQ t p r < 0 := by
  have hanti := strictAntiOn_convexQ ht hp
  have hR_mem : convexBohrRadius t p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(convexBohrRadius_pos ht hp).le, (convexBohrRadius_lt_one ht hp).le⟩
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(convexBohrRadius_pos ht hp).le.trans hr.1.le, hr.2.le⟩
  have hlt := hanti hR_mem hr_mem hr.1
  linarith [convexBohrRadius_root ht hp]

/-- **Convex-combination Bohr inequality**: for every holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` throughout the unit disk, parameters `t ∈ (0, 1)` and
`p ∈ (0, 1]`, and `z : ℂ` with `‖z‖ ≤ convexBohrRadius t p`,
`t * ‖f z‖ ^ p + (1 - t) * ∑' k, ‖Complex.taylorCoeffZero f k‖ * ‖z‖ ^ k ≤ 1`. -/
theorem convexBohr_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {t p : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ convexBohrRadius t p) :
    t * ‖f z‖ ^ p + (1 - t) * ∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * ‖z‖ ^ k ≤ 1 := by
  let r : ℝ := ‖z‖
  let a : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz.trans_lt (convexBohrRadius_lt_one ht hp.1)
  have ha0 : 0 ≤ a := norm_nonneg (f 0)
  have ha1 : a < 1 := hlt 0 (Metric.mem_ball_self one_pos)
  rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
  · have hz_zero : z = 0 := norm_eq_zero.mp hr_zero.symm
    have hsum_zero :
        ∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * ‖z‖ ^ k = a := by
      rw [← Complex.bohrMajorantSum_def, hz_zero, norm_zero, Complex.bohrMajorantSum_zero]
    have ha_pow : a ^ p ≤ 1 := Real.rpow_le_one ha0 ha1.le hp.1.le
    rw [hsum_zero, hz_zero]
    change t * a ^ p + (1 - t) * a ≤ 1
    nlinarith [ht.1, ht.2, ha_pow, ha1]
  · have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
    have h1pr_pos : 0 < 1 + r := by linarith
    have hsum : Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero f k‖ * r ^ k) :=
      Complex.summable_norm_taylorCoeffZero_mul_pow hf ⟨hr0, hr1⟩
    have hf_schur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
    have hgeom : Summable (fun k : ℕ ↦ ((1 - a ^ 2) * r) * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left ((1 - a ^ 2) * r)
    have htail_le :
        ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤
          (1 - a ^ 2) * r / (1 - r) := by
      refine (((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun k ↦ ?_) hgeom).trans_eq ?_
      · have hw := wiener_taylorCoeffZero_le hf_schur (Nat.le_add_left 1 k)
        rw [Complex.taylorCoeffZero_zero] at hw
        exact (mul_le_mul_of_nonneg_right hw (pow_nonneg hr0 (k + 1))).trans_eq
          (by rw [pow_succ']; ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    have hseries_le :
        ∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k ≤
          a + (1 - a ^ 2) * r / (1 - r) := by
      rw [hsum.tsum_eq_zero_add, Complex.taylorCoeffZero_zero, pow_zero, mul_one]
      change a + ∑' k : ℕ, ‖Complex.taylorCoeffZero f (k + 1)‖ * r ^ (k + 1) ≤
        a + (1 - a ^ 2) * r / (1 - r)
      linarith [htail_le]
    have hpick : ‖f z‖ ≤ (r + a) / (1 + a * r) := by
      simpa [r, a, mul_comm] using schwarzPick_norm_le hf hlt hz_ball
    have hpow_le : ‖f z‖ ^ p ≤ ((r + a) / (1 + a * r)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hpick hp.1.le
    let N : ℝ → ℝ := fun x ↦
      t * ((r + x) / (1 + x * r)) ^ p + (1 - t) * (x + (1 - x ^ 2) * r / (1 - r))
    have hN_bound :
        t * ‖f z‖ ^ p + (1 - t) * ∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k ≤ N a := by
      dsimp [N]
      have h1 : t * ‖f z‖ ^ p ≤ t * ((r + a) / (1 + a * r)) ^ p :=
        mul_le_mul_of_nonneg_left hpow_le ht.1.le
      have h2 :
          (1 - t) * ∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * r ^ k ≤
            (1 - t) * (a + (1 - a ^ 2) * r / (1 - r)) :=
        mul_le_mul_of_nonneg_left hseries_le (sub_pos.mpr ht.2).le
      linarith
    have hN_cont : ContinuousOn N (Set.Icc (0 : ℝ) 1) := by
      have hquot : ContinuousOn (fun x : ℝ ↦ (r + x) / (1 + x * r)) (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_const.add continuousOn_id).div
          (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun x hx ↦ by nlinarith [hx.1, hr0]
      have hrpow :
          ContinuousOn (fun x : ℝ ↦ ((r + x) / (1 + x * r)) ^ p) (Set.Icc (0 : ℝ) 1) :=
        (Real.continuous_rpow_const hp.1.le).continuousOn.comp hquot (Set.mapsTo_univ _ _)
      have hpoly :
          ContinuousOn (fun x : ℝ ↦ x + (1 - x ^ 2) * r / (1 - r)) (Set.Icc (0 : ℝ) 1) := by
        fun_prop
      exact (continuousOn_const.mul hrpow).add (continuousOn_const.mul hpoly)
    have hN_deriv_at : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt N
          (t * (p * ((r + x) / (1 + x * r)) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2)) +
            (1 - t) * (1 - 2 * x * r / (1 - r)))
          x := by
      intro x hx
      have hx_den : 1 + x * r ≠ 0 := by nlinarith [hx.1, hr0]
      have hu_pos : 0 < (r + x) / (1 + x * r) :=
        div_pos (by linarith [hr_pos, hx.1]) (by nlinarith [hx.1, hr0])
      have hu_deriv :
          HasDerivAt (fun y : ℝ ↦ (r + y) / (1 + y * r)) ((1 - r ^ 2) / (1 + x * r) ^ 2) x := by
        have hnum : HasDerivAt (fun y : ℝ ↦ r + y) 1 x := by
          simpa using (hasDerivAt_id x).const_add r
        have hden : HasDerivAt (fun y : ℝ ↦ 1 + y * r) r x := by
          simpa using ((hasDerivAt_id x).mul_const r).const_add 1
        refine (hnum.div hden hx_den).congr_deriv ?_
        field_simp [hx_den]
        ring
      have hrpow_deriv :
          HasDerivAt (fun y : ℝ ↦ ((r + y) / (1 + y * r)) ^ p)
            (p * ((r + x) / (1 + x * r)) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2)) x :=
        (hu_deriv.rpow_const (Or.inl hu_pos.ne')).congr_deriv (by ring)
      have hpoly_deriv :
          HasDerivAt (fun y : ℝ ↦ y + (1 - y ^ 2) * r / (1 - r))
            (1 - 2 * x * r / (1 - r)) x := by
        have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have hsub := ((hsq.const_sub 1).mul_const r).div_const (1 - r)
        exact ((hasDerivAt_id x).add hsub).congr_deriv (by ring)
      exact (hrpow_deriv.const_mul t).add (hpoly_deriv.const_mul (1 - t))
    have hN_diff : DifferentiableOn ℝ N (interior (Set.Icc (0 : ℝ) 1)) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (hN_deriv_at x hx).differentiableAt.differentiableWithinAt
    have hQ_nn : 0 ≤ convexQ t p r :=
      (convexQ_nonneg_iff ht hp.1 ⟨hr0, hr1⟩).mpr hz
    have hN_deriv_nn : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv N x := by
      intro x hx
      rw [interior_Icc] at hx
      rw [(hN_deriv_at x hx).deriv]
      have hu_pos : 0 < (r + x) / (1 + x * r) :=
        div_pos (by linarith [hr_pos, hx.1]) (by nlinarith [hx.1, hr0])
      have hu_le_one : (r + x) / (1 + x * r) ≤ 1 := by
        rw [div_le_one (by nlinarith [hx.1, hr0])]
        nlinarith [hr1, hx.2]
      have hrpow_ge : 1 ≤ ((r + x) / (1 + x * r)) ^ (p - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_le_one (by linarith [hp.2])
      have hden_le : (1 + x * r) ^ 2 ≤ (1 + r) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith [hx.1, hr0]) (by nlinarith [hr0, hx.2]) 2
      have hinv_ge : 1 / (1 + r) ^ 2 ≤ 1 / (1 + x * r) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (by nlinarith [hx.1, hr0])) hden_le
      have hfrac_ge : (1 - r) / (1 + r) ≤ (1 - r ^ 2) / (1 + x * r) ^ 2 := by
        have h1 : (1 - r) / (1 + r) = (1 - r ^ 2) * (1 / (1 + r) ^ 2) := by
          field_simp [h1pr_pos.ne']
          ring
        have h2 : (1 - r ^ 2) / (1 + x * r) ^ 2 = (1 - r ^ 2) * (1 / (1 + x * r) ^ 2) := by
          ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hinv_ge (by nlinarith [hr0, hr1])
      have hfrac_nn : 0 ≤ (1 - r) / (1 + r) := div_nonneg h1mr_pos.le h1pr_pos.le
      have hterm1 :
          t * p * ((1 - r) / (1 + r)) ≤
            t * (p * ((r + x) / (1 + x * r)) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2)) := by
        have hmul :
            (1 - r) / (1 + r) ≤
              ((r + x) / (1 + x * r)) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2) :=
          hfrac_ge.trans (le_mul_of_one_le_left (hfrac_nn.trans hfrac_ge) hrpow_ge)
        have htp_nn : 0 ≤ t * p := (mul_pos ht.1 hp.1).le
        exact (mul_le_mul_of_nonneg_left hmul htp_nn).trans_eq (by ring)
      have hterm2 : (1 - t) * ((1 - 3 * r) / (1 - r)) ≤ (1 - t) * (1 - 2 * x * r / (1 - r)) := by
        have hid2 : (1 - 3 * r) / (1 - r) = 1 - 2 * r / (1 - r) := by
          field_simp [h1mr_pos.ne']
          ring
        have h2x : 2 * x * r / (1 - r) ≤ 2 * r / (1 - r) :=
          div_le_div_of_nonneg_right (by nlinarith [hr0, hx.2]) h1mr_pos.le
        exact mul_le_mul_of_nonneg_left (by linarith) (sub_pos.mpr ht.2).le
      have hQ_eq :
          convexQ t p r / ((1 + r) * (1 - r)) =
            t * p * ((1 - r) / (1 + r)) + (1 - t) * ((1 - 3 * r) / (1 - r)) := by
        rw [convexQ_apply]
        field_simp [h1pr_pos.ne', h1mr_pos.ne']
      have hQ_div_nn : 0 ≤ convexQ t p r / ((1 + r) * (1 - r)) :=
        div_nonneg hQ_nn (mul_pos h1pr_pos h1mr_pos).le
      linarith
    have hN_mono : MonotoneOn N (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hN_cont hN_diff hN_deriv_nn
    have hN_le : N a ≤ N 1 := hN_mono ⟨ha0, ha1.le⟩ ⟨zero_le_one, le_rfl⟩ ha1.le
    have hN1 : N 1 = 1 := by
      dsimp [N]
      have hdiv1 : (r + 1) / (1 + 1 * r) = 1 := by
        field_simp [h1pr_pos.ne']
        ring
      rw [hdiv1, Real.one_rpow]
      field_simp [h1mr_pos.ne']
      ring
    exact hN_bound.trans (hN_le.trans_eq hN1)

/-- **Sharpness of the convex-combination Bohr radius**: for every `t ∈ (0, 1)`, `p ∈ (0, 1]`,
and `r ∈ (convexBohrRadius t p, 1)`, there exist a holomorphic map `f` on `Metric.ball (0 : ℂ) 1`
with `‖f w‖ < 1` throughout the disk and a point `z` with `‖z‖ = r` for which the
convex-combination Bohr sum strictly exceeds `1`. -/
theorem convexBohr_sharp {t p r : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hr : r ∈ Set.Ioo (convexBohrRadius t p) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) ∧ ‖z‖ = r ∧
      1 < t * ‖f z‖ ^ p + (1 - t) * ∑' k : ℕ, ‖Complex.taylorCoeffZero f k‖ * ‖z‖ ^ k := by
  have hr_pos : 0 < r := (convexBohrRadius_pos ht hp.1).trans hr.1
  have hr1 : r < 1 := hr.2
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr_pos : 0 < 1 + r := by linarith
  have hQ_neg : convexQ t p r < 0 := convexQ_neg_of_gt ht hp.1 hr
  let u : ℝ → ℝ := fun x ↦ (r + x) / (1 + x * r)
  let F : ℝ → ℝ := fun x ↦
    t * (u x) ^ p + (1 - t) * (x + (1 - x ^ 2) * r / (1 - x * r))
  let F' : ℝ → ℝ := fun x ↦
    t * (p * (u x) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2)) +
      (1 - t) * (1 + ((-2 * x * r) * (1 - x * r) - (1 - x ^ 2) * r * (-r)) / (1 - x * r) ^ 2)
  have hu1 : u 1 = 1 := by
    dsimp [u]
    field_simp [h1pr_pos.ne']
    ring
  have hF'1 : F' 1 = convexQ t p r / ((1 + r) * (1 - r)) := by
    dsimp [F']
    rw [hu1, Real.one_rpow, convexQ_apply]
    field_simp [h1pr_pos.ne', h1mr_pos.ne']
    ring
  have hF'1_neg : F' 1 < 0 := by
    rw [hF'1]
    exact div_neg_of_neg_of_pos hQ_neg (mul_pos h1pr_pos h1mr_pos)
  have hu_cont1 : ContinuousAt u 1 := by
    dsimp [u]
    exact (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by linarith)
  have hF'_cont1 : ContinuousAt F' 1 := by
    dsimp [F']
    have hrpow_cont : ContinuousAt (fun x : ℝ ↦ (u x) ^ (p - 1)) 1 :=
      hu_cont1.rpow_const (Or.inl (by rw [hu1]; norm_num))
    have h1p_cont : ContinuousAt (fun x : ℝ ↦ (1 - r ^ 2) / (1 + x * r) ^ 2) 1 :=
      continuousAt_const.div
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2)
        (sq_pos_of_pos (by linarith : 0 < 1 + 1 * r)).ne'
    have hnum_cont : ContinuousAt
        (fun x : ℝ ↦ (-2 * x * r) * (1 - x * r) - (1 - x ^ 2) * r * (-r)) 1 := by
      fun_prop
    have hden_cont : ContinuousAt (fun x : ℝ ↦ (1 - x * r) ^ 2) 1 :=
      ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow 2)
    have hterm1_cont : ContinuousAt
        (fun x : ℝ ↦ t * (p * (u x) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2))) 1 :=
      continuousAt_const.mul ((continuousAt_const.mul hrpow_cont).mul h1p_cont)
    have hterm2_cont : ContinuousAt
        (fun x : ℝ ↦
          (1 - t) * (1 + ((-2 * x * r) * (1 - x * r) - (1 - x ^ 2) * r * (-r)) /
            (1 - x * r) ^ 2))
        1 :=
      continuousAt_const.mul
        (continuousAt_const.add
          (hnum_cont.div hden_cont (sq_pos_of_pos (by linarith : 0 < 1 - 1 * r)).ne'))
    exact hterm1_cont.add hterm2_cont
  have hev : ∀ᶠ x : ℝ in 𝓝 1, F' x < 0 :=
    hF'_cont1.tendsto.eventually (Iio_mem_nhds hF'1_neg)
  obtain ⟨δ, hδ_pos, hδ_neg⟩ := Metric.mem_nhds_iff.mp hev
  let a : ℝ := 1 - min δ 1 / 2
  have ha_ge_half : 1 / 2 ≤ a := by
    dsimp [a]
    linarith [min_le_right δ 1]
  have ha_pos : 0 < a := by linarith
  have ha_lt_one : a < 1 := by
    dsimp [a]
    linarith [lt_min hδ_pos zero_lt_one]
  have ha_oo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, ha_lt_one⟩
  have ha_ico : a ∈ Set.Ico (0 : ℝ) 1 := ⟨ha_pos.le, ha_lt_one⟩
  have ha_icc : a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ha_lt_one.le⟩
  have hF_cont : ContinuousOn F (Set.Icc a 1) := by
    have hu_cont : ContinuousOn u (Set.Icc a 1) := by
      dsimp [u]
      exact (continuousOn_const.add continuousOn_id).div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun x hx ↦ by nlinarith [hx.1, ha_pos, hr_pos]
    have hrpow : ContinuousOn (fun x : ℝ ↦ (u x) ^ p) (Set.Icc a 1) :=
      (Real.continuous_rpow_const hp.1.le).continuousOn.comp hu_cont (Set.mapsTo_univ _ _)
    have hrat : ContinuousOn (fun x : ℝ ↦ x + (1 - x ^ 2) * r / (1 - x * r)) (Set.Icc a 1) :=
      continuousOn_id.add
        (((continuousOn_const.sub (continuousOn_id.pow 2)).mul continuousOn_const).div
          (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
          fun x hx ↦ by nlinarith [hx.1, hx.2, ha_pos, hr1])
    exact (continuousOn_const.mul hrpow).add (continuousOn_const.mul hrat)
  have hF_deriv : ∀ x ∈ Set.Ioo a 1, HasDerivAt F (F' x) x := by
    intro x hx
    have hx_pos : 0 < x := ha_pos.trans hx.1
    have hx_den1 : 1 + x * r ≠ 0 := by nlinarith [hx_pos, hr_pos]
    have hx_den2 : 1 - x * r ≠ 0 := by nlinarith [hx_pos, hx.2, hr1]
    have hux_pos : 0 < u x := div_pos (by linarith [hr_pos, hx_pos]) (by nlinarith [hx_pos, hr_pos])
    have hu_deriv : HasDerivAt u ((1 - r ^ 2) / (1 + x * r) ^ 2) x := by
      dsimp [u]
      have hnum : HasDerivAt (fun y : ℝ ↦ r + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add r
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + y * r) r x := by
        simpa using ((hasDerivAt_id x).mul_const r).const_add 1
      refine (hnum.div hden hx_den1).congr_deriv ?_
      field_simp [hx_den1]
      ring
    have hrpow_deriv :
        HasDerivAt (fun y : ℝ ↦ (u y) ^ p) (p * (u x) ^ (p - 1) * ((1 - r ^ 2) / (1 + x * r) ^ 2))
          x :=
      (hu_deriv.rpow_const (Or.inl hux_pos.ne')).congr_deriv (by ring)
    have hrat_deriv :
        HasDerivAt (fun y : ℝ ↦ y + (1 - y ^ 2) * r / (1 - y * r))
          (1 + ((-2 * x * r) * (1 - x * r) - (1 - x ^ 2) * r * (-r)) / (1 - x * r) ^ 2) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hnum : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) * r) (-2 * x * r) x := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using (hsq.const_sub 1).mul_const r
      have hden : HasDerivAt (fun y : ℝ ↦ 1 - y * r) (-r) x := by
        simpa using ((hasDerivAt_id x).mul_const r).const_sub 1
      exact (hasDerivAt_id x).add (hnum.div hden hx_den2)
    exact (hrpow_deriv.const_mul t).add (hrat_deriv.const_mul (1 - t))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F F' ha_lt_one hF_cont hF_deriv
  have hξ_dist : dist ξ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
    have hmin_le : min δ 1 / 2 < δ := by linarith [min_le_left δ 1, hδ_pos]
    have hxa : a < ξ := hξ.1
    dsimp [a] at hxa
    linarith
  have hF'ξ_neg : F' ξ < 0 := hδ_neg (Metric.mem_ball.mpr hξ_dist)
  have hF1 : F 1 = 1 := by
    dsimp [F]
    rw [hu1, Real.one_rpow]
    field_simp [h1mr_pos.ne']
    ring
  have hFa_gt : 1 < F a := by
    have hdiff : F 1 - F a = F' ξ * (1 - a) :=
      (div_eq_iff (sub_pos.mpr ha_lt_one).ne').mp hslope.symm
    have hneg : F 1 - F a < 0 := by
      rw [hdiff]
      exact mul_neg_of_neg_of_pos hF'ξ_neg (sub_pos.mpr ha_lt_one)
    linarith
  have hf_schur : Complex.IsDiskSchur (Complex.diskMoebiusSub a) :=
    Complex.isDiskSchur_diskMoebiusSub ha_icc
  have hmaps : Set.MapsTo (Complex.diskMoebiusSub a) (Metric.ball 0 1) (Metric.ball 0 1) :=
    Complex.mapsTo_ball_diskMoebiusSub ha_oo
  refine ⟨Complex.diskMoebiusSub a, -(r : ℂ), hf_schur.differentiableOn,
    fun w hw ↦ mem_ball_zero_iff.mp (hmaps hw), ?_, ?_⟩
  · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  · have hz_norm : ‖-(r : ℂ)‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hfz : ‖Complex.diskMoebiusSub a (-(r : ℂ))‖ = u a := by
      rw [Complex.diskMoebiusSub_apply, sub_neg_eq_add, mul_neg, sub_neg_eq_add]
      have hcast1 : (a : ℂ) + (r : ℂ) = ((r + a : ℝ) : ℂ) := by
        push_cast
        ring
      have hcast2 : 1 + (a : ℂ) * (r : ℂ) = ((1 + a * r : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast1, hcast2, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by nlinarith [ha_pos, hr_pos])]
    have hsum :
        Summable (fun k : ℕ ↦ ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) k‖ * r ^ k) :=
      Complex.summable_norm_taylorCoeffZero_mul_pow hf_schur.differentiableOn ⟨hr_pos.le, hr1⟩
    have htail :
        (fun k : ℕ ↦ ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) (k + 1)‖ * r ^ (k + 1)) =
          fun k : ℕ ↦ ((1 - a ^ 2) * r) * (a * r) ^ k := by
      ext k
      rw [Complex.norm_taylorCoeffZero_diskMoebiusSub_succ ha_oo (Nat.le_add_left 1 k),
        Nat.add_sub_cancel, abs_of_nonneg ha_pos.le, pow_succ', mul_pow]
      ring
    have har1 : a * r < 1 := by nlinarith [ha_pos, ha_lt_one, hr_pos, hr1]
    have htsum_eq :
        ∑' k : ℕ, ‖Complex.taylorCoeffZero (Complex.diskMoebiusSub a) k‖ * r ^ k =
          a + (1 - a ^ 2) * r / (1 - a * r) := by
      rw [hsum.tsum_eq_zero_add, Complex.taylorCoeffZero_diskMoebiusSub_zero, Complex.norm_real,
        Real.norm_of_nonneg ha_pos.le, pow_zero, mul_one, htail, tsum_mul_left,
        tsum_geometric_of_lt_one (mul_nonneg ha_pos.le hr_pos.le) har1, div_eq_mul_inv]
    rw [hz_norm, hfz, htsum_eq]
    exact hFa_gt

/-- As `t → 0+` for fixed `p ∈ (0, 1]`, the sharp radius `convexBohrRadius t p` converges to the
classical Bohr radius `1 / 3`. -/
theorem tendsto_convexBohrRadius_zero_right {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ convexBohrRadius t p) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hev : (fun t : ℝ ↦ convexBohrRadius t p) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦
        Real.sqrt (t * p + 1 - t) / (Real.sqrt (t * p + 1 - t) + 2 * Real.sqrt (1 - t)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact convexBohrRadius_eq_sqrt_div ht hp
  have hcont : ContinuousAt
      (fun t : ℝ ↦
        Real.sqrt (t * p + 1 - t) / (Real.sqrt (t * p + 1 - t) + 2 * Real.sqrt (1 - t))) 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.sqrt (t * p + 1 - t)) 0 := by fun_prop
    have h2 : ContinuousAt (fun t : ℝ ↦ Real.sqrt (1 - t)) 0 := by fun_prop
    exact h1.div (h1.add (continuousAt_const.mul h2)) (by norm_num)
  have hval :
      Real.sqrt ((0 : ℝ) * p + 1 - 0) /
          (Real.sqrt ((0 : ℝ) * p + 1 - 0) + 2 * Real.sqrt (1 - 0)) =
        1 / 3 := by
    norm_num
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [hval] at hlim
  exact hlim.congr' hev.symm

end ConvexBohr

/-! ### Convex-combination higher-derivative Bohr inequality and radius $r_t$ -/

section ConvexDerivBohr

/-- The convex-combination higher-derivative Bohr radius $r_t = \min(r_{1,t}, r_{2,t})$, defined
piecewise across the crossover point `tStar`. -/
noncomputable def convexDerivBohrRadius (t : ℝ) : ℝ :=
  if t ≤ tStar then r₁ t else r₂ t

/-- Explicit function-level formula for `convexDerivBohrRadius`. -/
theorem convexDerivBohrRadius_def :
    convexDerivBohrRadius = fun t : ℝ ↦ if t ≤ tStar then r₁ t else r₂ t := by
  rfl

/-- Pointwise evaluation of `convexDerivBohrRadius`. -/
@[simp, grind =] theorem convexDerivBohrRadius_apply (t : ℝ) :
    convexDerivBohrRadius t = if t ≤ tStar then r₁ t else r₂ t := by
  rfl

/-- On `(0, 1)`, `convexDerivBohrRadius t` coincides with `min (r₁ t) (r₂ t)`. -/
theorem convexDerivBohrRadius_eq_min {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    convexDerivBohrRadius t = min (r₁ t) (r₂ t) := by
  rw [convexDerivBohrRadius_apply]
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · have hr : r₁ t < r₂ t := r₁_lt_r₂_of_lt_tStar ⟨ht.1, hlt⟩
    rw [min_eq_left hr.le]
    split_ifs with h
    · rfl
    · exact absurd hlt.le h
  · rw [r₁_eq_r₂_tStar, min_self]
    split_ifs with h
    · rfl
    · exact absurd le_rfl h
  · have hr : r₂ t < r₁ t := r₂_lt_r₁_of_tStar_lt ⟨hgt, ht.2⟩
    rw [min_eq_right hr.le]
    split_ifs with h
    · exact absurd h hgt.not_ge
    · rfl

/-- Branch formula for `convexDerivBohrRadius` when `t < tStar`. -/
theorem convexDerivBohrRadius_of_lt_tStar {t : ℝ} (ht : t < tStar) :
    convexDerivBohrRadius t = r₁ t := by
  rw [convexDerivBohrRadius_apply]
  split_ifs with h
  · rfl
  · exact absurd ht.le h

/-- Branch formula for `convexDerivBohrRadius` when `tStar < t`. -/
theorem convexDerivBohrRadius_of_tStar_lt {t : ℝ} (ht : tStar < t) :
    convexDerivBohrRadius t = r₂ t := by
  rw [convexDerivBohrRadius_apply]
  split_ifs with h
  · exact absurd h ht.not_ge
  · rfl

/-- Value of `convexDerivBohrRadius` at the crossover parameter `tStar`: both branches coincide. -/
theorem convexDerivBohrRadius_tStar :
    convexDerivBohrRadius tStar = r₁ tStar ∧ convexDerivBohrRadius tStar = r₂ tStar := by
  have h1 : convexDerivBohrRadius tStar = r₁ tStar := by
    rw [convexDerivBohrRadius_apply]
    split_ifs with h
    · rfl
    · exact absurd le_rfl h
  exact ⟨h1, h1.trans r₁_eq_r₂_tStar⟩

/-- Positivity of `convexDerivBohrRadius t` for every `t ∈ (0, 1)`. -/
theorem convexDerivBohrRadius_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < convexDerivBohrRadius t := by
  rw [convexDerivBohrRadius_eq_min ht]
  exact lt_min (r₁_pos ht) (r₂_pos ht)

/-- Strict upper bound `convexDerivBohrRadius t < 1 / 2` for every `t ∈ (0, 1)`. -/
theorem convexDerivBohrRadius_lt_half {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    convexDerivBohrRadius t < 1 / 2 := by
  rw [convexDerivBohrRadius_eq_min ht]
  exact (min_le_left (r₁ t) (r₂ t)).trans_lt (r₁_lt_half ht)

/-- Membership `convexDerivBohrRadius t ∈ (0, 1 / 2)` for every `t ∈ (0, 1)`. -/
theorem convexDerivBohrRadius_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    convexDerivBohrRadius t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨convexDerivBohrRadius_pos ht, convexDerivBohrRadius_lt_half ht⟩

/-- **Convex-combination higher-derivative Bohr inequality**: for every holomorphic function `f`
on `Metric.ball (0 : ℂ) 1` with `‖f w‖ < 1` throughout the unit disk, every `t ∈ (0, 1)`, and
every `z : ℂ` with `‖z‖ ≤ convexDerivBohrRadius t`,
`t * ‖f z‖ + (1 - t) * ∑' k, ‖iteratedDeriv (k + 1) f z / (k + 1)!‖ * ‖z‖ ^ (k + 1) +`
`(1 - t) * ‖f 0‖ ≤ 1`. -/
theorem convexDerivBohr_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hlt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : ‖z‖ ≤ convexDerivBohrRadius t) :
    t * ‖f z‖ +
      (1 - t) * ∑' k : ℕ,
        ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * ‖z‖ ^ (k + 1) +
      (1 - t) * ‖f 0‖ ≤ 1 := by
  let r : ℝ := ‖z‖
  let a : ℝ := ‖f 0‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr_half : r < 1 / 2 := hz.trans_lt (convexDerivBohrRadius_lt_half ht)
  have hr1 : r < 1 := by linarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1m2r_pos : 0 < 1 - 2 * r := by linarith
  have hr_min : r ≤ min (r₁ t) (r₂ t) := hz.trans_eq (convexDerivBohrRadius_eq_min ht)
  have hr_le_r1 : r ≤ r₁ t := hr_min.trans (min_le_left _ _)
  have hr_le_r2 : r ≤ r₂ t := hr_min.trans (min_le_right _ _)
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hr1
  have ha0 : 0 ≤ a := norm_nonneg (f 0)
  have ha1 : a < 1 := hlt 0 (Metric.mem_ball_self one_pos)
  have hf_schur : Complex.IsDiskSchur f := isDiskSchur_of_forall_norm_lt_one hf hlt
  let q : ℝ := r / (1 - r)
  have hq0 : 0 ≤ q := div_nonneg hr0 h1mr_pos.le
  have hq1 : q < 1 := (div_lt_one h1mr_pos).mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ ((1 - ‖f z‖ ^ 2) / (1 + r) * q) * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤
        ((1 - ‖f z‖ ^ 2) / (1 + r) * q) * q ^ k := by
    intro k
    have hdp := daiPan_iteratedDeriv_div_factorial_le hf_schur (Nat.le_add_left 1 k) hz_ball
    change ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ ≤
      (1 - ‖f z‖ ^ 2) / ((1 - r) ^ (k + 1) * (1 + r)) at hdp
    have hmul := mul_le_mul_of_nonneg_right hdp (pow_nonneg hr0 (k + 1))
    refine hmul.trans_eq ?_
    have hpow : (r / (1 - r)) ^ k * (r / (1 - r)) = r ^ (k + 1) / (1 - r) ^ (k + 1) := by
      rw [← pow_succ, div_pow]
    calc
      (1 - ‖f z‖ ^ 2) / ((1 - r) ^ (k + 1) * (1 + r)) * r ^ (k + 1) =
          (1 - ‖f z‖ ^ 2) / (1 + r) * (r ^ (k + 1) / (1 - r) ^ (k + 1)) := by
        rw [div_mul_eq_mul_div, mul_comm ((1 - r) ^ (k + 1)) (1 + r), ← div_mul_div_comm]
      _ = (1 - ‖f z‖ ^ 2) / (1 + r) * ((r / (1 - r)) ^ k * (r / (1 - r))) := by
        rw [hpow]
      _ = ((1 - ‖f z‖ ^ 2) / (1 + r) * q) * q ^ k := by
        dsimp [q]
        ring
  have hsum_deriv :
      Summable (fun k : ℕ ↦
        ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))
      hterm_le hgeom
  have htsum_deriv_le :
      ∑' k : ℕ, ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤
        (1 - ‖f z‖ ^ 2) * r / ((1 + r) * (1 - 2 * r)) := by
    refine (hsum_deriv.tsum_le_tsum hterm_le hgeom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    dsimp [q]
    have hq_den : 1 - r / (1 - r) = (1 - 2 * r) / (1 - r) := by
      field_simp [h1mr_pos.ne']
      ring
    rw [hq_den]
    field_simp [h1mr_pos.ne', h1pr_pos.ne', h1m2r_pos.ne']
  let A : ℝ := (1 - t) * r / (t * (1 + r) * (1 - 2 * r))
  have hdenA_pos : 0 < t * (1 + r) * (1 - 2 * r) := mul_pos (mul_pos ht.1 h1pr_pos) h1m2r_pos
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg (sub_pos.mpr ht.2).le hr0) hdenA_pos.le
  have hquadL : 2 * t * r ^ 2 + (2 - t) * r - t ≤ 0 :=
    quadL_nonpos_of_le_r₁ ht hr0 hr_le_r1
  have hA_half : A ≤ 1 / 2 := by
    dsimp [A]
    rw [div_le_div_iff₀ hdenA_pos zero_lt_two]
    linarith
  have hphi_mono : MonotoneOn (phiAux 1 A) (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_phiAux_of_nonneg (by norm_num) ⟨hA0, hA_half⟩
  have hpick : ‖f z‖ ≤ (r + a) / (1 + a * r) := by
    simpa [r, a, mul_comm] using schwarzPick_norm_le hf hlt hz_ball
  have hy_mem : (r + a) / (1 + a * r) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) (by nlinarith [ha0, hr0]), ?_⟩
    rw [div_le_one (by nlinarith [ha0, hr0])]
    nlinarith [hr1, ha1]
  have hfz_mem : ‖f z‖ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, (hlt z hz_ball).le⟩
  have hphi_le : phiAux 1 A ‖f z‖ ≤ phiAux 1 A ((r + a) / (1 + a * r)) :=
    hphi_mono hfz_mem hy_mem hpick
  have h1mt_nn : 0 ≤ 1 - t := (sub_pos.mpr ht.2).le
  have hstep1 :
      t * ‖f z‖ +
          (1 - t) * ∑' k : ℕ,
            ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) +
          (1 - t) * a ≤
        t * phiAux 1 A ‖f z‖ + (1 - t) * a := by
    have hmul1 :
        (1 - t) * ∑' k : ℕ,
            ‖iteratedDeriv (k + 1) f z / ((k + 1).factorial : ℂ)‖ * r ^ (k + 1) ≤
          (1 - t) * ((1 - ‖f z‖ ^ 2) * r / ((1 + r) * (1 - 2 * r))) :=
      mul_le_mul_of_nonneg_left htsum_deriv_le h1mt_nn
    have hid_phi :
        t * phiAux 1 A ‖f z‖ =
          t * ‖f z‖ + (1 - t) * ((1 - ‖f z‖ ^ 2) * r / ((1 + r) * (1 - 2 * r))) := by
      rw [phiAux_apply, Real.rpow_one]
      dsimp [A]
      field_simp [ht.1.ne', h1pr_pos.ne', h1m2r_pos.ne']
    linarith
  have hstep2 :
      t * phiAux 1 A ‖f z‖ + (1 - t) * a ≤
        t * phiAux 1 A ((r + a) / (1 + a * r)) + (1 - t) * a := by
    linarith [mul_le_mul_of_nonneg_left hphi_le ht.1.le]
  let P : ℝ → ℝ := fun x ↦
    (1 - t) * (1 - 2 * r) * r ^ 2 * x ^ 3 + (2 * r ^ 2 + t * r - 4 * r + 1) * r * x ^ 2 +
      (-2 * t * r ^ 3 + t * r ^ 2 + 4 * r ^ 2 - 4 * r + 1) * x - t * r ^ 2 - r ^ 2 + 3 * r - 1
  have hdenK_pos : 0 < (1 + a * r) ^ 2 * (1 - 2 * r) :=
    mul_pos (sq_pos_of_pos (by nlinarith [ha0, hr0])) h1m2r_pos
  have hK_id :
      t * phiAux 1 A ((r + a) / (1 + a * r)) + (1 - t) * a - 1 =
        P a / ((1 + a * r) ^ 2 * (1 - 2 * r)) := by
    have h1ar_ne : 1 + a * r ≠ 0 := by nlinarith [ha0, hr0]
    have hphi_eq :
        t * phiAux 1 A ((r + a) / (1 + a * r)) =
          t * ((r + a) / (1 + a * r)) +
            (1 - t) * r / ((1 + r) * (1 - 2 * r)) * (1 - ((r + a) / (1 + a * r)) ^ 2) := by
      rw [phiAux_apply, Real.rpow_one]
      dsimp [A]
      field_simp [ht.1.ne', h1pr_pos.ne', h1m2r_pos.ne']
    have hsq_diff :
        1 - ((r + a) / (1 + a * r)) ^ 2 =
          (1 - a ^ 2) * (1 - r) * (1 + r) / (1 + a * r) ^ 2 := by
      rw [div_pow, one_sub_div (pow_ne_zero 2 h1ar_ne)]
      congr 1
      ring
    have hmid :
        (1 - t) * r / ((1 + r) * (1 - 2 * r)) * (1 - ((r + a) / (1 + a * r)) ^ 2) =
          (1 - t) * (1 - a ^ 2) * r * (1 - r) / ((1 + a * r) ^ 2 * (1 - 2 * r)) := by
      rw [hsq_diff, div_mul_div_comm]
      rw [show ((1 - t) * r) * ((1 - a ^ 2) * (1 - r) * (1 + r)) =
          ((1 - t) * (1 - a ^ 2) * r * (1 - r)) * (1 + r) by ring]
      rw [show ((1 + r) * (1 - 2 * r)) * (1 + a * r) ^ 2 =
          ((1 + a * r) ^ 2 * (1 - 2 * r)) * (1 + r) by ring]
      exact mul_div_mul_right _ _ h1pr_pos.ne'
    rw [hphi_eq, hmid, eq_div_iff hdenK_pos.ne']
    have hlin :
        ((r + a) / (1 + a * r)) * ((1 + a * r) ^ 2 * (1 - 2 * r)) =
          (r + a) * (1 + a * r) * (1 - 2 * r) := by
      rw [show (1 + a * r) ^ 2 * (1 - 2 * r) =
          (1 + a * r) * ((1 + a * r) * (1 - 2 * r)) by ring]
      rw [← mul_assoc, div_mul_cancel₀ _ h1ar_ne]
      ring
    have hmid_mul :
        ((1 - t) * (1 - a ^ 2) * r * (1 - r) / ((1 + a * r) ^ 2 * (1 - 2 * r))) *
            ((1 + a * r) ^ 2 * (1 - 2 * r)) =
          (1 - t) * (1 - a ^ 2) * r * (1 - r) :=
      div_mul_cancel₀ _ hdenK_pos.ne'
    rw [sub_mul, add_mul, add_mul, mul_assoc t ((r + a) / (1 + a * r)), hlin, hmid_mul]
    dsimp [P]
    ring
  have hquadNu : 0 ≤ 2 * r ^ 2 + (t - 4) * r + 1 :=
    quadNu_nonneg_of_le_r₂ ht hr_le_r2
  have hP_factor :
      -P a =
        (1 - a) *
          ((1 - t) * (1 - 2 * r) * r ^ 2 * (a ^ 2 + a + 1) +
            (2 * r ^ 2 + (t - 4) * r + 1) * r * (a + 1) +
            (1 - 2 * r) * (t * r ^ 2 - 2 * r + 1)) := by
    dsimp [P]
    ring
  have hP_nonpos : P a ≤ 0 := by
    have hc3 : 0 ≤ (1 - t) * (1 - 2 * r) * r ^ 2 * (a ^ 2 + a + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg h1mt_nn h1m2r_pos.le) (sq_nonneg r))
        (by nlinarith [ha0])
    have hc2 : 0 ≤ (2 * r ^ 2 + (t - 4) * r + 1) * r * (a + 1) :=
      mul_nonneg (mul_nonneg hquadNu hr0) (by linarith)
    have hc1 : 0 ≤ (1 - 2 * r) * (t * r ^ 2 - 2 * r + 1) :=
      mul_nonneg h1m2r_pos.le (by nlinarith [ht.1, sq_nonneg r, h1m2r_pos])
    have hnegP : 0 ≤ -P a := by
      rw [hP_factor]
      exact mul_nonneg (sub_pos.mpr ha1).le (by linarith)
    linarith
  have hK_le : t * phiAux 1 A ((r + a) / (1 + a * r)) + (1 - t) * a ≤ 1 := by
    have hdiv : P a / ((1 + a * r) ^ 2 * (1 - 2 * r)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hP_nonpos hdenK_pos.le
    linarith [hK_id]
  exact hstep1.trans (hstep2.trans hK_le)

end ConvexDerivBohr

end Papers.arxiv_2502_02828
