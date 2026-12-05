module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Papers.arxiv_2510_22428.HeteroclinicRef

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Moment Perturbation Bounds for `fPert`

Uniform $O(p_1 + R)$ comparison bounds between the normalized moments
$(A, B, C, \theta)$ of `fPert p₁ p₂ u` and `fRef` (`arXiv:2510.22428`).

## Main declarations
- `normMomentA_fPert_sub_fRef_le`, `normMomentB_fPert_sub_fRef_le`,
  `normMomentC_fPert_sub_fRef_le`: uniform $O(p_1 + R)$ moment bounds on $(0, \infty)$.
- `theta_fPert_sub_fRef_le`, `theta_fPert_bounds`: uniform $O(p_1 + R)$ proximity of $\theta$ to
  $\theta_{\mathrm{ref}}$ and $[1/4, 3/4]$ enclosure for $p_1 + R \le 1/5000$.
-/

public section

namespace Papers.arxiv_2510_22428

open Filter MeasureTheory Set
open scoped Topology

/-- Explicit factored formula for the rescaled shape $g_a(s)$ of `fPert p₁ p₂ u` for
$a, s > 0$. -/
lemma rescaledShape_fPert_eq {p₁ p₂ a s : ℝ} {u : ℝ → ℝ}
    (ha : 0 < a) (hs : 0 < s) :
    rescaledShape (fPert p₁ p₂ u) a s =
      s ^ p₁ * ((1 + a * s) / (1 + a)) ^ (p₂ - p₁) *
        Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) := by
  rw [rescaledShape_def, fPert_def, fPert_def, fBase_def, fBase_def]
  have h_pow1 : (a * s) ^ p₁ / a ^ p₁ = s ^ p₁ := by
    rw [Real.mul_rpow ha.le hs.le]; field_simp [(Real.rpow_pos_of_pos ha p₁).ne']
  have h_pow2 : (1 + a * s) ^ (p₂ - p₁) / (1 + a) ^ (p₂ - p₁) =
      ((1 + a * s) / (1 + a)) ^ (p₂ - p₁) :=
    (Real.div_rpow (by nlinarith) (by linarith) (p₂ - p₁)).symm
  have h_exp : Real.exp (wFn (a * s) * u (Real.log (a * s))) / Real.exp (wFn a * u (Real.log a)) =
      Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) :=
    (Real.exp_sub _ _).symm
  calc (a * s) ^ p₁ * (1 + a * s) ^ (p₂ - p₁) * Real.exp (wFn (a * s) * u (Real.log (a * s))) /
        (a ^ p₁ * (1 + a) ^ (p₂ - p₁) * Real.exp (wFn a * u (Real.log a)))
      = ((a * s) ^ p₁ / a ^ p₁) * ((1 + a * s) ^ (p₂ - p₁) / (1 + a) ^ (p₂ - p₁)) *
          (Real.exp (wFn (a * s) * u (Real.log (a * s))) /
            Real.exp (wFn a * u (Real.log a))) := by ring
    _ = s ^ p₁ * ((1 + a * s) / (1 + a)) ^ (p₂ - p₁) *
          Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) := by
      rw [h_pow1, h_pow2, h_exp]

/-- Interval integrability of $s \mapsto g_a(s)$ on $[0, 1]$ for `fPert p₁ p₂ u`. -/
lemma integrable_rescaledShape_fPert {p₁ R : ℝ} (p₂ : ℝ) {u : ℝ → ℝ}
    (hp1 : 0 < p₁) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R) {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun s ↦ rescaledShape (fPert p₁ p₂ u) a s) volume 0 1 := by
  have hc : ContinuousOn (fun s ↦ rescaledShape (fPert p₁ p₂ u) a s) (Ioi 0) := by
    intro s hs
    have hmul : ContinuousAt (fun t : ℝ ↦ a * t) s := continuousAt_const.mul continuousAt_id
    have hc1 : ContinuousAt (fPert p₁ p₂ u) (a * s) :=
      (continuousOn_fPert hu_cont).continuousAt (isOpen_Ioi.mem_nhds (mul_pos ha hs))
    exact ((hc1.comp hmul).div_const _).continuousWithinAt
  have h0 : Tendsto (fun s ↦ rescaledShape (fPert p₁ p₂ u) a s) (nhdsWithin 0 (Ioi 0)) (nhds 0)
    := by
    have hmul : Tendsto (fun s : ℝ ↦ a * s) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hmul0 : Tendsto (fun s : ℝ ↦ a * s) (nhds 0) (nhds (a * 0)) :=
          tendsto_const_nhds.mul (continuousAt_id : ContinuousAt (fun s : ℝ ↦ s) 0).tendsto
        rw [mul_zero] at hmul0
        exact hmul0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ mul_pos ha hs
    simpa [rescaledShape_def] using
      ((tendsto_fPert_zero hp1 hu).comp hmul).div_const (fPert p₁ p₂ u a)
  exact intervalIntegrable_of_continuousOn_Ioi hc h0 (by norm_num)

/-- Interval integrability of $s \mapsto g_a(s)^2$ on $[0, 1]$ for `fPert p₁ p₂ u`. -/
lemma integrable_rescaledShape_sq_fPert {p₁ R : ℝ} (p₂ : ℝ) {u : ℝ → ℝ}
    (hp1 : 0 < p₁) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R) {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun s ↦ rescaledShape (fPert p₁ p₂ u) a s ^ 2) volume 0 1 := by
  have hc : ContinuousOn (fun s ↦ rescaledShape (fPert p₁ p₂ u) a s ^ 2) (Ioi 0) := by
    intro s hs
    have hmul : ContinuousAt (fun t : ℝ ↦ a * t) s := continuousAt_const.mul continuousAt_id
    have hc1 : ContinuousAt (fPert p₁ p₂ u) (a * s) :=
      (continuousOn_fPert hu_cont).continuousAt (isOpen_Ioi.mem_nhds (mul_pos ha hs))
    exact (((hc1.comp hmul).div_const _).pow 2).continuousWithinAt
  have h0 : Tendsto (fun s ↦ rescaledShape (fPert p₁ p₂ u) a s ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hmul : Tendsto (fun s : ℝ ↦ a * s) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hmul0 : Tendsto (fun s : ℝ ↦ a * s) (nhds 0) (nhds (a * 0)) :=
          tendsto_const_nhds.mul (continuousAt_id : ContinuousAt (fun s : ℝ ↦ s) 0).tendsto
        rw [mul_zero] at hmul0
        exact hmul0.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ mul_pos ha hs
    simpa [rescaledShape_def] using
      (((tendsto_fPert_zero hp1 hu).comp hmul).div_const (fPert p₁ p₂ u a)).pow 2
  exact intervalIntegrable_of_continuousOn_Ioi hc h0 (by norm_num)

/-- Exponential perturbation difference bound
$|\exp(w(x) u(\log x) - w(y) u(\log y)) - 1| \le 2R$. -/
lemma abs_exp_diff_le {x y R : ℝ} {u : ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hR : R ≤ 1 / 200) (hu : ∀ τ, |u τ| ≤ R) :
    |Real.exp (wFn x * u (Real.log x) - wFn y * u (Real.log y)) - 1| ≤ 2 * R := by
  have h1 : |wFn x * u (Real.log x)| ≤ R / 2 := by
    rw [abs_mul, abs_of_nonneg (wFn_pos hx).le]
    linarith [mul_le_mul (wFn_le_half hx.le) (hu (Real.log x)) (abs_nonneg _) (by norm_num)]
  have h2 : |wFn y * u (Real.log y)| ≤ R / 2 := by
    rw [abs_mul, abs_of_nonneg (wFn_pos hy).le]
    linarith [mul_le_mul (wFn_le_half hy.le) (hu (Real.log y)) (abs_nonneg _) (by norm_num)]
  have hbd : |wFn x * u (Real.log x) - wFn y * u (Real.log y)| ≤ R :=
    (abs_sub _ _).trans (by linarith)
  exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)

/-- Doubled exponential perturbation difference bound
$|\exp(2(w(x) u(\log x) - w(y) u(\log y))) - 1| \le 4R$. -/
lemma abs_exp_two_diff_le {x y R : ℝ} {u : ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y) (hR : R ≤ 1 / 200) (hu : ∀ τ, |u τ| ≤ R) :
    |Real.exp (2 * (wFn x * u (Real.log x) - wFn y * u (Real.log y))) - 1| ≤ 4 * R := by
  have h1 : |wFn x * u (Real.log x)| ≤ R / 2 := by
    rw [abs_mul, abs_of_nonneg (wFn_pos hx).le]
    linarith [mul_le_mul (wFn_le_half hx.le) (hu (Real.log x)) (abs_nonneg _) (by norm_num)]
  have h2 : |wFn y * u (Real.log y)| ≤ R / 2 := by
    rw [abs_mul, abs_of_nonneg (wFn_pos hy).le]
    linarith [mul_le_mul (wFn_le_half hy.le) (hu (Real.log y)) (abs_nonneg _) (by norm_num)]
  have hbd : |2 * (wFn x * u (Real.log x) - wFn y * u (Real.log y))| ≤ 2 * R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_sub (wFn x * u (Real.log x)) (wFn y * u (Real.log y))]
  exact (Real.abs_exp_sub_one_le (by linarith)).trans (by linarith)

/-- Closed-form evaluation $\int_0^1 ((1 - s^p) + c)\,ds = p/(p + 1) + c$ for $p > 0$. -/
lemma integral_one_sub_rpow_add_const {p c : ℝ} (hp : 0 < p) :
    ∫ s in (0 : ℝ)..1, ((1 - s ^ p) + c) = p / (p + 1) + c := by
  have hi : IntervalIntegrable (fun s : ℝ ↦ s ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hi) intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const, integral_rpow (Or.inl (by linarith))]
  simp only [Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, smul_eq_mul,
    one_mul]
  field_simp [show p + 1 ≠ 0 by linarith]; ring

private lemma rescaledShape_fPert_sub_fRef_bound {p₁ p₂ R a s : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 200) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR_le : R ≤ 1 / 200) (hu : ∀ τ, |u τ| ≤ R)
    (ha : 0 < a) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |rescaledShape (fPert p₁ p₂ u) a s - rescaledShape fRef a s| ≤
      (1 - s ^ p₁) + (22 * p₁ + 2 * R) := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  set z : ℝ := (1 + a * s) / (1 + a)
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by dsimp [z]; rw [div_le_one (by linarith)]; nlinarith
  have hz_eq : rescaledShape fRef a s = z := by rw [rescaledShape_def, fRef_def, fRef_def]
  set ε : ℝ := 1 - (p₂ - p₁)
  have hε0 : 0 ≤ ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; linarith
  have hε_ub : ε ≤ 11 * p₁ := by dsimp [ε]; linarith
  have hsp1 : s ^ p₁ ≤ 1 := Real.rpow_le_one hs0.le hs1.le hp1_pos.le
  have hz_pow1 : z ^ (1 - ε) ≤ 1 := Real.rpow_le_one hz0.le hz1 (by linarith)
  have hzr := rpow_sub_self_le hz0 hz1 hε0 hε1
  have hbase_bd : |s ^ p₁ * z ^ (1 - ε) - z| ≤ (1 - s ^ p₁) + 2 * ε := by
    calc |s ^ p₁ * z ^ (1 - ε) - z|
        = |-(1 - s ^ p₁) * z ^ (1 - ε) + (z ^ (1 - ε) - z)| := by congr 1; ring
      _ ≤ |-(1 - s ^ p₁) * z ^ (1 - ε)| + |z ^ (1 - ε) - z| := abs_add_le _ _
      _ = (1 - s ^ p₁) * z ^ (1 - ε) + (z ^ (1 - ε) - z) := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by linarith),
            abs_of_nonneg (Real.rpow_pos_of_pos hz0 (1 - ε)).le, abs_of_nonneg hzr.1]
      _ ≤ (1 - s ^ p₁) * 1 + 2 * ε := by gcongr; exact hzr.2
      _ = (1 - s ^ p₁) + 2 * ε := by ring
  have h_base1 : s ^ p₁ * z ^ (1 - ε) ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_pos_of_pos hz0 (1 - ε)).le hsp1).trans hz_pow1
  rw [rescaledShape_fPert_eq ha hs0, hz_eq, show p₂ - p₁ = 1 - ε by dsimp [ε]; ring]
  set E := Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a))
  have hE : |E - 1| ≤ 2 * R := abs_exp_diff_le (mul_pos ha hs0) ha hR_le hu
  calc |s ^ p₁ * z ^ (1 - ε) * E - z|
      = |s ^ p₁ * z ^ (1 - ε) * (E - 1) + (s ^ p₁ * z ^ (1 - ε) - z)| := by congr 1; ring
    _ ≤ |s ^ p₁ * z ^ (1 - ε)| * |E - 1| + |s ^ p₁ * z ^ (1 - ε) - z| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * (2 * R) + ((1 - s ^ p₁) + 2 * ε) := by
        gcongr
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs0 p₁).le
          (Real.rpow_pos_of_pos hz0 (1 - ε)).le)]
        exact h_base1
    _ ≤ (1 - s ^ p₁) + (22 * p₁ + 2 * R) := by linarith

/-- Uniform $O(p_1 + R)$ proximity bound $|A(f_u, a) - A(f_{\mathrm{ref}}, a)| \le 25(p_1 + R)$
for $a > 0$. -/
theorem normMomentA_fPert_sub_fRef_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 200) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR_le : R ≤ 1 / 200) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    |normMomentA (fPert p₁ p₂ u) a - normMomentA fRef a| ≤ 25 * (p₁ + R) := by
  have hi_u := integrable_rescaledShape_fPert p₂ hp1_pos hu_cont hu ha
  have hi_ref : IntervalIntegrable (fun s ↦ rescaledShape fRef a s) volume 0 1 := by
    have hc : Continuous (fun s ↦ rescaledShape fRef a s) := by
      simp_rw [rescaledShape_def, fRef_def]; fun_prop
    exact hc.intervalIntegrable 0 1
  rw [normMomentA_def, normMomentA_def, ← intervalIntegral.integral_sub hi_u hi_ref]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have hi_bd : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ p₁) + (22 * p₁ + 2 * R)) volume 0 1 :=
    (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_rpow' (by linarith))).add
      intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
    (hi_u.sub hi_ref).abs hi_bd ?_).trans ?_
  · intro s hs
    exact rescaledShape_fPert_sub_fRef_bound hp1_pos hp1_le hp2_low hp2_lt hR_le hu ha hs
  · rw [integral_one_sub_rpow_add_const hp1_pos]
    have hp_div : p₁ / (p₁ + 1) ≤ p₁ := div_le_self hp1_pos.le (by linarith)
    have hR0 : 0 ≤ R := (abs_nonneg (u 0)).trans (hu 0)
    linarith only [hp_div, hp1_pos, hR0]

/-- Uniform $O(p_1 + R)$ proximity bound $|B(f_u, a) - B(f_{\mathrm{ref}}, a)| \le 25(p_1 + R)$
for $a > 0$. -/
theorem normMomentB_fPert_sub_fRef_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 200) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR_le : R ≤ 1 / 200) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    |normMomentB (fPert p₁ p₂ u) a - normMomentB fRef a| ≤ 25 * (p₁ + R) := by
  have hi_u : IntervalIntegrable (fun s ↦ s * rescaledShape (fPert p₁ p₂ u) a s) volume 0 1 := by
    have heq : (fun s : ℝ ↦ s * rescaledShape (fPert p₁ p₂ u) a s) =
        fun s ↦ rescaledShape (fPert p₁ p₂ u) a s * s := by ext s; ring
    rw [heq]
    exact (integrable_rescaledShape_fPert p₂ hp1_pos hu_cont hu ha).mul_continuousOn
      continuous_id.continuousOn
  have hi_ref : IntervalIntegrable (fun s ↦ s * rescaledShape fRef a s) volume 0 1 := by
    have hc : Continuous (fun s ↦ s * rescaledShape fRef a s) := by
      simp_rw [rescaledShape_def, fRef_def]; fun_prop
    exact hc.intervalIntegrable 0 1
  rw [normMomentB_def, normMomentB_def, ← intervalIntegral.integral_sub hi_u hi_ref]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have hi_bd : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ p₁) + (22 * p₁ + 2 * R)) volume 0 1 :=
    (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_rpow' (by linarith))).add
      intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
    (hi_u.sub hi_ref).abs hi_bd ?_).trans ?_
  · intro s hs
    have hsub : s * rescaledShape (fPert p₁ p₂ u) a s - s * rescaledShape fRef a s =
        s * (rescaledShape (fPert p₁ p₂ u) a s - rescaledShape fRef a s) := by ring
    rw [hsub, abs_mul, abs_of_pos hs.1]
    calc s * |rescaledShape (fPert p₁ p₂ u) a s - rescaledShape fRef a s|
        ≤ 1 * ((1 - s ^ p₁) + (22 * p₁ + 2 * R)) := by
          gcongr
          · exact hs.2.le
          · exact rescaledShape_fPert_sub_fRef_bound hp1_pos hp1_le hp2_low hp2_lt
              hR_le hu ha hs
      _ = (1 - s ^ p₁) + (22 * p₁ + 2 * R) := one_mul _
  · rw [integral_one_sub_rpow_add_const hp1_pos]
    have hp_div : p₁ / (p₁ + 1) ≤ p₁ := div_le_self hp1_pos.le (by linarith)
    have hR0 : 0 ≤ R := (abs_nonneg (u 0)).trans (hu 0)
    linarith only [hp_div, hp1_pos, hR0]

private lemma rescaledShape_sq_fPert_sub_fRef_bound {p₁ p₂ R a s : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 200) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR_le : R ≤ 1 / 200) (hu : ∀ τ, |u τ| ≤ R)
    (ha : 0 < a) (hs : s ∈ Ioo (0 : ℝ) 1) :
    |rescaledShape (fPert p₁ p₂ u) a s ^ 2 - rescaledShape fRef a s ^ 2| ≤
      (1 - s ^ (2 * p₁)) + (44 * p₁ + 4 * R) := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  set z : ℝ := (1 + a * s) / (1 + a)
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 := by dsimp [z]; rw [div_le_one (by linarith)]; nlinarith
  have hz_eq : rescaledShape fRef a s = z := by rw [rescaledShape_def, fRef_def, fRef_def]
  set ε : ℝ := 1 - (p₂ - p₁)
  have hε0 : 0 ≤ ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 1 / 2 := by dsimp [ε]; linarith
  have hε_ub : ε ≤ 11 * p₁ := by dsimp [ε]; linarith
  have hz_pow1 : z ^ (1 - ε) ≤ 1 := Real.rpow_le_one hz0.le hz1 (by linarith)
  have hzr := rpow_sub_self_le hz0 hz1 hε0 hε1
  have hz_sq_eq : z ^ (2 * (1 - ε)) = (z ^ (1 - ε)) ^ 2 := by
    rw [← Real.rpow_natCast (z ^ (1 - ε)) 2, ← Real.rpow_mul hz0.le]; congr 1; ring
  have hzd : z ^ (2 * (1 - ε)) - z ^ 2 = (z ^ (1 - ε) + z) * (z ^ (1 - ε) - z) := by
    rw [hz_sq_eq]; ring
  have hz_sq_nonneg : 0 ≤ z ^ (2 * (1 - ε)) - z ^ 2 := by
    rw [hzd]; exact mul_nonneg (by linarith [(Real.rpow_pos_of_pos hz0 (1 - ε)).le]) hzr.1
  have hz_sq_le : z ^ (2 * (1 - ε)) - z ^ 2 ≤ 4 * ε := by
    rw [hzd]; nlinarith [hz_pow1, hzr.2]
  have hpow2_le : z ^ (2 * (1 - ε)) ≤ 1 := by
    rw [hz_sq_eq, sq]
    exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos hz0 (1 - ε)).le hz_pow1).trans hz_pow1
  have hbase_sq : |s ^ (2 * p₁) * z ^ (2 * (1 - ε)) - z ^ 2| ≤ (1 - s ^ (2 * p₁)) + 4 * ε := by
    have hs2p_le : s ^ (2 * p₁) ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by linarith)
    calc |s ^ (2 * p₁) * z ^ (2 * (1 - ε)) - z ^ 2|
        = |-(1 - s ^ (2 * p₁)) * z ^ (2 * (1 - ε)) + (z ^ (2 * (1 - ε)) - z ^ 2)| := by
            congr 1; ring
      _ ≤ |-(1 - s ^ (2 * p₁)) * z ^ (2 * (1 - ε))| + |z ^ (2 * (1 - ε)) - z ^ 2| :=
          abs_add_le _ _
      _ = (1 - s ^ (2 * p₁)) * z ^ (2 * (1 - ε)) + (z ^ (2 * (1 - ε)) - z ^ 2) := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by linarith),
            abs_of_nonneg (Real.rpow_pos_of_pos hz0 (2 * (1 - ε))).le, abs_of_nonneg hz_sq_nonneg]
      _ ≤ (1 - s ^ (2 * p₁)) * 1 + 4 * ε := by gcongr
      _ = (1 - s ^ (2 * p₁)) + 4 * ε := by ring
  rw [rescaledShape_fPert_eq ha hs0, hz_eq, show p₂ - p₁ = 1 - ε by dsimp [ε]; ring]
  set t_exp := wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)
  set E2 := Real.exp (2 * t_exp)
  have hE2_eq : Real.exp t_exp ^ 2 = E2 := by rw [sq, ← Real.exp_add, ← two_mul]
  have h_sq_eq : (s ^ p₁ * z ^ (1 - ε) * Real.exp t_exp) ^ 2 =
      s ^ (2 * p₁) * z ^ (2 * (1 - ε)) * E2 := by
    rw [mul_pow, mul_pow, hE2_eq, ← Real.rpow_natCast (s ^ p₁) 2, ← Real.rpow_mul hs0.le,
      ← Real.rpow_natCast (z ^ (1 - ε)) 2, ← Real.rpow_mul hz0.le]
    congr 2 <;> ring_nf
  rw [h_sq_eq]
  have h_b1 : s ^ (2 * p₁) * z ^ (2 * (1 - ε)) ≤ 1 :=
    (mul_le_of_le_one_left (Real.rpow_pos_of_pos hz0 (2 * (1 - ε))).le
      (Real.rpow_le_one hs0.le hs1.le (by linarith))).trans hpow2_le
  have hE2 : |E2 - 1| ≤ 4 * R := abs_exp_two_diff_le (mul_pos ha hs0) ha hR_le hu
  calc |s ^ (2 * p₁) * z ^ (2 * (1 - ε)) * E2 - z ^ 2|
      = |s ^ (2 * p₁) * z ^ (2 * (1 - ε)) * (E2 - 1) +
          (s ^ (2 * p₁) * z ^ (2 * (1 - ε)) - z ^ 2)| := by congr 1; ring
    _ ≤ |s ^ (2 * p₁) * z ^ (2 * (1 - ε))| * |E2 - 1| +
          |s ^ (2 * p₁) * z ^ (2 * (1 - ε)) - z ^ 2| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * (4 * R) + ((1 - s ^ (2 * p₁)) + 4 * ε) := by
        gcongr
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs0 (2 * p₁)).le
          (Real.rpow_pos_of_pos hz0 (2 * (1 - ε))).le)]
        exact h_b1
    _ ≤ (1 - s ^ (2 * p₁)) + (44 * p₁ + 4 * R) := by linarith

/-- Uniform $O(p_1 + R)$ proximity bound $|C(f_u, a) - C(f_{\mathrm{ref}}, a)| \le 50(p_1 + R)$
for $a > 0$. -/
theorem normMomentC_fPert_sub_fRef_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp1_le : p₁ ≤ 1 / 200) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR_le : R ≤ 1 / 200) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    |normMomentC (fPert p₁ p₂ u) a - normMomentC fRef a| ≤ 50 * (p₁ + R) := by
  have hi_u := integrable_rescaledShape_sq_fPert p₂ hp1_pos hu_cont hu ha
  have hi_ref : IntervalIntegrable (fun s ↦ rescaledShape fRef a s ^ 2) volume 0 1 := by
    have hc : Continuous (fun s ↦ rescaledShape fRef a s ^ 2) := by
      simp_rw [rescaledShape_def, fRef_def]; fun_prop
    exact hc.intervalIntegrable 0 1
  rw [normMomentC_def, normMomentC_def, ← intervalIntegral.integral_sub hi_u hi_ref]
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  have hi_bd : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * p₁)) + (44 * p₁ + 4 * R))
      volume 0 1 :=
    (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_rpow' (by linarith))).add
      intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
    (hi_u.sub hi_ref).abs hi_bd ?_).trans ?_
  · intro s hs
    exact rescaledShape_sq_fPert_sub_fRef_bound hp1_pos hp1_le hp2_low hp2_lt hR_le hu ha hs
  · rw [integral_one_sub_rpow_add_const (by linarith : 0 < 2 * p₁)]
    have hp_div : (2 * p₁) / (2 * p₁ + 1) ≤ 2 * p₁ := div_le_self (by linarith) (by linarith)
    have hR0 : 0 ≤ R := (abs_nonneg (u 0)).trans (hu 0)
    linarith only [hp_div, hp1_pos, hR0]

/-- Uniform enclosures on $(0, \infty)$ for the reference moments $A, B, C, \theta$ of
$f_{\mathrm{ref}}(x) = 1 + x$. -/
lemma fRef_moment_bounds {a : ℝ} (ha : 0 < a) :
    (1 / 2 ≤ normMomentA fRef a ∧ normMomentA fRef a ≤ 1) ∧
    (1 / 3 ≤ normMomentB fRef a ∧ normMomentB fRef a ≤ 1 / 2) ∧
    (1 / 3 ≤ normMomentC fRef a ∧ normMomentC fRef a ≤ 1) ∧
    (1 / 2 ≤ theta fRef a ∧ theta fRef a ≤ 2 / 3) := by
  rw [normMomentA_fRef ha, normMomentB_fRef ha, normMomentC_fRef ha, theta_fRef ha]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_one (by positivity)]; nlinarith
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

/-- Uniform $O(p_1 + R)$ proximity bound
$|\theta(f_u, a) - \theta(f_{\mathrm{ref}}, a)| \le 250(p_1 + R)$ for $a > 0$. -/
theorem theta_fPert_sub_fRef_le {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    |theta (fPert p₁ p₂ u) a - theta fRef a| ≤ 250 * (p₁ + R) := by
  have hp1_le : p₁ ≤ 1 / 200 := by linarith only [hr, hR0]
  have hR_le : R ≤ 1 / 200 := by linarith only [hr, hp1_pos]
  have hA := normMomentA_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have hB := normMomentB_fPert_sub_fRef_le hp1_pos hp1_le hp2_low hp2_lt hR_le hu_cont hu ha
  have href := fRef_moment_bounds ha
  set A := normMomentA (fPert p₁ p₂ u) a; set B := normMomentB (fPert p₁ p₂ u) a
  set Ar := normMomentA fRef a; set Br := normMomentB fRef a
  have hA_lo : 2 / 5 ≤ A := by linarith [(abs_le.mp hA).1, href.1.1]
  have hAr_pos : 0 < Ar := by linarith [href.1.1]
  have hA_pos : 0 < A := by linarith
  rw [theta_def, theta_def]
  have heq : B / A - Br / Ar = ((B - Br) * Ar + Br * (Ar - A)) / (A * Ar) := by
    field_simp [hA_pos.ne', hAr_pos.ne']; ring
  rw [heq, abs_div, abs_of_pos (mul_pos hA_pos hAr_pos), div_le_iff₀ (mul_pos hA_pos hAr_pos)]
  have hnum : |(B - Br) * Ar + Br * (Ar - A)| ≤ 38 * (p₁ + R) := by
    calc |(B - Br) * Ar + Br * (Ar - A)|
        ≤ |B - Br| * |Ar| + |Br| * |Ar - A| := by
          simpa [abs_mul] using abs_add_le ((B - Br) * Ar) (Br * (Ar - A))
      _ ≤ (25 * (p₁ + R)) * 1 + (1 / 2) * (25 * (p₁ + R)) := by
          gcongr
          · rw [abs_of_pos hAr_pos]; exact href.1.2
          · rw [abs_of_nonneg (by linarith [href.2.1.1])]; exact href.2.1.2
          · rw [abs_sub_comm]; exact hA
      _ ≤ 38 * (p₁ + R) := by linarith
  have hden : (1 / 5 : ℝ) ≤ A * Ar := by nlinarith [href.1.1]
  calc |(B - Br) * Ar + Br * (Ar - A)| ≤ 38 * (p₁ + R) := hnum
    _ ≤ 250 * (p₁ + R) * (1 / 5) := by linarith only [hp1_pos, hR0]
    _ ≤ 250 * (p₁ + R) * (A * Ar) := by gcongr

/-- Uniform enclosure $1/4 \le \theta(f_u, a) \le 3/4$ for all $a > 0$ when
$p_1 + R \le 1/5000$. -/
theorem theta_fPert_bounds {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hR0 : 0 ≤ R) (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    1 / 4 ≤ theta (fPert p₁ p₂ u) a ∧ theta (fPert p₁ p₂ u) a ≤ 3 / 4 := by
  have hth := theta_fPert_sub_fRef_le hp1_pos hp2_low hp2_lt hR0 hr hu_cont hu ha
  have href := (fRef_moment_bounds ha).2.2.2
  rw [abs_le] at hth; constructor <;> linarith

/-- Continuity of the weight ratio $s \mapsto w(as)/w(a)$ on $[0, 1]$ for $a > 0$. -/
lemma continuousOn_wFn_ratio {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun s ↦ wFn (a * s) / wFn a) (uIcc 0 1) := by
  rw [uIcc_of_le (by norm_num)]
  have h1 : ContinuousOn (fun s : ℝ ↦ Real.sqrt (a * s) / (1 + a * s) / wFn a) (Icc 0 1) :=
    ((continuous_const.mul continuous_id).sqrt.continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun s hs ↦ by
        change 1 + a * s ≠ 0
        have := mul_nonneg ha.le hs.1
        linarith)).div_const _
  exact h1.congr (fun s _ ↦ by simp [wFn_def])

/-- Uniform $O(p_1 + R)$ weighted $L^1$ bounds on $[0, 1]$ comparing $g_a(s) w(as)/w(a)$ and
$g_a(s)^2 w(as)/w(a)$ against their reference limits. -/
lemma weighted_shape_integral_bounds {p₁ p₂ R : ℝ} {u : ℝ → ℝ}
    (hp1_pos : 0 < p₁) (hp2_low : 1 - 10 * p₁ < p₂) (hp2_lt : p₂ < 1)
    (hr : p₁ + R ≤ 1 / 5000) (hu_cont : Continuous u) (hu : ∀ τ, |u τ| ≤ R)
    {a : ℝ} (ha : 0 < a) :
    (∫ s in (0 : ℝ)..1,
      |rescaledShape (fPert p₁ p₂ u) a s * (wFn (a * s) / wFn a) - Real.sqrt s| ≤
      15 * (p₁ + R)) ∧
    (∫ s in (0 : ℝ)..1,
      |rescaledShape (fPert p₁ p₂ u) a s ^ 2 * (wFn (a * s) / wFn a) -
        rescaledShape fRef a s * Real.sqrt s| ≤ 50 * (p₁ + R)) := by
  have hR0 : 0 ≤ R := (abs_nonneg (u 0)).trans (hu 0)
  have hp1_le : p₁ ≤ 1 / 200 := by linarith only [hr, hR0]
  have hR_le : R ≤ 1 / 200 := by linarith only [hr, hp1_pos]
  set ε : ℝ := 1 - (p₂ - p₁)
  have hε0 : 0 ≤ ε := by dsimp [ε]; linarith
  have hε1 : ε ≤ 11 * p₁ := by dsimp [ε]; linarith
  have hp_eq : p₂ - p₁ = 1 - ε := by dsimp [ε]; ring
  have hw_ratio : ∀ {s : ℝ}, 0 < s → wFn (a * s) / wFn a =
      Real.sqrt s * ((1 + a) / (1 + a * s)) := fun {s} hs ↦ by
    rw [wFn_def, wFn_def, Real.sqrt_mul ha.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (by linarith : (0 : ℝ) < 1 + a).ne',
      (by nlinarith : (0 : ℝ) < 1 + a * s).ne']
  have hW_pt : ∀ s ∈ Ioo (0 : ℝ) 1,
      |rescaledShape (fPert p₁ p₂ u) a s * (wFn (a * s) / wFn a) - Real.sqrt s| ≤
        (s ^ (1 / 2 - ε) - s ^ (p₁ + 1 / 2)) + 2 * R := by
    intro s hs
    have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2
    set z : ℝ := (1 + a * s) / (1 + a)
    have hsz : s ≤ z := by dsimp [z]; rw [le_div_iff₀ (by linarith)]; nlinarith [hs1.le]
    have hz1 : z ≤ 1 := by dsimp [z]; rw [div_le_one (by linarith)]; nlinarith
    have hz0 : 0 < z := lt_of_lt_of_le hs0 hsz
    have h_mul : rescaledShape (fPert p₁ p₂ u) a s * (wFn (a * s) / wFn a) =
        s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) *
          Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) := by
      rw [rescaledShape_fPert_eq ha hs0, hw_ratio hs0, hp_eq, Real.sqrt_eq_rpow]
      have hz_inv : z ^ (1 - ε) * ((1 + a) / (1 + a * s)) = z ^ (-ε) := by
        have hz_eq_inv : (1 + a) / (1 + a * s) = z⁻¹ := by dsimp [z]; rw [inv_div]
        rw [hz_eq_inv, ← Real.rpow_neg_one z, ← Real.rpow_add hz0]; congr 1; ring
      calc s ^ p₁ * z ^ (1 - ε) *
            Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) *
            (s ^ (1 / 2 : ℝ) * ((1 + a) / (1 + a * s)))
          = (s ^ p₁ * s ^ (1 / 2 : ℝ)) * (z ^ (1 - ε) * ((1 + a) / (1 + a * s))) *
              Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) := by ring
        _ = s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) *
              Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)) := by
          rw [← Real.rpow_add hs0, hz_inv]
    have hW0_lo : s ^ (p₁ + 1 / 2 : ℝ) ≤ s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) :=
      le_mul_of_one_le_right (Real.rpow_pos_of_pos hs0 _).le
        (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1 (by linarith))
    have hW0_hi : s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) ≤ s ^ (1 / 2 - ε) := by
      have hz_le_s : z ^ (-ε) ≤ s ^ (-ε) := Real.rpow_le_rpow_of_nonpos hs0 hsz (by linarith)
      have hsp_le : s ^ (p₁ + 1 / 2 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le (by linarith)
      calc s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε)
          ≤ s ^ (1 / 2 : ℝ) * s ^ (-ε) := by gcongr
        _ = s ^ (1 / 2 - ε) := by rw [← Real.rpow_add hs0, sub_eq_add_neg]
    have hW0_le1 : s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) ≤ 1 :=
      hW0_hi.trans (Real.rpow_le_one hs0.le hs1.le (by linarith))
    have h_sqrt_lo : s ^ (p₁ + 1 / 2 : ℝ) ≤ Real.sqrt s := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le (by linarith)
    have h_sqrt_hi : Real.sqrt s ≤ s ^ (1 / 2 - ε) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le (by linarith)
    have h_diff0 : |s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) - Real.sqrt s| ≤
        s ^ (1 / 2 - ε) - s ^ (p₁ + 1 / 2 : ℝ) := by rw [abs_le]; constructor <;> linarith
    have hE := abs_exp_diff_le (mul_pos ha hs0) ha hR_le hu
    rw [h_mul]
    set E := Real.exp (wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a))
    calc |s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) * E - Real.sqrt s|
        = |s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) * (E - 1) +
            (s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) - Real.sqrt s)| := by congr 1; ring
      _ ≤ |s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε)| * |E - 1| +
            |s ^ (p₁ + 1 / 2 : ℝ) * z ^ (-ε) - Real.sqrt s| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (2 * R) + (s ^ (1 / 2 - ε) - s ^ (p₁ + 1 / 2 : ℝ)) := by
          gcongr
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs0 _).le
            (Real.rpow_pos_of_pos hz0 _).le)]
          exact hW0_le1
      _ = (s ^ (1 / 2 - ε) - s ^ (p₁ + 1 / 2 : ℝ)) + 2 * R := by ring
  have hQ_pt : ∀ s ∈ Ioo (0 : ℝ) 1,
      |rescaledShape (fPert p₁ p₂ u) a s ^ 2 * (wFn (a * s) / wFn a) -
        rescaledShape fRef a s * Real.sqrt s| ≤ (1 - s ^ (2 * p₁)) + (4 * ε + 4 * R) := by
    intro s hs
    have hs0 : 0 < s := hs.1; have hs1 : s < 1 := hs.2
    set z : ℝ := (1 + a * s) / (1 + a)
    have hz0 : 0 < z := by positivity
    have hz1 : z ≤ 1 := by dsimp [z]; rw [div_le_one (by linarith)]; nlinarith
    have hz_eq : rescaledShape fRef a s = z := by rw [rescaledShape_def, fRef_def, fRef_def]
    set t_exp := wFn (a * s) * u (Real.log (a * s)) - wFn a * u (Real.log a)
    set E2 := Real.exp (2 * t_exp)
    have hE2_eq : Real.exp t_exp ^ 2 = E2 := by rw [sq, ← Real.exp_add, ← two_mul]
    have h_mul : rescaledShape (fPert p₁ p₂ u) a s ^ 2 * (wFn (a * s) / wFn a) =
        s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) * E2 := by
      rw [rescaledShape_fPert_eq ha hs0, hw_ratio hs0, hp_eq, Real.sqrt_eq_rpow, mul_pow, mul_pow,
        hE2_eq]
      have h1 : (s ^ p₁) ^ 2 * s ^ (1 / 2 : ℝ) = s ^ (2 * p₁ + 1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast (s ^ p₁) 2, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
        congr 1; ring
      have h2 : (z ^ (1 - ε)) ^ 2 * ((1 + a) / (1 + a * s)) = z ^ (1 - 2 * ε) := by
        have hz_inv : (1 + a) / (1 + a * s) = z⁻¹ := by dsimp [z]; rw [inv_div]
        rw [← Real.rpow_natCast (z ^ (1 - ε)) 2, ← Real.rpow_mul hz0.le, hz_inv,
          ← Real.rpow_neg_one z, ← Real.rpow_add hz0]
        congr 1; ring
      calc (s ^ p₁) ^ 2 * (z ^ (1 - ε)) ^ 2 * E2 * (s ^ (1 / 2 : ℝ) * ((1 + a) / (1 + a * s)))
          = ((s ^ p₁) ^ 2 * s ^ (1 / 2 : ℝ)) *
              ((z ^ (1 - ε)) ^ 2 * ((1 + a) / (1 + a * s))) * E2 := by ring
        _ = s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) * E2 := by rw [h1, h2]
    have hzr := rpow_sub_self_le (ε := 2 * ε) hz0 hz1 (by linarith) (by linarith)
    have hQ0_le1 : s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) ≤ 1 :=
      (mul_le_of_le_one_left (Real.rpow_pos_of_pos hz0 _).le
        (Real.rpow_le_one hs0.le hs1.le (by linarith))).trans
        (Real.rpow_le_one hz0.le hz1 (by linarith))
    have hs_half_le : s ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by norm_num)
    have hQ0_diff : |s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) - z * Real.sqrt s| ≤
        (1 - s ^ (2 * p₁)) + 4 * ε := by
      have heq_sp : s ^ (2 * p₁ + 1 / 2 : ℝ) = s ^ (2 * p₁) * Real.sqrt s := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0]
      rw [heq_sp]
      have hz_pow1 : z ^ (1 - 2 * ε) ≤ 1 := Real.rpow_le_one hz0.le hz1 (by linarith)
      have hs2p1 : s ^ (2 * p₁) ≤ 1 := Real.rpow_le_one hs0.le hs1.le (by linarith)
      have h_abs_in : |-(1 - s ^ (2 * p₁)) * z ^ (1 - 2 * ε) + (z ^ (1 - 2 * ε) - z)| ≤
          (1 - s ^ (2 * p₁)) * z ^ (1 - 2 * ε) + (z ^ (1 - 2 * ε) - z) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith),
          abs_of_nonneg (Real.rpow_pos_of_pos hz0 (1 - 2 * ε)).le, abs_of_nonneg hzr.1]
      calc |s ^ (2 * p₁) * Real.sqrt s * z ^ (1 - 2 * ε) - z * Real.sqrt s|
          = |Real.sqrt s * (-(1 - s ^ (2 * p₁)) * z ^ (1 - 2 * ε) + (z ^ (1 - 2 * ε) - z))| := by
              congr 1; ring
        _ = Real.sqrt s * |-(1 - s ^ (2 * p₁)) * z ^ (1 - 2 * ε) + (z ^ (1 - 2 * ε) - z)| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
        _ ≤ 1 * ((1 - s ^ (2 * p₁)) * z ^ (1 - 2 * ε) + (z ^ (1 - 2 * ε) - z)) := by
            gcongr; rw [Real.sqrt_eq_rpow]; exact hs_half_le
        _ ≤ 1 * ((1 - s ^ (2 * p₁)) * 1 + 2 * (2 * ε)) := by gcongr; exact hzr.2
        _ = (1 - s ^ (2 * p₁)) + 4 * ε := by ring
    have hE2 := abs_exp_two_diff_le (mul_pos ha hs0) ha hR_le hu
    rw [h_mul, hz_eq]
    calc |s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) * E2 - z * Real.sqrt s|
        = |s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) * (E2 - 1) +
            (s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) - z * Real.sqrt s)| := by congr 1; ring
      _ ≤ |s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε)| * |E2 - 1| +
            |s ^ (2 * p₁ + 1 / 2 : ℝ) * z ^ (1 - 2 * ε) - z * Real.sqrt s| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (4 * R) + ((1 - s ^ (2 * p₁)) + 4 * ε) := by
          gcongr
          rw [abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos hs0 _).le
            (Real.rpow_pos_of_pos hz0 _).le)]
          exact hQ0_le1
      _ = (1 - s ^ (2 * p₁)) + (4 * ε + 4 * R) := by ring
  have hcont_w : ContinuousOn (fun s ↦ wFn (a * s) / wFn a) (uIcc 0 1) :=
    continuousOn_wFn_ratio ha
  have hint_W_lhs : IntervalIntegrable (fun s ↦
      |rescaledShape (fPert p₁ p₂ u) a s * (wFn (a * s) / wFn a) - Real.sqrt s|) volume 0 1 :=
    (((integrable_rescaledShape_fPert p₂ hp1_pos hu_cont hu ha).mul_continuousOn hcont_w).sub
      (Real.continuous_sqrt.intervalIntegrable 0 1)).abs
  have hint_Q_lhs : IntervalIntegrable (fun s ↦
      |rescaledShape (fPert p₁ p₂ u) a s ^ 2 * (wFn (a * s) / wFn a) -
        rescaledShape fRef a s * Real.sqrt s|) volume 0 1 := by
    have h2 : Continuous (fun s ↦ rescaledShape fRef a s * Real.sqrt s) := by
      simp_rw [rescaledShape_def, fRef_def]; fun_prop
    exact (((integrable_rescaledShape_sq_fPert p₂ hp1_pos hu_cont hu ha).mul_continuousOn
      hcont_w).sub (h2.intervalIntegrable 0 1)).abs
  constructor
  · have hi_W_bd : IntervalIntegrable (fun s : ℝ ↦
        (s ^ (1 / 2 - ε) - s ^ (p₁ + 1 / 2)) + 2 * R) volume 0 1 :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).add intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      hint_W_lhs hi_W_bd hW_pt).trans ?_
    rw [intervalIntegral.integral_add (g := fun _ ↦ 2 * R)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))) intervalIntegrable_const,
      intervalIntegral.integral_sub
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
    simp only [Real.one_rpow, Real.zero_rpow (by linarith : 1 / 2 - ε + 1 ≠ 0),
      Real.zero_rpow (by linarith : p₁ + 1 / 2 + 1 ≠ 0), sub_zero,
      intervalIntegral.integral_const, smul_eq_mul, one_mul]
    have h_frac : 1 / (1 / 2 - ε + 1) - 1 / (p₁ + 1 / 2 + 1) ≤ p₁ + ε := by
      have hd1 : (1 : ℝ) ≤ 1 / 2 - ε + 1 := by linarith
      have hd2 : (1 : ℝ) ≤ p₁ + 1 / 2 + 1 := by linarith
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      have heq_num : 1 * (p₁ + 1 / 2 + 1) - (1 / 2 - ε + 1) * 1 = p₁ + ε := by ring
      rw [heq_num]
      exact div_le_self (by linarith) (by nlinarith)
    linarith only [h_frac, hε1, hp1_pos, hR0]
  · have hi_Q_bd : IntervalIntegrable (fun s : ℝ ↦
        (1 - s ^ (2 * p₁)) + (4 * ε + 4 * R)) volume 0 1 :=
      (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_rpow'
        (by linarith))).add intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by norm_num)
      hint_Q_lhs hi_Q_bd hQ_pt).trans ?_
    rw [integral_one_sub_rpow_add_const (by linarith : 0 < 2 * p₁)]
    have hp_div : (2 * p₁) / (2 * p₁ + 1) ≤ 2 * p₁ := div_le_self (by linarith) (by linarith)
    linarith only [hp_div, hε1, hp1_pos, hR0]

end Papers.arxiv_2510_22428
