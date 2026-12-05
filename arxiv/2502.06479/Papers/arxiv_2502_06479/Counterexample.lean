module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko Mäkelä,
   "On invex functions with same {\eta} in single and multivalued nonsmooth optimization with
   Clarke's subdifferential", arXiv:2502.06479, https://arxiv.org/abs/2502.06479. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06479.Invexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexample to Common-Kernel Invexity Without Clarke Regularity

Formalization of Example `\ref{2.2.4}` (`main.tex`, lines 399–429):
the two nonsmooth locally Lipschitz functions `f_1, f_2 : ℝ → ℝ` defined by
`f_1(x) = x sin(ln x) + x cos(ln x) + 5x` for `x > 0`, `f_1(x) = 6x` for `x ≤ 0`, and
`f_2(x) = 3 |x|`, satisfy:
1. Both `f_1` and `f_2` are globally Lipschitz (hence locally Lipschitz).
2. At `u = 0`, `∂ f_1(0) = [3, 7]` and `∂ f_2(0) = [-3, 3]`.
3. For every `λ_1, λ_2 ≥ 0`, every stationary point of `λ_1 f_1 + λ_2 f_2` is a global minimum.
4. Yet `f_1` and `f_2` are not invex with respect to any common kernel `η : ℝ → ℝ → ℝ`,
   witnessed at `x = -1/3` and `u = 0`.

## Main declarations

- `Papers.arxiv_2502_06479.counterexampleF1`,
  `Papers.arxiv_2502_06479.counterexampleF2`.
- `Papers.arxiv_2502_06479.lipschitzWith_counterexampleF1`,
  `Papers.arxiv_2502_06479.lipschitzWith_counterexampleF2`.
- `Papers.arxiv_2502_06479.clarkeGradSubdiff_counterexampleF1_zero`,
  `Papers.arxiv_2502_06479.clarkeGradSubdiff_counterexampleF2_zero`.
- `Papers.arxiv_2502_06479.counterexample_stationary_isMinOn`,
  `Papers.arxiv_2502_06479.not_exists_common_eta_counterexample`.

## Source correspondence

- `main.tex` (`\label{2.2.4}`, lines 399–429):
  `counterexampleF1`, `counterexampleF2`, `clarkeGradSubdiff_counterexampleF1_zero`,
  `clarkeGradSubdiff_counterexampleF2_zero`, `counterexample_stationary_isMinOn`,
  `not_exists_common_eta_counterexample`.

## Formalization Notes

None.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology

namespace Papers.arxiv_2502_06479

/-- First function in Example `\ref{2.2.4}`:
`x * sin (log x) + x * cos (log x) + 5 * x` for `x > 0` and `6 * x` for `x ≤ 0`. -/
noncomputable def counterexampleF1 (x : ℝ) : ℝ :=
  if 0 < x then x * Real.sin (Real.log x) + x * Real.cos (Real.log x) + 5 * x else 6 * x

/-- Second function in Example `\ref{2.2.4}`: `3 * |x|`. -/
def counterexampleF2 (x : ℝ) : ℝ :=
  3 * |x|

/-- Formula for `counterexampleF1` on `x > 0`. -/
theorem counterexampleF1_of_pos {x : ℝ} (hx : 0 < x) :
    counterexampleF1 x = x * Real.sin (Real.log x) + x * Real.cos (Real.log x) + 5 * x := by
  simp [counterexampleF1, hx]

/-- Formula for `counterexampleF1` on `x ≤ 0`. -/
theorem counterexampleF1_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    counterexampleF1 x = 6 * x := by
  simp [counterexampleF1, not_lt.2 hx]

/-- Value of `counterexampleF1` at `0`. -/
@[simp] theorem counterexampleF1_zero : counterexampleF1 0 = 0 := by
  simp [counterexampleF1_of_nonpos le_rfl]

/-- Value of `counterexampleF2` at `0`. -/
@[simp] theorem counterexampleF2_zero : counterexampleF2 0 = 0 := by
  simp [counterexampleF2]

/-- Derivative of `counterexampleF1` at `x > 0` is `2 * cos (log x) + 5`. -/
theorem hasDerivAt_counterexampleF1_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt counterexampleF1 (2 * Real.cos (Real.log x) + 5) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hsin : HasDerivAt (fun t ↦ t * Real.sin (Real.log t))
      (1 * Real.sin (Real.log x) + x * (Real.cos (Real.log x) * x⁻¹)) x :=
    (hasDerivAt_id x).mul ((Real.hasDerivAt_sin (Real.log x)).comp x hlog)
  have hcos : HasDerivAt (fun t ↦ t * Real.cos (Real.log t))
      (1 * Real.cos (Real.log x) + x * (-Real.sin (Real.log x) * x⁻¹)) x :=
    (hasDerivAt_id x).mul ((Real.hasDerivAt_cos (Real.log x)).comp x hlog)
  have hlin : HasDerivAt (fun t ↦ 5 * t) 5 x := by
    simpa using (hasDerivAt_id x).const_mul (5 : ℝ)
  have hsum := (hsin.add hcos).add hlin
  have hderiv_eq : (1 * Real.sin (Real.log x) + x * (Real.cos (Real.log x) * x⁻¹)) +
      (1 * Real.cos (Real.log x) + x * (-Real.sin (Real.log x) * x⁻¹)) + 5 =
      2 * Real.cos (Real.log x) + 5 := by
    have hmul : x * (Real.cos (Real.log x) * x⁻¹) = Real.cos (Real.log x) := by
      rw [mul_comm (Real.cos (Real.log x)), ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    have hmul2 : x * (-Real.sin (Real.log x) * x⁻¹) = -Real.sin (Real.log x) := by
      rw [mul_comm (-Real.sin (Real.log x)), ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    rw [hmul, hmul2]
    ring
  rw [hderiv_eq] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact counterexampleF1_of_pos ht

/-- Derivative of `counterexampleF1` at `x < 0` is `6`. -/
theorem hasDerivAt_counterexampleF1_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt counterexampleF1 6 x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 x := by
    simpa using (hasDerivAt_id x).const_mul (6 : ℝ)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact counterexampleF1_of_nonpos ht.le

/-- Continuity of `counterexampleF1` on all of `ℝ`. -/
theorem continuous_counterexampleF1 : Continuous counterexampleF1 := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (hasDerivAt_counterexampleF1_neg hx).continuousAt
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · have hleft : ContinuousWithinAt (fun t : ℝ ↦ 6 * t) (Set.Iio 0) 0 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      exact hleft.congr (fun t ht ↦ counterexampleF1_of_nonpos (le_of_lt ht))
        (by simp [counterexampleF1_zero])
    · have hbound : ∀ t : ℝ, 0 < t →
          |counterexampleF1 t - counterexampleF1 0| ≤ 7 * |t - 0| := by
        intro t ht
        rw [counterexampleF1_of_pos ht, counterexampleF1_zero, sub_zero, sub_zero,
          abs_of_pos ht]
        have h1 : |t * Real.sin (Real.log t) + t * Real.cos (Real.log t) + 5 * t| ≤
            |t * Real.sin (Real.log t)| + |t * Real.cos (Real.log t)| + |5 * t| := by
          linarith [abs_add_le (t * Real.sin (Real.log t) + t * Real.cos (Real.log t)) (5 * t),
            abs_add_le (t * Real.sin (Real.log t)) (t * Real.cos (Real.log t))]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at h1
        nlinarith [Real.abs_sin_le_one (Real.log t), Real.abs_cos_le_one (Real.log t)]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / 7, div_pos hε (by norm_num), fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      linarith [hbound t ht]
  · exact (hasDerivAt_counterexampleF1_pos hx).continuousAt

/-- Mean-value slope bounds for `counterexampleF1`: for every `y < z`,
`3 * (z - y) ≤ counterexampleF1 z - counterexampleF1 y ≤ 7 * (z - y)`. -/
theorem counterexampleF1_slope_bounds {y z : ℝ} (hyz : y < z) :
    3 * (z - y) ≤ counterexampleF1 z - counterexampleF1 y ∧
      counterexampleF1 z - counterexampleF1 y ≤ 7 * (z - y) := by
  have hpos_seg : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      3 * (b - a) ≤ counterexampleF1 b - counterexampleF1 a ∧
        counterexampleF1 b - counterexampleF1 a ≤ 7 * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hab'
    · simp
    · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope counterexampleF1
        (fun x ↦ 2 * Real.cos (Real.log x) + 5) hab' continuous_counterexampleF1.continuousOn
        (fun x hx ↦ hasDerivAt_counterexampleF1_pos (lt_of_le_of_lt ha hx.1))
      have hlo : 3 ≤ 2 * Real.cos (Real.log c) + 5 := by
        linarith [Real.neg_one_le_cos (Real.log c)]
      have hhi : 2 * Real.cos (Real.log c) + 5 ≤ 7 := by
        linarith [Real.cos_le_one (Real.log c)]
      rw [hc_eq] at hlo hhi
      rw [le_div_iff₀ (sub_pos.2 hab')] at hlo
      rw [div_le_iff₀ (sub_pos.2 hab')] at hhi
      exact ⟨hlo, hhi⟩
  have hneg_seg : ∀ a b : ℝ, a ≤ b → b ≤ 0 →
      3 * (b - a) ≤ counterexampleF1 b - counterexampleF1 a ∧
        counterexampleF1 b - counterexampleF1 a ≤ 7 * (b - a) := by
    intro a b hab hb
    rw [counterexampleF1_of_nonpos (hab.trans hb), counterexampleF1_of_nonpos hb]
    constructor <;> linarith
  rcases le_total 0 y with hy | hy
  · exact hpos_seg y z hy hyz.le
  · rcases le_total z 0 with hz | hz
    · exact hneg_seg y z hyz.le hz
    · obtain ⟨h1a, h1b⟩ := hneg_seg y 0 hy le_rfl
      obtain ⟨h2a, h2b⟩ := hpos_seg 0 z le_rfl hz
      constructor <;> linarith

/-- `counterexampleF1` is globally `7`-Lipschitz. -/
theorem lipschitzWith_counterexampleF1 : LipschitzWith 7 counterexampleF1 := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  rw [Real.dist_eq, Real.dist_eq]
  rcases lt_trichotomy y z with hyz | rfl | hzy
  · obtain ⟨hlo, hhi⟩ := counterexampleF1_slope_bounds hyz
    rw [abs_sub_comm (counterexampleF1 y), abs_sub_comm y,
      abs_of_pos (sub_pos.2 hyz), abs_le]
    norm_num
    constructor <;> linarith
  · simp
  · obtain ⟨hlo, hhi⟩ := counterexampleF1_slope_bounds hzy
    rw [abs_of_pos (sub_pos.2 hzy), abs_le]
    norm_num
    constructor <;> linarith

/-- `counterexampleF2` is globally `3`-Lipschitz. -/
theorem lipschitzWith_counterexampleF2 : LipschitzWith 3 counterexampleF2 := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  rw [Real.dist_eq, Real.dist_eq]
  simp only [counterexampleF2, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h1 : (3 : ℝ) * abs (|y| - |z|) ≤ 3 * |y - z| :=
    mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le y z) (by norm_num)
  simpa using h1

/-- Directional derivative of `counterexampleF1` at `0`:
`7 * d` for `d ≥ 0` and `3 * d` for `d < 0`. -/
theorem toReal_clarkeDirDeriv_counterexampleF1_zero (d : ℝ) :
    (clarkeDirDeriv counterexampleF1 0 d).toReal = if 0 ≤ d then 7 * d else 3 * d := by
  have hlip : IsLocallyLipschitzWithAt 7 counterexampleF1 0 :=
    isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, univ_mem, lipschitzWith_counterexampleF1.lipschitzOnWith⟩
  have hle : (clarkeDirDeriv counterexampleF1 0 d).toReal ≤ if 0 ≤ d then 7 * d else 3 * d := by
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
        (((counterexampleF1 (q.1 + q.2 * d) - counterexampleF1 q.1) / q.2 : ℝ) : EReal) ≤
          (((if 0 ≤ d then 7 * d else 3 * d : ℝ)) : EReal) := by
      refine Filter.mem_prod_iff.2 ⟨Set.univ, univ_mem, Set.Ioi (0 : ℝ), self_mem_nhdsWithin, ?_⟩
      rintro ⟨y, t⟩ ⟨_, ht : 0 < t⟩
      refine EReal.coe_le_coe_iff.2 ?_
      rw [div_le_iff₀ ht]
      rcases lt_trichotomy d 0 with hd | rfl | hd
      · simp only [not_le.2 hd, ↓reduceIte]
        have hlt : y + t * d < y := by nlinarith
        obtain ⟨hlo, _⟩ := counterexampleF1_slope_bounds hlt
        nlinarith
      · simp
      · simp only [hd.le, ↓reduceIte]
        have hlt : y < y + t * d := by nlinarith
        obtain ⟨_, hhi⟩ := counterexampleF1_slope_bounds hlt
        nlinarith
    have hlim : clarkeDirDeriv counterexampleF1 0 d ≤
        (((if 0 ≤ d then 7 * d else 3 * d : ℝ)) : EReal) := by
      rw [clarkeDirDeriv_def]
      refine le_of_le_of_eq ?_ (Filter.limsup_const (f := 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) _)
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ hc ↦
        Filter.Eventually.mono (Filter.inter_mem hev hc) fun _ ⟨h1, h2⟩ ↦ h1.trans h2
    rw [← hlip.coe_toReal_clarkeDirDeriv d] at hlim
    exact EReal.coe_le_coe_iff.1 hlim
  have hge : (if 0 ≤ d then 7 * d else 3 * d) ≤ (clarkeDirDeriv counterexampleF1 0 d).toReal := by
    rcases lt_trichotomy d 0 with hd | rfl | hd
    · simp only [not_le.2 hd, ↓reduceIte]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt_goal : (((3 * d - ε : ℝ)) : EReal) ≤ clarkeDirDeriv counterexampleF1 0 d := by
        rw [clarkeDirDeriv_def, Filter.limsup_eq, le_sInf_iff]
        intro a ha
        obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ha
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
        have htend : Tendsto (fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) * Real.pi)))
            atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have h1 : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * Real.pi) atTop atTop :=
            ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
              tendsto_const_nhds).atTop_mul_const Real.pi_pos
          exact tendsto_neg_atBot_iff.2 h1
        obtain ⟨k, hk⟩ := (htend.eventually (Metric.ball_mem_nhds 0 hr)).exists
        let y := Real.exp (-((2 * (k : ℝ) + 1) * Real.pi))
        have hy_pos : 0 < y := Real.exp_pos _
        have hyU : y ∈ U := hball hk
        have hcos : Real.cos (Real.log y) = -1 := by
          simp only [y, Real.log_exp, Real.cos_neg]
          have heq : (2 * (k : ℝ) + 1) * Real.pi = (k : ℝ) * (2 * Real.pi) + Real.pi := by ring
          rw [heq, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
        have hderiv_y : HasDerivAt (fun s : ℝ ↦ counterexampleF1 (y + s)) 3 0 := by
          have hshift : HasDerivAt (fun s : ℝ ↦ y + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add y
          have hy0 : HasDerivAt counterexampleF1 (2 * Real.cos (Real.log y) + 5) (y + 0) := by
            simpa using hasDerivAt_counterexampleF1_pos hy_pos
          have h0 := hy0.comp (0 : ℝ) hshift
          simp only [Function.comp_def, hcos] at h0
          convert h0 using 1
          norm_num
        have hmul0 : HasDerivAt (fun t : ℝ ↦ t * d) d 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const d
        have hcomp : HasDerivAt (fun t : ℝ ↦ counterexampleF1 (y + t * d)) (3 * d) 0 := by
          have hderiv_y0 : HasDerivAt (fun s : ℝ ↦ counterexampleF1 (y + s)) 3 (0 * d) := by
            simpa using hderiv_y
          simpa [Function.comp_def] using hderiv_y0.comp (0 : ℝ) hmul0
        have hslope_tend :
            Tendsto (fun t : ℝ ↦ (counterexampleF1 (y + t * d) - counterexampleF1 y) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 (3 * d)) := by
          have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
            nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne'
          refine (hcomp.tendsto_slope_zero.mono_left hnhds_le).congr fun t ↦ ?_
          simp [smul_eq_mul, div_eq_inv_mul]
        have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            3 * d - ε ≤ (counterexampleF1 (y + t * d) - counterexampleF1 y) / t :=
          Filter.Eventually.mono
            (Filter.Tendsto.eventually hslope_tend (Ioi_mem_nhds (by linarith)))
            fun t ht ↦ le_of_lt ht
        obtain ⟨t, htV, ht_ge⟩ := Filter.Eventually.exists (Filter.inter_mem hV hev_t)
        have hmem := hUV (Set.mk_mem_prod hyU htV)
        exact (EReal.coe_le_coe_iff.2 ht_ge).trans hmem
      rw [← hlip.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff] at hlt_goal
      linarith
    · simp [clarkeDirDeriv_zero_right]
    · simp only [hd.le, ↓reduceIte]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt_goal : (((7 * d - ε : ℝ)) : EReal) ≤ clarkeDirDeriv counterexampleF1 0 d := by
        rw [clarkeDirDeriv_def, Filter.limsup_eq, le_sInf_iff]
        intro a ha
        obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ha
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
        have htend : Tendsto (fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ)) * Real.pi)))
            atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          have h1 : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ)) * Real.pi) atTop atTop :=
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const Real.pi_pos
          exact tendsto_neg_atBot_iff.2 h1
        obtain ⟨k, hk⟩ := (htend.eventually (Metric.ball_mem_nhds 0 hr)).exists
        let y := Real.exp (-((2 * (k : ℝ)) * Real.pi))
        have hy_pos : 0 < y := Real.exp_pos _
        have hyU : y ∈ U := hball hk
        have hcos : Real.cos (Real.log y) = 1 := by
          simp only [y, Real.log_exp, Real.cos_neg]
          have heq : (2 * (k : ℝ)) * Real.pi = (k : ℝ) * (2 * Real.pi) := by ring
          rw [heq, Real.cos_nat_mul_two_pi]
        have hderiv_y : HasDerivAt (fun s : ℝ ↦ counterexampleF1 (y + s)) 7 0 := by
          have hshift : HasDerivAt (fun s : ℝ ↦ y + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add y
          have hy0 : HasDerivAt counterexampleF1 (2 * Real.cos (Real.log y) + 5) (y + 0) := by
            simpa using hasDerivAt_counterexampleF1_pos hy_pos
          have h0 := hy0.comp (0 : ℝ) hshift
          simp only [Function.comp_def, hcos] at h0
          convert h0 using 1
          norm_num
        have hmul0 : HasDerivAt (fun t : ℝ ↦ t * d) d 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const d
        have hcomp : HasDerivAt (fun t : ℝ ↦ counterexampleF1 (y + t * d)) (7 * d) 0 := by
          have hderiv_y0 : HasDerivAt (fun s : ℝ ↦ counterexampleF1 (y + s)) 7 (0 * d) := by
            simpa using hderiv_y
          simpa [Function.comp_def] using hderiv_y0.comp (0 : ℝ) hmul0
        have hslope_tend :
            Tendsto (fun t : ℝ ↦ (counterexampleF1 (y + t * d) - counterexampleF1 y) / t)
              (𝓝[>] (0 : ℝ)) (𝓝 (7 * d)) := by
          have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
            nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne'
          refine (hcomp.tendsto_slope_zero.mono_left hnhds_le).congr fun t ↦ ?_
          simp [smul_eq_mul, div_eq_inv_mul]
        have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            7 * d - ε ≤ (counterexampleF1 (y + t * d) - counterexampleF1 y) / t :=
          Filter.Eventually.mono
            (Filter.Tendsto.eventually hslope_tend (Ioi_mem_nhds (by linarith)))
            fun t ht ↦ le_of_lt ht
        obtain ⟨t, htV, ht_ge⟩ := Filter.Eventually.exists (Filter.inter_mem hV hev_t)
        have hmem := hUV (Set.mk_mem_prod hyU htV)
        exact (EReal.coe_le_coe_iff.2 ht_ge).trans hmem
      rw [← hlip.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff] at hlt_goal
      linarith
  exact le_antisymm hle hge

/-- Clarke subdifferential of `counterexampleF1` at `0` is `Set.Icc 3 7`. -/
theorem clarkeGradSubdiff_counterexampleF1_zero :
    clarkeGradSubdiff counterexampleF1 0 = Set.Icc (3 : ℝ) 7 := by
  have hlip : IsLocallyLipschitzWithAt 7 counterexampleF1 0 :=
    isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨Set.univ, univ_mem, lipschitzWith_counterexampleF1.lipschitzOnWith⟩
  ext ξ
  rw [mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv hlip.isLocallyLipschitzAt]
  simp only [toReal_clarkeDirDeriv_counterexampleF1_zero, RCLike.inner_apply,
    conj_trivial, Set.mem_Icc]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h3, h7⟩ d ↦ ?_⟩
  · have hneg := h (-1)
    simp at hneg
    norm_num at hneg
    linarith
  · have hpos := h 1
    simp at hpos
    linarith
  · split_ifs with hd
    · nlinarith
    · push Not at hd
      nlinarith

/-- Clarke subdifferential of `counterexampleF2` at `0` is `Set.Icc (-3) 3`. -/
theorem clarkeGradSubdiff_counterexampleF2_zero :
    clarkeGradSubdiff counterexampleF2 0 = Set.Icc (-3 : ℝ) 3 := by
  have heq : counterexampleF2 = (3 : ℝ) • (norm : ℝ → ℝ) := by
    ext x; simp [counterexampleF2]
  rw [heq, clarkeGradSubdiff_smul (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt 3]
  have habs0 : clarkeGradSubdiff (norm : ℝ → ℝ) 0 = Set.Icc (-1 : ℝ) 1 := by
    ext ξ
    rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
    simp only [clarkeDirDeriv_norm_zero, EReal.coe_le_coe_iff,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Set.mem_Icc]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ d ↦ ?_⟩
    · have hneg := h (-1); simp at hneg; linarith
    · have hpos := h 1; simp at hpos; linarith
    · nlinarith [neg_abs_le d, le_abs_self d]
  rw [habs0]
  ext ξ
  simp only [Set.mem_smul_set, Set.mem_Icc, smul_eq_mul]
  refine ⟨fun ⟨c, ⟨hc1, hc2⟩, hceq⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨ξ / 3, ⟨by linarith, by linarith⟩, by ring⟩⟩

/-- For all `lam₁, lam₂ ≥ 0`, every stationary point of `lam₁ * f₁ + lam₂ * f₂` is a global
minimum on `ℝ` (condition `(iv)` in Example `\ref{2.2.4}`). -/
theorem counterexample_stationary_isMinOn {lam₁ lam₂ : ℝ} (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂)
    {u : ℝ} (hu : (0 : ℝ) ∈ clarkeGradSubdiff
      (fun x ↦ lam₁ * counterexampleF1 x + lam₂ * counterexampleF2 x) u) :
    IsMinOn (fun x ↦ lam₁ * counterexampleF1 x + lam₂ * counterexampleF2 x) Set.univ u := by
  let g : ℝ → ℝ := fun x ↦ lam₁ * counterexampleF1 x + lam₂ * counterexampleF2 x
  have hg_pos : ∀ x > (0 : ℝ),
      HasDerivAt g (lam₁ * (2 * Real.cos (Real.log x) + 5) + 3 * lam₂) x := by
    intro x hx
    have h2' : HasDerivAt counterexampleF2 3 x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 x := by
        simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [counterexampleF2, abs_of_pos ht]
    convert ((hasDerivAt_counterexampleF1_pos hx).const_mul lam₁).add (h2'.const_mul lam₂) using 1
    ring
  have hg_neg : ∀ x < (0 : ℝ), HasDerivAt g (6 * lam₁ - 3 * lam₂) x := by
    intro x hx
    have h2' : HasDerivAt counterexampleF2 (-3) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) x := by
        simpa using (hasDerivAt_id x).const_mul (-3 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with t ht
      simp [counterexampleF2, abs_of_neg ht]
    convert ((hasDerivAt_counterexampleF1_neg hx).const_mul lam₁).add (h2'.const_mul lam₂) using 1
    ring
  have hg_val_nonpos : ∀ x ≤ (0 : ℝ), g x = (6 * lam₁ - 3 * lam₂) * x := by
    intro x hx
    simp only [g, counterexampleF1_of_nonpos hx, counterexampleF2, abs_of_nonpos hx]
    ring
  have hg_val_pos : ∀ x > (0 : ℝ),
      g x = lam₁ * x * (Real.sin (Real.log x) + Real.cos (Real.log x) + 5) + 3 * lam₂ * x := by
    intro x hx
    simp only [g, counterexampleF1_of_pos hx, counterexampleF2, abs_of_pos hx]
    ring
  have hsc_pos : ∀ x > (0 : ℝ), -2 < Real.sin (Real.log x) + Real.cos (Real.log x) := fun x _ ↦ by
    nlinarith [Real.sin_sq_add_cos_sq (Real.log x),
      sq_nonneg (Real.sin (Real.log x) + 1), sq_nonneg (Real.cos (Real.log x) + 1)]
  have hg_subdiff_pos : ∀ x > (0 : ℝ),
      clarkeGradSubdiff g x = {lam₁ * (2 * Real.cos (Real.log x) + 5) + 3 * lam₂} := by
    intro x hx
    let d : ℝ → ℝ := fun y ↦ lam₁ * (2 * Real.cos (Real.log y) + 5) + 3 * lam₂
    have hfderiv : ∀ᶠ y in 𝓝 x, HasFDerivAt g (innerSL ℝ (d y)) y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      convert (hg_pos y hy).hasFDerivAt using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, d,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have hcont_d : ContinuousAt d x := by
      dsimp only [d]
      fun_prop (disch := exact hx.ne')
    exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hfderiv hcont_d
  have hg_subdiff_neg : ∀ x < (0 : ℝ),
      clarkeGradSubdiff g x = {6 * lam₁ - 3 * lam₂} := by
    intro x hx
    have hfderiv : ∀ᶠ y in 𝓝 x, HasFDerivAt g (innerSL ℝ (6 * lam₁ - 3 * lam₂)) y := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      convert (hg_neg y hy).hasFDerivAt using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hfderiv continuousAt_const
  rcases lt_trichotomy lam₂ (2 * lam₁) with hlt | heq | hgt
  · -- Case `lam₂ < 2 * lam₁`: no stationary points exist anywhere on `ℝ`
    exfalso
    have hpos_left : 0 < 6 * lam₁ - 3 * lam₂ := by linarith
    have hpos_right : 0 < 3 * lam₁ + 3 * lam₂ := by linarith
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · rw [hg_subdiff_neg u hu_neg, Set.mem_singleton_iff] at hu
      linarith
    · -- At `u = 0`, every slope of `g` is bounded below by `m > 0`
      let m := min (6 * lam₁ - 3 * lam₂) (3 * lam₁ + 3 * lam₂)
      have hm_pos : 0 < m := lt_min hpos_left hpos_right
      have hslope_ge : ∀ a b : ℝ, a < b → m * (b - a) ≤ g b - g a := by
        intro a b hab
        have hpos_seg : ∀ p q : ℝ, 0 ≤ p → p ≤ q → m * (q - p) ≤ g q - g p := by
          intro p q hp hpq
          rcases eq_or_lt_of_le hpq with rfl | hpq'
          · simp
          · have hcont_g : ContinuousOn g (Set.Icc p q) := by
              have hc : Continuous g :=
                (continuous_const.mul continuous_counterexampleF1).add
                  (continuous_const.mul lipschitzWith_counterexampleF2.continuous)
              exact hc.continuousOn
            obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g
              (fun x ↦ lam₁ * (2 * Real.cos (Real.log x) + 5) + 3 * lam₂) hpq' hcont_g
              (fun x hx ↦ hg_pos x (lt_of_le_of_lt hp hx.1))
            have hcos : 3 ≤ 2 * Real.cos (Real.log c) + 5 := by
              linarith [Real.neg_one_le_cos (Real.log c)]
            have hlo_g : m ≤ lam₁ * (2 * Real.cos (Real.log c) + 5) + 3 * lam₂ := by
              calc m ≤ 3 * lam₁ + 3 * lam₂ := min_le_right _ _
                _ ≤ lam₁ * (2 * Real.cos (Real.log c) + 5) + 3 * lam₂ := by nlinarith
            rw [hc_eq] at hlo_g
            rw [le_div_iff₀ (sub_pos.2 hpq')] at hlo_g
            exact hlo_g
        have hneg_seg : ∀ p q : ℝ, p ≤ q → q ≤ 0 → m * (q - p) ≤ g q - g p := by
          intro p q hpq hq
          rw [hg_val_nonpos p (hpq.trans hq), hg_val_nonpos q hq]
          have hm1 : m ≤ 6 * lam₁ - 3 * lam₂ := min_le_left _ _
          nlinarith
        rcases le_total 0 a with ha | ha
        · exact hpos_seg a b ha hab.le
        · rcases le_total b 0 with hb | hb
          · exact hneg_seg a b hab.le hb
          · have h1 := hneg_seg a 0 ha le_rfl
            have h2 := hpos_seg 0 b le_rfl hb
            linarith
      have hdir_neg : clarkeDirDeriv g 0 (-1) ≤ ((-m : ℝ) : EReal) := by
        have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
            (((g (q.1 + q.2 * (-1)) - g q.1) / q.2 : ℝ) : EReal) ≤ ((-m : ℝ) : EReal) := by
          refine Filter.mem_prod_iff.2
            ⟨Set.univ, univ_mem, Set.Ioi (0 : ℝ), self_mem_nhdsWithin, ?_⟩
          rintro ⟨y, t⟩ ⟨_, ht : 0 < t⟩
          refine EReal.coe_le_coe_iff.2 ?_
          rw [div_le_iff₀ ht]
          have hlt : y + t * (-1) < y := by linarith
          have hs := hslope_ge (y + t * (-1)) y hlt
          linarith
        rw [clarkeDirDeriv_def]
        refine le_of_le_of_eq ?_ (Filter.limsup_const (f := 𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) _)
        rw [Filter.limsup_eq, Filter.limsup_eq]
        exact sInf_le_sInf fun _ hc ↦
          Filter.Eventually.mono (Filter.inter_mem hev hc) fun _ ⟨h1, h2⟩ ↦ h1.trans h2
      have hu_dir := (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hu) (-1)
      simp only [inner_zero_left, EReal.coe_zero] at hu_dir
      have h0_le : (0 : EReal) ≤ ((-m : ℝ) : EReal) := hu_dir.trans hdir_neg
      have h0_le_real : (0 : ℝ) ≤ -m := EReal.coe_le_coe_iff.1 h0_le
      linarith
    · rw [hg_subdiff_pos u hu_pos, Set.mem_singleton_iff] at hu
      have hcos : 3 ≤ 2 * Real.cos (Real.log u) + 5 := by
        linarith [Real.neg_one_le_cos (Real.log u)]
      nlinarith
  · -- Case `lam₂ = 2 * lam₁`
    have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
      intro x
      rcases le_or_gt x 0 with hx | hx
      · rw [hg_val_nonpos x hx, heq]; ring_nf; exact le_rfl
      · rw [hg_val_pos x hx, heq]
        have hsc := hsc_pos x hx
        have hlx : 0 ≤ lam₁ * x := mul_nonneg h1 hx.le
        nlinarith
    have hg_zero_of_nonpos : ∀ x ≤ (0 : ℝ), g x = 0 := by
      intro x hx
      rw [hg_val_nonpos x hx, heq]; ring
    rcases le_or_gt u 0 with hu_le | hu_pos
    · intro x _
      change g u ≤ g x
      rw [hg_zero_of_nonpos u hu_le]
      exact hg_nonneg x
    · rw [hg_subdiff_pos u hu_pos, Set.mem_singleton_iff, heq] at hu
      have hcos : 9 ≤ 2 * Real.cos (Real.log u) + 11 := by
        linarith [Real.neg_one_le_cos (Real.log u)]
      have hlam1_zero : lam₁ = 0 := by
        have hfac : lam₁ * (2 * Real.cos (Real.log u) + 11) = 0 := by linarith
        rcases mul_eq_zero.1 hfac with h0 | h9
        · exact h0
        · linarith
      intro x _
      change g u ≤ g x
      have hgu0 : g u = 0 := by rw [hg_val_pos u hu_pos, heq, hlam1_zero]; ring
      rw [hgu0]
      exact hg_nonneg x
  · -- Case `lam₂ > 2 * lam₁`
    have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
      intro x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [hg_val_nonpos x hx.le]; nlinarith
      · simp [g]
      · rw [hg_val_pos x hx]
        have hsc := hsc_pos x hx
        have hl1 : 0 ≤ lam₁ * x := mul_nonneg h1 hx.le
        have hl2 : 0 ≤ lam₂ * x := mul_nonneg h2 hx.le
        nlinarith
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · exfalso
      rw [hg_subdiff_neg u hu_neg, Set.mem_singleton_iff] at hu
      linarith
    · intro x _
      change g 0 ≤ g x
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0]
      exact hg_nonneg x
    · exfalso
      rw [hg_subdiff_pos u hu_pos, Set.mem_singleton_iff] at hu
      have hcos : 3 ≤ 2 * Real.cos (Real.log u) + 5 := by
        linarith [Real.neg_one_le_cos (Real.log u)]
      nlinarith

/-- Functions `counterexampleF1` and `counterexampleF2` are not Clarke invex with respect to the
same kernel `η : ℝ → ℝ → ℝ`, witnessed at `x = -1/3` and `u = 0`. -/
theorem not_exists_common_eta_counterexample :
    ¬ ∃ η : ℝ → ℝ → ℝ,
      IsClarkeInvexWith counterexampleF1 η ∧ IsClarkeInvexWith counterexampleF2 η := by
  rintro ⟨η, h1, h2⟩
  have hsub1 : (3 : ℝ) ∈ clarkeGradSubdiff counterexampleF1 0 := by
    rw [clarkeGradSubdiff_counterexampleF1_zero]; norm_num
  have hsub2 : (-3 : ℝ) ∈ clarkeGradSubdiff counterexampleF2 0 := by
    rw [clarkeGradSubdiff_counterexampleF2_zero]; norm_num
  have hineq1 := h1 (-1 / 3) 0 3 hsub1
  have hineq2 := h2 (-1 / 3) 0 (-3) hsub2
  rw [counterexampleF1_of_nonpos (by norm_num), counterexampleF1_zero,
    RCLike.inner_apply, conj_trivial] at hineq1
  simp only [counterexampleF2, RCLike.inner_apply, conj_trivial] at hineq2
  norm_num at hineq1 hineq2
  linarith

end Papers.arxiv_2502_06479
