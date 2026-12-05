module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928v1
   (2025), https://arxiv.org/abs/2507.05928 (published in Electronic Communications in
   Probability, 2026, DOI: https://doi.org/10.1214/26-ecp761). Original paper copyright (c)
   2025–2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05928.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sharp Sub-Gaussian Parameter Upper Bound for Centered Binary Laws

Formalizes Proposition 2.9 of Leskelä and Zhukov, proving that every centered binary probability
measure $\mu \in \mathcal{H}_2$ satisfies $\sigma_\mu \le \sqrt{\log 2}$.

## Main declarations

* `Papers.arxiv_2507_05928.exists_binaryCenteredMeasure_of_mem_finiteSupportMomentSet_two`:
  Parametrization of any $\mu \in \mathcal{H}_2$ as `binaryCenteredMeasure u a` with $u \ge 1$.
* `Papers.arxiv_2507_05928.binaryExpMGF`, `Papers.arxiv_2507_05928.binaryExpMGF_def`,
  `Papers.arxiv_2507_05928.binaryUpperAlpha`, `Papers.arxiv_2507_05928.binaryUpperAlpha_def`,
  `Papers.arxiv_2507_05928.two_le_binaryExpMGF_binaryUpperAlpha`,
  `Papers.arxiv_2507_05928.abs_mul_binarySubgaussianCoeff_le_sqrt_log_two`:
  The binary quadratic-exponential MGF $G(u, t)$, threshold curve
  $\alpha(u) = 2 \log 2 \frac{\log u}{u^2 - 1}$, monotonicity proof of $G(u, \alpha(u)) \ge 2$ for
  $u > 1$, and resulting upper bound $|a|\,\tau(u) \le \sqrt{\log 2}$.
* `momentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two`,
  `rmomentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two`
  (in `Papers.arxiv_2507_05928`): Sharp upper bound $\sigma_\mu \le \sqrt{\log 2}$ for all
  $\mu \in \mathcal{H}_2$.

## Source correspondence

`Paper.tex`:
* Proposition 2.9 (Eqs. (2.10)–(2.12)):
  `exists_binaryCenteredMeasure_of_mem_finiteSupportMomentSet_two`, `binaryExpMGF`,
  `binaryExpMGF_def`, `binaryUpperAlpha`, `binaryUpperAlpha_def`,
  `two_le_binaryExpMGF_binaryUpperAlpha`, `abs_mul_binarySubgaussianCoeff_le_sqrt_log_two`,
  `momentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two`,
  `rmomentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2507_05928

/-! ### Binary parametrization and quadratic-exponential MGF -/

section BinaryParametrization

/-- Every probability measure $\mu \in \mathcal{H}_2$ supported on two points admits a normalized
centered binary representation `binaryCenteredMeasure u a` with asymmetry ratio $u \ge 1$. -/
theorem exists_binaryCenteredMeasure_of_mem_finiteSupportMomentSet_two
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ finiteSupportMomentSet 2) :
    ∃ u a : ℝ, 1 ≤ u ∧ (μ : Measure ℝ) = binaryCenteredMeasure u a := by
  obtain ⟨hμ_mem, p, x, _, hp, hsum⟩ := mem_finiteSupportMomentSet_iff.mp hμ
  rw [Fin.sum_univ_two] at hsum
  have hp0 : 0 < p 0 := hp 0
  have hp1 : 0 < p 1 := hp 1
  have hp_sum : p 0 + p 1 = 1 := by
    have huniv : (1 : ℝ≥0∞) = ENNReal.ofReal (p 0) + ENNReal.ofReal (p 1) := by
      simpa [hsum] using (measure_univ : (μ : Measure ℝ) Set.univ = 1).symm
    rw [← ENNReal.ofReal_add hp0.le hp1.le, ← ENNReal.ofReal_one] at huniv
    exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hp0.le hp1.le) zero_le_one).mp huniv.symm
  have hmean : p 0 * x 0 + p 1 * x 1 = 0 := by
    have hm := hμ_mem.2
    have hi0 : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal (p 0) • Measure.dirac (x 0)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi1 : Integrable (fun y : ℝ ↦ y) (ENNReal.ofReal (p 1) • Measure.dirac (x 1)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [hsum, integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal hp1.le] at hm
    simpa [smul_eq_mul] using hm
  set u₀ : ℝ := p 0 / p 1
  have hu₀ : 0 < u₀ := div_pos hp0 hp1
  have hrep₀ : (μ : Measure ℝ) = binaryCenteredMeasure u₀ (x 0) := by
    rw [hsum, binaryCenteredMeasure_def]
    have h1u : 1 + u₀ ≠ 0 := by linarith
    have hw0 : u₀ / (1 + u₀) = p 0 := by
      dsimp only [u₀]
      field_simp [hp1.ne', h1u]
      linarith
    have hw1 : 1 / (1 + u₀) = p 1 := by
      dsimp only [u₀]
      field_simp [hp1.ne', h1u]
      linarith
    have hx1 : -(u₀ * x 0) = x 1 := by
      dsimp only [u₀]
      field_simp [hp1.ne']
      linarith
    rw [hw0, hw1, hx1]
  rcases le_or_gt 1 u₀ with hu₁ | hu₁
  · exact ⟨u₀, x 0, hu₁, hrep₀⟩
  · refine ⟨u₀⁻¹, -(u₀ * x 0), (one_le_inv₀ hu₀).mpr hu₁.le, ?_⟩
    rw [binaryCenteredMeasure_inv hu₀ (x 0), hrep₀]

/-- The binary quadratic-exponential MGF $G(u, t) = \frac{u}{1+u} e^t + \frac{1}{1+u} e^{u^2 t}$
evaluating $\int \exp(x^2)\,\mu(dx)$ at $t = a^2$ for $\mu = \text{binaryCenteredMeasure}(u, a)$. -/
def binaryExpMGF (u t : ℝ) : ℝ :=
  (u / (1 + u)) * Real.exp t + (1 / (1 + u)) * Real.exp (u ^ 2 * t)

/-- Definitional expansion of `binaryExpMGF`. -/
lemma binaryExpMGF_def (u t : ℝ) :
    binaryExpMGF u t = (u / (1 + u)) * Real.exp t + (1 / (1 + u)) * Real.exp (u ^ 2 * t) := rfl

private lemma lintegral_exp_sq_binaryCenteredMeasure {u : ℝ} (hu : 0 < u) (a : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (y ^ 2)) ∂(binaryCenteredMeasure u a) =
      ENNReal.ofReal (binaryExpMGF u (a ^ 2)) := by
  have hu1 : 0 < 1 + u := by linarith
  rw [binaryCenteredMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_mul (div_nonneg hu.le hu1.le),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one hu1.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  dsimp only [binaryExpMGF]
  simp only [neg_sq, mul_pow]

private lemma strictMono_binaryExpMGF {u : ℝ} (hu : 0 < u) : StrictMono (binaryExpMGF u) := by
  intro t₁ t₂ ht
  have hu1 : 0 < 1 + u := by linarith
  dsimp only [binaryExpMGF]
  have h1 : (u / (1 + u)) * Real.exp t₁ < (u / (1 + u)) * Real.exp t₂ :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht) (div_pos hu hu1)
  have h2 : (1 / (1 + u)) * Real.exp (u ^ 2 * t₁) < (1 / (1 + u)) * Real.exp (u ^ 2 * t₂) :=
    mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht (sq_pos_of_pos hu)))
      (div_pos zero_lt_one hu1)
  exact add_lt_add h1 h2

end BinaryParametrization

/-! ### Monotonicity of $G(u, \alpha(u))$ for $u > 1$ -/

section AnalyticBound

/-- The threshold curve $\alpha(u) = 2 \log 2 \frac{\log u}{u^2 - 1}$ for $u > 1$. -/
def binaryUpperAlpha (u : ℝ) : ℝ :=
  2 * Real.log 2 * Real.log u / (u ^ 2 - 1)

/-- Definitional expansion of `binaryUpperAlpha`. -/
lemma binaryUpperAlpha_def (u : ℝ) :
    binaryUpperAlpha u = 2 * Real.log 2 * Real.log u / (u ^ 2 - 1) := rfl

private def h1 (u : ℝ) : ℝ :=
  2 * Real.log 2 * (u ^ 2 - 1 - 2 * u ^ 2 * Real.log u) + (1 + u) * (u - 1) ^ 2

private def h2 (u : ℝ) : ℝ :=
  2 * Real.log 2 * (u ^ 3 - u - 2 * u * Real.log u) - (1 + u) * (u - 1) ^ 2

private def h2' (u : ℝ) : ℝ :=
  2 * Real.log 2 * (3 * u ^ 2 - 3 - 2 * Real.log u) - (3 * u ^ 2 - 2 * u - 1)

private def h2'' (u : ℝ) : ℝ :=
  2 * Real.log 2 * (6 * u - 2 / u) - (6 * u - 2)

private def h2''' (u : ℝ) : ℝ :=
  2 * Real.log 2 * (6 + 2 / u ^ 2) - 6

private def hSum (u : ℝ) : ℝ :=
  h1 u + h2 u

private def hSum' (u : ℝ) : ℝ :=
  2 * Real.log 2 * (3 * u ^ 2 - 3 - 4 * u * Real.log u - 2 * Real.log u)

private def hSum'' (u : ℝ) : ℝ :=
  2 * Real.log 2 * (6 * u - 4 - 4 * Real.log u - 2 / u)

private def hSum''' (u : ℝ) : ℝ :=
  2 * Real.log 2 * (6 - 4 / u + 2 / u ^ 2)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma nonneg_of_hasDerivAt_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 1))
    (hf_deriv : ∀ x : ℝ, 1 < x → HasDerivAt f (f' x) x)
    (hf'_nonneg : ∀ x : ℝ, 1 < x → 0 ≤ f' x)
    (hf1 : 0 ≤ f 1) {u : ℝ} (hu : 1 ≤ u) : 0 ≤ f u :=
  hf1.trans ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hf_cont
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hf_deriv x hx).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact hf'_nonneg x hx))
    (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hu hu)

private lemma hasDerivAt_h2 {u : ℝ} (hu : 0 < u) : HasDerivAt h2 (h2' u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hp3 : HasDerivAt (fun v : ℝ ↦ v ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have hg : HasDerivAt (fun v : ℝ ↦ v ^ 3 - v - 2 * v * Real.log v)
      (3 * u ^ 2 - 3 - 2 * Real.log u) u := by
    have hmul := ((hasDerivAt_id' u).const_mul 2).mul hlog
    refine ((hp3.sub (hasDerivAt_id' u)).sub hmul).congr_deriv ?_
    field_simp [hu.ne']
    ring
  have hpoly : HasDerivAt (fun v : ℝ ↦ (1 + v) * (v - 1) ^ 2) (3 * u ^ 2 - 2 * u - 1) u := by
    have hsq : HasDerivAt (fun v : ℝ ↦ (v - 1) ^ 2) (2 * (u - 1)) u := by
      simpa using ((hasDerivAt_id' u).sub_const 1).fun_pow 2
    refine (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).mul hsq).congr_deriv ?_
    ring
  exact (hg.const_mul (2 * Real.log 2)).sub hpoly

private lemma hasDerivAt_h2' {u : ℝ} (hu : 0 < u) : HasDerivAt h2' (h2'' u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hg : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2 - 3 - 2 * Real.log v) (6 * u - 2 / u) u := by
    refine (((hp2.const_mul 3).sub_const 3).sub (hlog.const_mul 2)).congr_deriv ?_
    field_simp [hu.ne']
    ring
  have hpoly : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2 - 2 * v - 1) (6 * u - 2) u := by
    refine (((hp2.const_mul 3).sub ((hasDerivAt_id' u).const_mul 2)).sub_const 1).congr_deriv ?_
    ring
  exact (hg.const_mul (2 * Real.log 2)).sub hpoly

private lemma hasDerivAt_h2'' {u : ℝ} (hu : 0 < u) : HasDerivAt h2'' (h2''' u) u := by
  have hinv : HasDerivAt (fun v : ℝ ↦ 2 / v) (-2 / u ^ 2) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul 2
  have hg : HasDerivAt (fun v : ℝ ↦ 6 * v - 2 / v) (6 + 2 / u ^ 2) u := by
    refine (((hasDerivAt_id' u).const_mul 6).sub hinv).congr_deriv ?_
    field_simp [hu.ne']
    ring
  have hpoly : HasDerivAt (fun v : ℝ ↦ 6 * v - 2) 6 u := by
    refine (((hasDerivAt_id' u).const_mul 6).sub_const 2).congr_deriv ?_
    ring
  exact (hg.const_mul (2 * Real.log 2)).sub hpoly

private lemma h2_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ h2 u := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have h'''_nonneg : ∀ x : ℝ, 1 < x → 0 ≤ h2''' x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only [h2''']
    have hpos : 0 ≤ 2 / x ^ 2 := by positivity
    nlinarith
  have h''_cont : ContinuousOn h2'' (Set.Ici 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    exact ((continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).sub
      (continuousAt_const.div continuousAt_id hx0))).sub
      ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)).continuousWithinAt
  have h''1 : 0 ≤ h2'' 1 := by
    dsimp only [h2'']
    linarith
  have h''_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ h2'' x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_on_Ici h''_cont
      (fun y hy ↦ hasDerivAt_h2'' (zero_lt_one.trans hy)) h'''_nonneg h''1 hx
  have h'_cont : ContinuousOn h2' (Set.Ici 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    exact ((continuousAt_const.mul ((((continuousAt_const.mul (continuousAt_id.pow 2)).sub
      continuousAt_const).sub (continuousAt_const.mul (Real.continuousAt_log hx0))))).sub
      (((continuousAt_const.mul (continuousAt_id.pow 2)).sub
        (continuousAt_const.mul continuousAt_id)).sub continuousAt_const)).continuousWithinAt
  have h'1 : 0 ≤ h2' 1 := by
    norm_num [h2']
  have h'_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ h2' x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_on_Ici h'_cont
      (fun y hy ↦ hasDerivAt_h2' (zero_lt_one.trans hy))
      (fun y hy ↦ h''_nonneg y hy.le) h'1 hx
  have h_cont : ContinuousOn h2 (Set.Ici 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    exact ((continuousAt_const.mul ((((continuousAt_id.pow 3).sub continuousAt_id).sub
      ((continuousAt_const.mul continuousAt_id).mul (Real.continuousAt_log hx0))))).sub
      ((continuousAt_const.add continuousAt_id).mul
        ((continuousAt_id.sub continuousAt_const).pow 2))).continuousWithinAt
  have h1_val : 0 ≤ h2 1 := by
    norm_num [h2]
  exact nonneg_of_hasDerivAt_nonneg_on_Ici h_cont
    (fun y hy ↦ hasDerivAt_h2 (zero_lt_one.trans hy))
    (fun y hy ↦ h'_nonneg y hy.le) h1_val hu

private lemma hSum_eq (u : ℝ) :
    hSum u =
      2 * Real.log 2 * (u ^ 3 + u ^ 2 - u - 1 - 2 * u ^ 2 * Real.log u - 2 * u * Real.log u) := by
  dsimp only [hSum, h1, h2]
  ring

private lemma hasDerivAt_hSum {u : ℝ} (hu : 0 < u) : HasDerivAt hSum (hSum' u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hp3 : HasDerivAt (fun v : ℝ ↦ v ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hg : HasDerivAt
      (fun v : ℝ ↦ v ^ 3 + v ^ 2 - v - 1 - 2 * v ^ 2 * Real.log v - 2 * v * Real.log v)
      (3 * u ^ 2 - 3 - 4 * u * Real.log u - 2 * Real.log u) u := by
    refine (((((hp3.add hp2).sub (hasDerivAt_id' u)).sub_const 1).sub
      ((hp2.const_mul 2).mul hlog)).sub (((hasDerivAt_id' u).const_mul 2).mul hlog)).congr_deriv
      ?_
    field_simp [hu.ne']
    ring
  have hfn : hSum = fun v : ℝ ↦
      2 * Real.log 2 * (v ^ 3 + v ^ 2 - v - 1 - 2 * v ^ 2 * Real.log v - 2 * v * Real.log v) :=
    funext hSum_eq
  rw [hfn]
  exact hg.const_mul (2 * Real.log 2)

private lemma hasDerivAt_hSum' {u : ℝ} (hu : 0 < u) : HasDerivAt hSum' (hSum'' u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have hg : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2 - 3 - 4 * v * Real.log v - 2 * Real.log v)
      (6 * u - 4 - 4 * Real.log u - 2 / u) u := by
    refine ((((hp2.const_mul 3).sub_const 3).sub (((hasDerivAt_id' u).const_mul 4).mul hlog)).sub
      (hlog.const_mul 2)).congr_deriv ?_
    field_simp [hu.ne']
    ring
  exact hg.const_mul (2 * Real.log 2)

private lemma hasDerivAt_hSum'' {u : ℝ} (hu : 0 < u) : HasDerivAt hSum'' (hSum''' u) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hinv : HasDerivAt (fun v : ℝ ↦ 2 / v) (-2 / u ^ 2) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul 2
  have hg : HasDerivAt (fun v : ℝ ↦ 6 * v - 4 - 4 * Real.log v - 2 / v)
      (6 - 4 / u + 2 / u ^ 2) u := by
    refine (((((hasDerivAt_id' u).const_mul 6).sub_const 4).sub (hlog.const_mul 4)).sub
      hinv).congr_deriv ?_
    field_simp [hu.ne']
    ring
  exact hg.const_mul (2 * Real.log 2)

private lemma hSum_nonneg {u : ℝ} (hu : 1 ≤ u) : 0 ≤ hSum u := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have h'''_nonneg : ∀ x : ℝ, 1 < x → 0 ≤ hSum''' x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only [hSum''']
    have h4 : 4 / x ≤ 4 := (div_le_iff₀ hx0).mpr (by linarith)
    have h2 : 0 ≤ 2 / x ^ 2 := by positivity
    exact mul_nonneg (by positivity) (by linarith)
  have h''_cont : ContinuousOn hSum'' (Set.Ici 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    exact (continuousAt_const.mul (((((continuousAt_const.mul continuousAt_id).sub
      continuousAt_const).sub (continuousAt_const.mul (Real.continuousAt_log hx0))).sub
      (continuousAt_const.div continuousAt_id hx0)))).continuousWithinAt
  have h''1 : 0 ≤ hSum'' 1 := by
    norm_num [hSum'']
  have h''_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ hSum'' x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_on_Ici h''_cont
      (fun y hy ↦ hasDerivAt_hSum'' (zero_lt_one.trans hy)) h'''_nonneg h''1 hx
  have h'_cont : ContinuousOn hSum' (Set.Ici 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    exact (continuousAt_const.mul (((((continuousAt_const.mul (continuousAt_id.pow 2)).sub
      continuousAt_const).sub ((continuousAt_const.mul continuousAt_id).mul
        (Real.continuousAt_log hx0))).sub
      (continuousAt_const.mul (Real.continuousAt_log hx0))))).continuousWithinAt
  have h'1 : 0 ≤ hSum' 1 := by
    norm_num [hSum']
  have h'_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ hSum' x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg_on_Ici h'_cont
      (fun y hy ↦ hasDerivAt_hSum' (zero_lt_one.trans hy))
      (fun y hy ↦ h''_nonneg y hy.le) h'1 hx
  have h_cont : ContinuousOn hSum (Set.Ici 1) := by
    intro x hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
    rw [funext hSum_eq]
    exact (continuousAt_const.mul ((((((continuousAt_id.pow 3).add (continuousAt_id.pow 2)).sub
      continuousAt_id).sub continuousAt_const).sub
      ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (Real.continuousAt_log hx0))).sub
      ((continuousAt_const.mul continuousAt_id).mul
        (Real.continuousAt_log hx0)))).continuousWithinAt
  have h1_val : 0 ≤ hSum 1 := by
    norm_num [hSum_eq]
  exact nonneg_of_hasDerivAt_nonneg_on_Ici h_cont
    (fun y hy ↦ hasDerivAt_hSum (zero_lt_one.trans hy))
    (fun y hy ↦ h'_nonneg y hy.le) h1_val hu

private lemma hasDerivAt_binaryUpperAlpha {u : ℝ} (hu : 1 < u) :
    HasDerivAt binaryUpperAlpha
      (2 * Real.log 2 * (u ^ 2 - 1 - 2 * u ^ 2 * Real.log u) / (u * (u ^ 2 - 1) ^ 2)) u := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hu2 : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun v : ℝ ↦ 2 * Real.log 2 * Real.log v)
      (2 * Real.log 2 * u⁻¹) u :=
    (Real.hasDerivAt_log hu0.ne').const_mul (2 * Real.log 2)
  have hden : HasDerivAt (fun v : ℝ ↦ v ^ 2 - 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).sub_const 1
  refine (hnum.div hden hu2).congr_deriv ?_
  field_simp [hu0.ne', hu2]

private lemma hasDerivAt_binaryExpMGF_binaryUpperAlpha {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun v ↦ binaryExpMGF v (binaryUpperAlpha v))
      ((h1 u * Real.exp (binaryUpperAlpha u) + h2 u * Real.exp (u ^ 2 * binaryUpperAlpha u)) /
        ((1 + u) * (u ^ 2 - 1) ^ 2)) u := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hu1 : 1 + u ≠ 0 := by linarith
  have hu2 : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hα := hasDerivAt_binaryUpperAlpha hu
  have hw1 : HasDerivAt (fun v : ℝ ↦ v / (1 + v)) (1 / (1 + u) ^ 2) u := by
    refine ((hasDerivAt_id' u).div ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u))
      hu1).congr_deriv ?_
    field_simp [hu1]
    ring
  have hw2 : HasDerivAt (fun v : ℝ ↦ 1 / (1 + v)) (-1 / (1 + u) ^ 2) u := by
    refine ((hasDerivAt_const u (1 : ℝ)).div
      ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)) hu1).congr_deriv ?_
    field_simp [hu1]
    ring
  have hexp1 : HasDerivAt (fun v : ℝ ↦ Real.exp (binaryUpperAlpha v))
      (Real.exp (binaryUpperAlpha u) *
        (2 * Real.log 2 * (u ^ 2 - 1 - 2 * u ^ 2 * Real.log u) / (u * (u ^ 2 - 1) ^ 2))) u :=
    hα.exp
  have harg2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 * binaryUpperAlpha v)
      (2 * u * binaryUpperAlpha u + u ^ 2 *
        (2 * Real.log 2 * (u ^ 2 - 1 - 2 * u ^ 2 * Real.log u) / (u * (u ^ 2 - 1) ^ 2))) u := by
    have hp2 : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact hp2.mul hα
  have hexp2 : HasDerivAt (fun v : ℝ ↦ Real.exp (v ^ 2 * binaryUpperAlpha v))
      (Real.exp (u ^ 2 * binaryUpperAlpha u) * (2 * u * binaryUpperAlpha u + u ^ 2 *
        (2 * Real.log 2 * (u ^ 2 - 1 - 2 * u ^ 2 * Real.log u) / (u * (u ^ 2 - 1) ^ 2)))) u :=
    harg2.exp
  refine ((hw1.mul hexp1).add (hw2.mul hexp2)).congr_deriv ?_
  dsimp only [h1, h2, binaryUpperAlpha]
  field_simp [hu0.ne', hu1, hu2]
  ring

private lemma deriv_binaryExpMGF_binaryUpperAlpha_nonneg {u : ℝ} (hu : 1 < u) :
    0 ≤ (h1 u * Real.exp (binaryUpperAlpha u) + h2 u * Real.exp (u ^ 2 * binaryUpperAlpha u)) /
      ((1 + u) * (u ^ 2 - 1) ^ 2) := by
  have hu1 : 0 < 1 + u := by linarith
  have hu2_gt : 1 < u ^ 2 := by nlinarith
  have hα_pos : 0 < binaryUpperAlpha u := by
    dsimp only [binaryUpperAlpha]
    exact div_pos (mul_pos (mul_pos zero_lt_two (Real.log_pos one_lt_two)) (Real.log_pos hu))
      (sub_pos.mpr hu2_gt)
  have hexp_le : Real.exp (binaryUpperAlpha u) ≤ Real.exp (u ^ 2 * binaryUpperAlpha u) := by
    rw [Real.exp_le_exp]
    nlinarith [mul_pos (sub_pos.mpr hu2_gt) hα_pos]
  have hh2 := h2_nonneg hu.le
  have hhSum := hSum_nonneg hu.le
  have hnum : 0 ≤
      h1 u * Real.exp (binaryUpperAlpha u) + h2 u * Real.exp (u ^ 2 * binaryUpperAlpha u) := by
    have hmul :
        h2 u * Real.exp (binaryUpperAlpha u) ≤ h2 u * Real.exp (u ^ 2 * binaryUpperAlpha u) :=
      mul_le_mul_of_nonneg_left hexp_le hh2
    have hsum_mul : 0 ≤ hSum u * Real.exp (binaryUpperAlpha u) :=
      mul_nonneg hhSum (Real.exp_pos _).le
    dsimp only [hSum] at hsum_mul
    linarith
  exact div_nonneg hnum (mul_nonneg hu1.le (sq_nonneg _))

private lemma tendsto_binaryUpperAlpha_nhdsGT_one :
    Tendsto binaryUpperAlpha (𝓝[>] 1) (𝓝 (Real.log 2)) := by
  have hslope : Tendsto (fun v : ℝ ↦ Real.log v / (v - 1)) (𝓝[>] 1) (𝓝 1) := by
    have hlog1 := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
    rw [inv_one] at hlog1
    have hlog1' : Tendsto (fun v : ℝ ↦ Real.log v / (v - 1)) (𝓝[≠] 1) (𝓝 1) := by
      refine hlog1.congr fun v ↦ ?_
      simp [slope_def_field, div_eq_inv_mul]
    exact tendsto_nhdsWithin_mono_left (fun _ hv ↦ ne_of_gt hv) hlog1'
  have hpre : Tendsto (fun v : ℝ ↦ 2 * Real.log 2 / (v + 1)) (𝓝[>] 1) (𝓝 (Real.log 2)) := by
    have hcont : ContinuousAt (fun v : ℝ ↦ 2 * Real.log 2 / (v + 1)) 1 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    have heq : 2 * Real.log 2 / ((1 : ℝ) + 1) = Real.log 2 := by ring
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 heq)
  have hprod : Tendsto (fun v : ℝ ↦ (2 * Real.log 2 / (v + 1)) * (Real.log v / (v - 1)))
      (𝓝[>] 1) (𝓝 (Real.log 2 * 1)) :=
    hpre.mul hslope
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv1 : v - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv)
  have hv2 : v + 1 ≠ 0 := by linarith [show (1 : ℝ) < v from hv]
  have hv3 : v ^ 2 - 1 ≠ 0 := by nlinarith [show (1 : ℝ) < v from hv]
  dsimp only [binaryUpperAlpha]
  field_simp [hv1, hv2, hv3]
  ring

private lemma tendsto_binaryExpMGF_binaryUpperAlpha_nhdsGT_one :
    Tendsto (fun v ↦ binaryExpMGF v (binaryUpperAlpha v)) (𝓝[>] 1) (𝓝 2) := by
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ binaryExpMGF p.1 p.2) (1, Real.log 2) := by
    dsimp only [binaryExpMGF]
    exact ((continuousAt_fst.div (continuousAt_const.add continuousAt_fst) (by norm_num)).mul
      (Real.continuous_exp.continuousAt.comp continuousAt_snd)).add
      ((continuousAt_const.div (continuousAt_const.add continuousAt_fst) (by norm_num)).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_fst.pow 2).mul continuousAt_snd)))
  have hpair : Tendsto (fun v : ℝ ↦ (v, binaryUpperAlpha v)) (𝓝[>] 1) (𝓝 (1, Real.log 2)) := by
    rw [nhds_prod_eq]
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk
      tendsto_binaryUpperAlpha_nhdsGT_one
  have hcomp := hcont.tendsto.comp hpair
  have heval : binaryExpMGF 1 (Real.log 2) = 2 := by
    dsimp only [binaryExpMGF]
    rw [one_pow, one_mul, Real.exp_log two_pos]
    ring
  rwa [heval] at hcomp

/-- For every asymmetry ratio $u > 1$, the binary quadratic-exponential MGF along the threshold
curve $\alpha(u)$ satisfies $G(u, \alpha(u)) \ge 2$. -/
theorem two_le_binaryExpMGF_binaryUpperAlpha {u : ℝ} (hu : 1 < u) :
    2 ≤ binaryExpMGF u (binaryUpperAlpha u) := by
  let F : ℝ → ℝ := fun v ↦ binaryExpMGF v (binaryUpperAlpha v)
  let F' : ℝ → ℝ := fun v ↦
    (h1 v * Real.exp (binaryUpperAlpha v) + h2 v * Real.exp (v ^ 2 * binaryUpperAlpha v)) /
      ((1 + v) * (v ^ 2 - 1) ^ 2)
  have hmono : MonotoneOn F (Set.Ioi 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Ioi 1) ?_
      (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · intro v hv
      have hv1 : 1 < v := hv
      exact (hasDerivAt_binaryExpMGF_binaryUpperAlpha hv1).continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hv
      exact (hasDerivAt_binaryExpMGF_binaryUpperAlpha hv).hasDerivWithinAt
    · rw [interior_Ioi] at hv
      exact deriv_binaryExpMGF_binaryUpperAlpha_nonneg hv
  have hev : ∀ᶠ v : ℝ in 𝓝[>] 1, F v ≤ F u := by
    filter_upwards [Ioo_mem_nhdsGT hu] with v hv
    exact hmono hv.1 hu hv.2.le
  exact le_of_tendsto tendsto_binaryExpMGF_binaryUpperAlpha_nhdsGT_one hev

/-- If $u \ge 1$ and $G(u, a^2) \le 2$, then $|a|\,\tau(u) \le \sqrt{\log 2}$. -/
theorem abs_mul_binarySubgaussianCoeff_le_sqrt_log_two {u a : ℝ} (hu : 1 ≤ u)
    (hG : binaryExpMGF u (a ^ 2) ≤ 2) :
    |a| * binarySubgaussianCoeff u ≤ √(Real.log 2) := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  rcases eq_or_lt_of_le hu with rfl | hgt
  · rw [binarySubgaussianCoeff_one, mul_one]
    have hexp : Real.exp (a ^ 2) ≤ 2 := by
      have hG1 : binaryExpMGF 1 (a ^ 2) = Real.exp (a ^ 2) := by
        dsimp only [binaryExpMGF]
        simp only [one_pow, one_mul]
        ring
      rwa [hG1] at hG
    have ha2 : a ^ 2 ≤ Real.log 2 := (Real.le_log_iff_exp_le two_pos).mpr hexp
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ha2
  · have hu0 : 0 < u := zero_lt_one.trans hgt
    have hlog_u : 0 < Real.log u := Real.log_pos hgt
    have hG_le : binaryExpMGF u (a ^ 2) ≤ binaryExpMGF u (binaryUpperAlpha u) :=
      hG.trans (two_le_binaryExpMGF_binaryUpperAlpha hgt)
    have ha2_le : a ^ 2 ≤ binaryUpperAlpha u :=
      (strictMono_binaryExpMGF hu0).le_iff_le.mp hG_le
    have hcoeff_pos : 0 ≤ binarySubgaussianCoeff u := (binarySubgaussianCoeff_pos hu0).le
    have hcoeff_sq : binarySubgaussianCoeff u ^ 2 = (u ^ 2 - 1) / (2 * Real.log u) := by
      rw [binarySubgaussianCoeff_def, ite_eq_right hgt.ne',
        Real.sq_sqrt (div_pos (by nlinarith) (mul_pos zero_lt_two hlog_u)).le]
    have hsq : (|a| * binarySubgaussianCoeff u) ^ 2 ≤ Real.log 2 := by
      rw [mul_pow, sq_abs, hcoeff_sq]
      calc a ^ 2 * ((u ^ 2 - 1) / (2 * Real.log u))
          ≤ binaryUpperAlpha u * ((u ^ 2 - 1) / (2 * Real.log u)) :=
            mul_le_mul_of_nonneg_right ha2_le
              (div_pos (by nlinarith) (mul_pos zero_lt_two hlog_u)).le
        _ = Real.log 2 := by
            dsimp only [binaryUpperAlpha]
            have hu2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith
            field_simp [hlog_u.ne', hu2_ne]
    exact (Real.le_sqrt (mul_nonneg (abs_nonneg a) hcoeff_pos) hlog2).mpr hsq

end AnalyticBound

/-! ### Main theorem: sharp binary upper bound $\sigma_\mu \le \sqrt{\log 2}$ -/

section MainTheorem

/-- **Proposition 2.9**: For every centered two-point probability measure $\mu \in \mathcal{H}_2$,
its extended sub-Gaussian parameter satisfies $\sigma_\mu \le \sqrt{\log 2}$. -/
theorem momentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ finiteSupportMomentSet 2) :
    momentSubgaussianParam μ ≤ ENNReal.ofReal (√(Real.log 2)) := by
  obtain ⟨u, a, hu, hrep⟩ := exists_binaryCenteredMeasure_of_mem_finiteSupportMomentSet_two hμ
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hlint : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (y ^ 2)) ∂(binaryCenteredMeasure u a) ≤ 2 := by
    rw [← hrep]
    exact hμ.1.1
  rw [lintegral_exp_sq_binaryCenteredMeasure hu0 a, ← ENNReal.ofReal_ofNat,
    ENNReal.ofReal_le_ofReal_iff zero_le_two] at hlint
  rw [momentSubgaussianParam_def, hrep, subgaussianParam_id_binaryCenteredMeasure hu0 a]
  exact ENNReal.ofReal_le_ofReal (abs_mul_binarySubgaussianCoeff_le_sqrt_log_two hu hlint)

/-- **Proposition 2.9 (real-valued)**: For every centered two-point probability measure
$\mu \in \mathcal{H}_2$, its real-valued sub-Gaussian parameter satisfies
$\sigma_\mu \le \sqrt{\log 2}$. -/
theorem rmomentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two
    {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ finiteSupportMomentSet 2) :
    rmomentSubgaussianParam μ ≤ √(Real.log 2) := by
  rw [rmomentSubgaussianParam_eq_toReal]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (momentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two hμ)).trans_eq
    (ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

end MainTheorem

end Papers.arxiv_2507_05928
end
