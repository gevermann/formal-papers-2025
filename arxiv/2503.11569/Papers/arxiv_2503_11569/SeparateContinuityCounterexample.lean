module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to Separate-Continuity Solvability (Section 6.2)

This module constructs an explicit symmetric Fredholm kernel `sepCounterFredK` on
$\mathscr{D} = B(1/2, 1/2)$ and $[0, 1]$ showing that the pointwise univariate slice hypotheses
stated in Lemma 6.2, Theorem 6.3, Theorem 6.4,
and Theorem 6.5 of Okayama (`arXiv:2503.11569v3`) do not suffice without
joint continuity / uniformity: all univariate slices belong to $\mathbf{HC}(\mathscr{D})$ and
$C([0, 1], \mathbb{C})$ and the homogeneous equation $(I - \mathcal{K})f = 0$ has only the
trivial solution $f = 0$, yet $\mathcal{K}\mathbf{1} \notin \mathbf{HC}(\mathscr{D})$ and
$(I - \mathcal{K})u = \mathbf{1}$ admits no solution in $C([0, 1], \mathbb{C})$ or
$\mathbf{HC}(\mathscr{D})$.

## Main declarations

* `Papers.arxiv_2503_11569.sepCounterFredK`, `Papers.arxiv_2503_11569.sepCounterFredK_def`.
* `Papers.arxiv_2503_11569.sepCounterFredK_isMemHC_slices`,
  `Papers.arxiv_2503_11569.sepCounterFredK_continuous_slices`.
* `Papers.arxiv_2503_11569.sepCounterFredK_const_one_not_isMemHC`.
* `Papers.arxiv_2503_11569.sepCounterFredK_homogeneous_trivial_icc`,
  `Papers.arxiv_2503_11569.sepCounterFredK_homogeneous_trivial_hc`.
* `Papers.arxiv_2503_11569.sepCounterFredK_no_solution_icc`,
  `Papers.arxiv_2503_11569.sepCounterFredK_no_solution_hc`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 6.2:
* Lemma 6.2 (`\label{lem:compact}`, lines 1265–1272): `sepCounterFredK_const_one_not_isMemHC`.
* Theorem 6.3 (`\label{thm:u-HC}`, lines 1284–1295): `sepCounterFredK_homogeneous_trivial_hc`,
  `sepCounterFredK_no_solution_hc`.
* Theorem 6.5 (`\label{thm:u-C}`, lines 1335–1349): `sepCounterFredK_continuous_slices`,
  `sepCounterFredK_homogeneous_trivial_icc`, `sepCounterFredK_no_solution_icc`.

## Formalization notes

Documents and disproves the unguarded separate-regularity formulation of Lemma 6.2, Theorem 6.3,
and Theorem 6.5 in Section 6.2 of `VolterraFredholm.tex` (`arXiv:2503.11569v3`); see
`Papers/arxiv_2503_11569/README.md` and `Regularity.lean` for the repaired theorems under joint
continuity (`IsUniformKernelHC` and `ContinuousOn (Function.uncurry kᵢ)`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2503_11569

/-- Symmetric counterexample Fredholm kernel $k_2(z, w) = z w / (2 (z + w)^3)$ away from
$(0, 0)$ and $k_2(0, 0) = 0$. -/
noncomputable def sepCounterFredK (z w : ℂ) : ℂ :=
  if z = 0 ∧ w = 0 then 0 else z * w / (2 * (z + w) ^ 3)

/-- Definitional expansion of `sepCounterFredK`. -/
theorem sepCounterFredK_def (z w : ℂ) :
    sepCounterFredK z w = if z = 0 ∧ w = 0 then 0 else z * w / (2 * (z + w) ^ 3) := by rfl

private lemma sepCounterFredK_eq_div (z w : ℂ) :
    sepCounterFredK z w = z * w / (2 * (z + w) ^ 3) := by
  by_cases h : z = 0 ∧ w = 0 <;> simp [sepCounterFredK_def, h]

private lemma sepCounterFredK_symm (z w : ℂ) : sepCounterFredK z w = sepCounterFredK w z := by
  simp only [sepCounterFredK_eq_div]; ring

private noncomputable def sepCounterFredKReal (t s : ℝ) : ℝ :=
  if t = 0 ∧ s = 0 then 0 else t * s / (2 * (t + s) ^ 3)

private lemma sepCounterFredK_ofReal (t s : ℝ) :
    sepCounterFredK (t : ℂ) (s : ℂ) = (sepCounterFredKReal t s : ℂ) := by
  by_cases h : t = 0 ∧ s = 0
  · simp [sepCounterFredK_def, sepCounterFredKReal, h]
  · have hc : ¬ ((t : ℂ) = 0 ∧ (s : ℂ) = 0) := fun ⟨ht, hs⟩ ↦
      h ⟨Complex.ofReal_injective ht, Complex.ofReal_injective hs⟩
    simp only [sepCounterFredK_def, sepCounterFredKReal, h, hc, ↓reduceIte]
    push_cast; rfl

private lemma sepCounterFredKReal_nonneg {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ sepCounterFredKReal t s := by
  by_cases h : t = 0 ∧ s = 0
  · simp [sepCounterFredKReal, h]
  · simp only [sepCounterFredKReal, h, ↓reduceIte]; positivity

private lemma re_nonneg_of_mem_closure_halfBall {ζ : ℂ}
    (hζ : ζ ∈ closure (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2))) :
    0 ≤ ζ.re ∧ (ζ ≠ 0 → 0 < ζ.re) := by
  have hcl : closure (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) =
      Metric.closedBall ((1 / 2 : ℝ) : ℂ) (1 / 2) :=
    closure_ball _ (by norm_num)
  rw [hcl, Metric.mem_closedBall, Complex.dist_eq] at hζ
  have hnsq : (ζ.re - 1 / 2) ^ 2 + ζ.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hsq : Complex.normSq (ζ - ((1 / 2 : ℝ) : ℂ)) ≤ (1 / 2 : ℝ) ^ 2 :=
      Complex.normSq_eq_norm_sq _ ▸ pow_le_pow_left₀ (norm_nonneg _) hζ 2
    simpa [Complex.normSq_apply, sq] using hsq
  have hsq_le : ζ.re ^ 2 + ζ.im ^ 2 ≤ ζ.re := by linarith
  refine ⟨le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq_le, fun hne ↦ ?_⟩
  have hpos : 0 < ζ.re ^ 2 + ζ.im ^ 2 := by
    have hn : 0 < Complex.normSq ζ := Complex.normSq_pos.mpr hne
    simpa [Complex.normSq_apply, sq] using hn
  exact hpos.trans_le hsq_le

private lemma isAdmissible_halfBall :
    IsAdmissibleStripImageDomain 0 1 (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) := by
  have hball_eq : Metric.ball (((0 + 1) / 2 : ℝ) : ℂ) ((1 - 0) / 2) =
      Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2) := by norm_num
  exact hball_eq ▸ isAdmissibleStripImageDomain_ball zero_lt_one

private lemma sepCounterFredK_isMemHC_right {z : ℂ}
    (hz : z ∈ closure (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2))) :
    IsMemHC (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) (fun w ↦ sepCounterFredK z w) := by
  have hcongr : (fun w ↦ sepCounterFredK z w) = fun w ↦ z * w / (2 * (z + w) ^ 3) :=
    funext (sepCounterFredK_eq_div z)
  rw [hcongr]
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using IsMemHC.const (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) 0
  · have hz_re : 0 < z.re := (re_nonneg_of_mem_closure_halfBall hz).2 hz0
    let U : Set ℂ := {w : ℂ | -(z.re / 2) < w.re}
    have hcl_sub : closure (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) ⊆ U := fun w hw ↦ by
      change -(z.re / 2) < w.re
      linarith [(re_nonneg_of_mem_closure_halfBall hw).1]
    have hdiff_U : DifferentiableOn ℂ (fun w ↦ z * w / (2 * (z + w) ^ 3)) U := fun w hw ↦ by
      have hne : z + w ≠ 0 := by
        intro h0
        have hre : (z + w).re = 0 := by rw [h0]; simp
        change -(z.re / 2) < w.re at hw
        rw [Complex.add_re] at hre; linarith
      have hden : 2 * (z + w) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hne)
      exact (DifferentiableAt.div (DifferentiableAt.mul (differentiableAt_const z)
        differentiableAt_id) (DifferentiableAt.mul (differentiableAt_const 2)
          ((DifferentiableAt.add (differentiableAt_const z) differentiableAt_id).pow 3))
        hden).differentiableWithinAt
    rw [isMemHC_iff]
    exact ⟨hdiff_U.mono (subset_closure.trans hcl_sub), (hdiff_U.mono hcl_sub).continuousOn⟩

/-- Both univariate slices of `sepCounterFredK` belong to `IsMemHC D` across `closure D` for the
admissible strip-image domain $D = B(1/2, 1/2)$. -/
theorem sepCounterFredK_isMemHC_slices :
    let D := Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)
    (∀ z ∈ closure D, IsMemHC D (fun w ↦ sepCounterFredK z w)) ∧
      (∀ w ∈ closure D, IsMemHC D (fun z ↦ sepCounterFredK z w)) := by
  refine ⟨fun z hz ↦ sepCounterFredK_isMemHC_right hz, fun w hw ↦ ?_⟩
  have hcongr : (fun z ↦ sepCounterFredK z w) = fun z ↦ sepCounterFredK w z :=
    funext fun z ↦ sepCounterFredK_symm z w
  rw [hcongr]
  exact sepCounterFredK_isMemHC_right hw

/-- Both univariate slices of `sepCounterFredK` are continuous on `[0, 1]`. -/
theorem sepCounterFredK_continuous_slices :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ sepCounterFredK (t : ℂ) (s : ℂ))) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ sepCounterFredK (t : ℂ) (s : ℂ))) := by
  have hD := isAdmissible_halfBall
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · have hc := (sepCounterFredK_isMemHC_right (hD.mem_closure_of_mem_Icc ht)).continuousOn
    exact hc.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val)
      fun s ↦ hD.mem_closure_of_mem_Icc s.2
  · have hcongr : (fun t : Set.Icc (0 : ℝ) 1 ↦ sepCounterFredK (t : ℂ) (s : ℂ)) =
        fun t : Set.Icc (0 : ℝ) 1 ↦ sepCounterFredK (s : ℂ) (t : ℂ) :=
      funext fun t ↦ sepCounterFredK_symm _ _
    rw [hcongr]
    have hc := (sepCounterFredK_isMemHC_right (hD.mem_closure_of_mem_Icc hs)).continuousOn
    exact hc.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val)
      fun t ↦ hD.mem_closure_of_mem_Icc t.2

private lemma sepCounterFredK_continuousOn_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ)) (Set.Icc 0 1) := by
  have hcont : Continuous (fun s : ℝ ↦
      sepCounterFredK (t : ℂ) ((Set.projIcc 0 1 zero_le_one s : Set.Icc (0 : ℝ) 1) : ℝ)) :=
    (sepCounterFredK_continuous_slices.1 t ht).comp continuous_projIcc
  exact hcont.continuousOn.congr fun s hs ↦ by simp [Set.projIcc_of_mem zero_le_one hs]

private lemma sepCounterFredK_integral_ofReal {t : ℝ} (ht : 0 < t) :
    (∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℂ) (s : ℂ)) = 1 / (4 * ((t : ℂ) + 1) ^ 2) := by
  let F : ℝ → ℂ := fun s ↦
    -(t : ℂ) / (2 * ((t : ℂ) + (s : ℂ))) + (t : ℂ) ^ 2 / (4 * ((t : ℂ) + (s : ℂ)) ^ 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (sepCounterFredK (t : ℂ) (s : ℂ)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hts : (t : ℂ) + (s : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ (t : ℂ) + (x : ℂ)) 1 s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_add (t : ℂ))
    have hF1 := HasDerivAt.div (hasDerivAt_const s (-(t : ℂ))) (HasDerivAt.const_mul (2 : ℂ) h1)
      (mul_ne_zero two_ne_zero hts)
    have hpow := HasDerivAt.pow h1 2
    have hF2 := HasDerivAt.div (hasDerivAt_const s ((t : ℂ) ^ 2))
      (HasDerivAt.const_mul (4 : ℂ) hpow) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hts))
    convert HasDerivAt.add hF1 hF2 using 1
    rw [sepCounterFredK_eq_div]
    dsimp only [Pi.div_apply, Pi.pow_apply]
    norm_num
    field_simp [hts]; ring
  have hcont : ContinuousOn (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ)) (Set.uIcc 0 1) := by
    rw [show (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ)) =
        fun s : ℝ ↦ (t : ℂ) * (s : ℂ) / (2 * ((t : ℂ) + (s : ℂ)) ^ 3) from
      funext fun s ↦ sepCounterFredK_eq_div _ _]
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hts : (t : ℂ) + (s : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [hs.1]
    have hden : 2 * ((t : ℂ) + (s : ℂ)) ^ 3 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hts)
    exact (ContinuousAt.div (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      (continuousAt_const.mul ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow
        3)) hden).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht1 : (t : ℂ) + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    rw [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  dsimp [F]; field_simp [ht0, ht1]; ring

private lemma sepCounterFredKReal_continuousOn_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun s : ℝ ↦ sepCounterFredKReal t s) (Set.Icc 0 1) := by
  have hre : (fun s : ℝ ↦ sepCounterFredKReal t s) =
      fun s : ℝ ↦ (sepCounterFredK (t : ℂ) (s : ℂ)).re := by
    ext s; rw [sepCounterFredK_ofReal, Complex.ofReal_re]
  rw [hre]
  exact Complex.continuous_re.comp_continuousOn (sepCounterFredK_continuousOn_Icc ht)

private lemma sepCounterFredKReal_integral_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, sepCounterFredKReal t s ≤ 1 / 4 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have h0 : (fun s : ℝ ↦ sepCounterFredKReal 0 s) = fun _ ↦ 0 := by
      ext s; by_cases hs : s = 0 <;> simp [sepCounterFredKReal, hs]
    rw [h0]; norm_num
  · have hint : IntervalIntegrable (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ))
        MeasureTheory.volume 0 1 :=
      ((sepCounterFredK_continuousOn_Icc ht).mono
        (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hc := (intervalIntegral.intervalIntegral_re hint).symm
    have hce : (fun s : ℝ ↦ RCLike.re (sepCounterFredK (t : ℂ) (s : ℂ))) =
        sepCounterFredKReal t := by
      ext s; rw [sepCounterFredK_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
    rw [← hce, ← hc, sepCounterFredK_integral_ofReal ht_pos]
    have hre : RCLike.re (1 / (4 * ((t : ℂ) + 1) ^ 2)) = 1 / (4 * (t + 1) ^ 2) := by
      have hcast : (1 / (4 * ((t : ℂ) + 1) ^ 2)) = (((1 / (4 * (t + 1) ^ 2) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]
    rw [hre]
    have hden : 4 ≤ 4 * (t + 1) ^ 2 := by nlinarith [ht_pos]
    exact (one_div_le_one_div_of_le (by norm_num) hden).trans_eq (by ring)

private lemma sepCounterFredK_norm_integral_mul_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Icc 0 1)) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℂ) (s : ℂ) * g s‖ ≤ (1 / 4 : ℝ) * M := by
  have hi_norm : IntervalIntegrable (fun s : ℝ ↦ ‖sepCounterFredK (t : ℂ) (s : ℂ) * g s‖)
      MeasureTheory.volume 0 1 :=
    ((((sepCounterFredK_continuousOn_Icc ht).mul hg_cont).norm).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hii : IntervalIntegrable (fun s : ℝ ↦ M * sepCounterFredKReal t s)
      MeasureTheory.volume 0 1 :=
    ((continuousOn_const.mul (sepCounterFredKReal_continuousOn_Icc ht)).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hbi : ∫ s in (0 : ℝ)..1, ‖sepCounterFredK (t : ℂ) (s : ℂ) * g s‖ ≤
      ∫ s in (0 : ℝ)..1, M * sepCounterFredKReal t s :=
    intervalIntegral.integral_mono_on zero_le_one hi_norm hii fun s hs ↦ by
      rw [norm_mul, sepCounterFredK_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (sepCounterFredKReal_nonneg ht.1 hs.1), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg s hs) (sepCounterFredKReal_nonneg ht.1 hs.1)
  calc _ ≤ ∫ s in (0 : ℝ)..1, ‖sepCounterFredK (t : ℂ) (s : ℂ) * g s‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M * sepCounterFredKReal t s := hbi
    _ = M * ∫ s in (0 : ℝ)..1, sepCounterFredKReal t s := intervalIntegral.integral_const_mul _ _
    _ ≤ M * (1 / 4) := mul_le_mul_of_nonneg_left (sepCounterFredKReal_integral_le ht) hM
    _ = (1 / 4) * M := mul_comm _ _

/-- Separate-continuity counterexample on `HC(B(1/2, 1/2))`: although all univariate slices of
`sepCounterFredK` lie in `HC(B(1/2, 1/2))`, the Fredholm operator applied to `1 ∈ HC(B(1/2, 1/2))`
fails continuity at `0` and therefore does not map `HC(B(1/2, 1/2))` into `HC(B(1/2, 1/2))`. -/
theorem sepCounterFredK_const_one_not_isMemHC :
    ¬ IsMemHC (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2))
        (fun z ↦ ∫ s in (0 : ℝ)..1, sepCounterFredK z (s : ℂ) * 1) := by
  intro hHC
  set D := Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)
  set T : ℂ → ℂ := fun z ↦ ∫ s in (0 : ℝ)..1, sepCounterFredK z (s : ℂ) * 1
  have hD := isAdmissible_halfBall
  have hT0 : T 0 = 0 := by
    have h0 : (fun s : ℝ ↦ sepCounterFredK 0 (s : ℂ) * 1) = fun _ ↦ 0 := by
      ext s; simp [sepCounterFredK_eq_div]
    dsimp [T]; rw [h0]; simp
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
    (hHC.continuousOn 0 hD.left_mem_closure) (1 / 16) (by norm_num)
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
  have ht_le : t ≤ 1 := min_le_right _ _
  have ht_lt : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hdist : dist (t : ℂ) 0 < δ := by
    simpa [Complex.dist_eq, Complex.norm_real, abs_of_pos ht_pos] using ht_lt
  have hlt := hcont (hD.mem_closure_of_mem_Icc ⟨ht_pos.le, ht_le⟩) hdist
  rw [hT0, dist_zero_right] at hlt
  have hTt : T (t : ℂ) = 1 / (4 * ((t : ℂ) + 1) ^ 2) := by
    dsimp [T]; simp only [mul_one]; exact sepCounterFredK_integral_ofReal ht_pos
  rw [hTt] at hlt
  have hnorm : ‖(1 : ℂ) / (4 * ((t : ℂ) + 1) ^ 2)‖ = 1 / (4 * (t + 1) ^ 2) := by
    have hcast : (1 : ℂ) / (4 * ((t : ℂ) + 1) ^ 2) = (((1 / (4 * (t + 1) ^ 2) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm] at hlt
  have hge : (1 / 16 : ℝ) ≤ 1 / (4 * (t + 1) ^ 2) := by
    have hden : 4 * (t + 1) ^ 2 ≤ 16 := by nlinarith
    exact (one_div_le_one_div_of_le (by positivity) hden).trans_eq (by norm_num)
  linarith

/-- The homogeneous equation `(I - K) f = 0` for `sepCounterFredK` has only the trivial solution
`f = 0` on `C(Set.Icc 0 1, ℂ)`. -/
theorem sepCounterFredK_homogeneous_trivial_icc :
    ∀ f : C(Set.Icc (0 : ℝ) 1, ℂ),
      (∀ t : Set.Icc (0 : ℝ) 1,
        f t - ∫ s in (0 : ℝ)..1,
          sepCounterFredK (t : ℝ) (s : ℂ) * f (Set.projIcc 0 1 zero_le_one s) = 0) →
      f = 0 := by
  intro f hf
  have hnorm_le : ∀ t : Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ (1 / 4 : ℝ) * ‖f‖ := fun t ↦ by
    rw [sub_eq_zero.mp (hf t)]
    exact sepCounterFredK_norm_integral_mul_le t.2
      (f.continuous.comp continuous_projIcc).continuousOn (norm_nonneg f) fun s _ ↦
      ContinuousMap.norm_coe_le_norm f _
  have hf_norm : ‖f‖ ≤ (1 / 4 : ℝ) * ‖f‖ :=
    (ContinuousMap.norm_le f (by positivity)).mpr hnorm_le
  exact norm_eq_zero.mp (by linarith [norm_nonneg f])

/-- The homogeneous equation `(I - K) u = 0` on $D = B(1/2, 1/2)$ for `sepCounterFredK` has only
the trivial solution `u = 0` on `closure D` among functions `u` satisfying `IsMemHC D u`. -/
theorem sepCounterFredK_homogeneous_trivial_hc :
    ∀ u : ℂ → ℂ, IsMemHC (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) u →
      (∀ z ∈ Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2),
        u z - ∫ s in (0 : ℝ)..1, sepCounterFredK z (s : ℂ) * u (s : ℂ) = 0) →
      ∀ z ∈ closure (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)), u z = 0 := by
  intro u hu hsol
  set D := Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)
  have hD := isAdmissible_halfBall
  let f : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun t ↦ u (t : ℝ), hu.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp continuous_subtype_val)
      fun t ↦ hD.mem_closure_of_mem_Icc t.2⟩
  have hf_cont_proj : ContinuousOn (fun s : ℝ ↦ u (s : ℂ)) (Set.Icc 0 1) :=
    hu.continuousOn.comp (Complex.continuous_ofReal.continuousOn) fun s hs ↦
      hD.mem_closure_of_mem_Icc hs
  have hIoo_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖u (t : ℂ)‖ ≤ (1 / 4 : ℝ) * ‖f‖ := fun t ht ↦ by
    rw [sub_eq_zero.mp (hsol (t : ℂ) (hD.mem_of_mem_Ioo ht))]
    exact sepCounterFredK_norm_integral_mul_le ⟨ht.1.le, ht.2.le⟩ hf_cont_proj (norm_nonneg f)
      fun s hs ↦ by simpa [f] using ContinuousMap.norm_coe_le_norm f ⟨s, hs⟩
  have hf_le : ‖f‖ ≤ (1 / 4 : ℝ) * ‖f‖ := by
    refine (ContinuousMap.norm_le f (by positivity)).mpr fun t ↦ ?_
    have ht_mem : (t : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]; exact t.2
    by_contra hlt; push Not at hlt
    let ε : ℝ := ‖f t‖ - (1 / 4 : ℝ) * ‖f‖
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt
      ε (sub_pos.mpr hlt)
    obtain ⟨s, hs_Ioo, hs_dist⟩ := Metric.mem_closure_iff.mp ht_mem δ hδ
    have hs_norm : ‖f ⟨s, hs_Ioo.1.le, hs_Ioo.2.le⟩ - f t‖ < ε := by
      simpa [dist_eq_norm] using hcont
        (by simpa [Subtype.dist_eq, Real.dist_eq, dist_comm] using hs_dist)
    have h1 := hIoo_le s hs_Ioo
    have h2 := norm_sub_norm_le (f t) (f ⟨s, hs_Ioo.1.le, hs_Ioo.2.le⟩)
    rw [norm_sub_rev] at hs_norm
    have hfeq : f ⟨s, hs_Ioo.1.le, hs_Ioo.2.le⟩ = u (s : ℂ) := rfl
    rw [hfeq] at hs_norm h2
    dsimp [ε] at hs_norm
    linarith
  have hf0 : f = 0 := norm_eq_zero.mp (by linarith [norm_nonneg f])
  have hu_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, u (t : ℂ) = 0 := fun t ht ↦ by
    simpa [f] using ContinuousMap.congr_fun hf0 ⟨t, ht.1.le, ht.2.le⟩
  let m : ℝ := 1 / 2
  let x : ℕ → ℝ := fun n ↦ m + (1 / 2 : ℝ) / ((n : ℝ) + 2)
  have hx_mem : ∀ n : ℕ, x n ∈ Set.Ioo (0 : ℝ) 1 ∧ (x n : ℂ) ≠ (m : ℂ) := fun n ↦ by
    have hpos : 0 < (1 / 2 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hlt : (1 / 2 : ℝ) / ((n : ℝ) + 2) < 1 / 2 :=
      div_lt_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨⟨by dsimp [x, m]; linarith, by dsimp [x, m]; linarith⟩, fun heq ↦ ?_⟩
    have hre : x n = m := Complex.ofReal_injective heq
    dsimp [x] at hre; linarith
  have hx_tend : Tendsto (fun n : ℕ ↦ (x n : ℂ)) atTop (𝓝[≠] (m : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hx_mem n).2⟩
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    exact (Complex.continuous_ofReal.tendsto m).comp
      (by simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden))
  have hfreq : ∃ᶠ z in 𝓝[≠] (m : ℂ), u z = 0 := by
    rw [Filter.frequently_iff]; intro V hV
    obtain ⟨n, hn⟩ := (hx_tend.eventually hV).exists
    exact ⟨(x n : ℂ), hn, hu_Ioo (x n) (hx_mem n).1⟩
  have hm_mem : ((m : ℝ) : ℂ) ∈ D := Metric.mem_ball_self (by norm_num)
  have hu_dom : ∀ z ∈ D, u z = 0 := fun z hz ↦
    (DifferentiableOn.analyticOnNhd hu.differentiableOn hD.isOpen)
      |>.eqOn_zero_of_preconnected_of_frequently_eq_zero hD.isPreconnected hm_mem hfreq hz
  intro z hz; by_contra hne
  have hcl : z ∈ closure {w ∈ D | u w = 0} :=
    closure_mono (fun w (hw : w ∈ D) ↦ (⟨hw, hu_dom w hw⟩ : w ∈ {w ∈ D | u w = 0})) hz
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hu.continuousOn z hz)
    (‖u z‖) (norm_pos_iff.mpr hne)
  obtain ⟨w, ⟨hwD, hwu⟩, hwdist⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  have hlt := hcont (subset_closure hwD) (by simpa [dist_comm] using hwdist)
  rw [hwu, dist_zero_left] at hlt; linarith

/-- Separate-continuity solvability counterexample on `C(Set.Icc 0 1, ℂ)`: even though both
univariate slices of `sepCounterFredK` are continuous on `[0, 1]` and the homogeneous equation
`(I - K) f = 0` has only the trivial solution `f = 0`, the equation `(I - K) u = 1` admits no
continuous solution `u : C(Set.Icc 0 1, ℂ)`. -/
theorem sepCounterFredK_no_solution_icc :
    ¬ ∃ u : C(Set.Icc (0 : ℝ) 1, ℂ),
      ∀ t : Set.Icc (0 : ℝ) 1,
        u t - ∫ s in (0 : ℝ)..1,
          sepCounterFredK (t : ℝ) (s : ℂ) * u (Set.projIcc 0 1 zero_le_one s) = 1 := by
  rintro ⟨u, hu⟩
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.mp
    (u.continuous.continuousAt (x := ⟨0, by norm_num, by norm_num⟩)) (1 / 16) (by norm_num)
  have hu0 : u ⟨0, by norm_num, by norm_num⟩ = 1 := by
    have h := hu ⟨0, by norm_num, by norm_num⟩
    have h0 : (fun s : ℝ ↦ sepCounterFredK (0 : ℂ) (s : ℂ) *
        u (Set.projIcc 0 1 zero_le_one s)) = fun _ ↦ 0 := by
      ext s; simp [sepCounterFredK_eq_div]
    change u ⟨0, by norm_num, by norm_num⟩ -
      ∫ s in (0 : ℝ)..1, sepCounterFredK (0 : ℂ) (s : ℂ) *
        u (Set.projIcc 0 1 zero_le_one s) = 1 at h
    rw [h0] at h; simpa [sub_zero] using h
  let δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hu_close : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) δ),
      ‖u ⟨s, hs.1, hs.2.trans hδ_le1⟩ - 1‖ < 1 / 16 := by
    intro s hs
    have hdist : dist (⟨s, hs.1, hs.2.trans hδ_le1⟩ : Set.Icc (0 : ℝ) 1)
        ⟨0, by norm_num, by norm_num⟩ < δ₀ := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀))
    rw [← hu0]; simpa [dist_eq_norm] using hcont hdist
  let t : ℝ := min (δ / 2) (min (1 / 10 : ℝ) (δ ^ 2 / (8 * (‖u‖ + 1))))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (lt_min (by norm_num) (by positivity))
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht_le_10 : t ≤ 1 / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_tail : t ≤ δ ^ 2 / (8 * (‖u‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_lt_δ.le.trans hδ_le1⟩
  have hu_t_close : ‖u ⟨t, ht_Icc⟩ - 1‖ < 1 / 16 := hu_close t ⟨ht_pos.le, ht_lt_δ.le⟩
  have hdiff_eq : u ⟨t, ht_Icc⟩ - 1 = ∫ s in (0 : ℝ)..1,
      sepCounterFredK (t : ℂ) (s : ℂ) * u (Set.projIcc 0 1 zero_le_one s) := by
    have h := hu ⟨t, ht_Icc⟩; linear_combination h
  have hck : ContinuousOn (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ)) (Set.Icc 0 1) :=
    sepCounterFredK_continuousOn_Icc ht_Icc
  have hcu : ContinuousOn (fun s : ℝ ↦ u (Set.projIcc 0 1 zero_le_one s) - 1) (Set.Icc 0 1) :=
    ((u.continuous.comp continuous_projIcc).sub continuous_const).continuousOn
  have hprod_int : IntervalIntegrable
      (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1))
      MeasureTheory.volume 0 1 :=
    ((hck.mul hcu).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hk_int : IntervalIntegrable (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ))
      MeasureTheory.volume 0 1 :=
    (hck.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hsplit : (∫ s in (0 : ℝ)..1,
      sepCounterFredK (t : ℂ) (s : ℂ) * u (Set.projIcc 0 1 zero_le_one s)) =
      (∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℂ) (s : ℂ)) +
        ((∫ s in (0 : ℝ)..δ,
            sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)) +
          (∫ s in δ..1,
            sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1))) := by
    have h1 : (fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ) * u (Set.projIcc 0 1 zero_le_one s)) =
        fun s : ℝ ↦ sepCounterFredK (t : ℂ) (s : ℂ) +
          sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1) := by
      ext s; ring
    rw [h1, intervalIntegral.integral_add hk_int hprod_int]
    have hδ_uIcc : δ ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_le1⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hprod_int.mono_set (Set.uIcc_subset_uIcc_left hδ_uIcc))
      (hprod_int.mono_set (Set.uIcc_subset_uIcc_right hδ_uIcc))
    rw [← hadd]
  have hp1 : (1 / 5 : ℝ) < ‖∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℂ) (s : ℂ)‖ := by
    rw [sepCounterFredK_integral_ofReal ht_pos]
    have hcast : (1 : ℂ) / (4 * ((t : ℂ) + 1) ^ 2) = (((1 / (4 * (t + 1) ^ 2) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden : 4 * (t + 1) ^ 2 < 5 := by nlinarith
    exact (one_div_lt_one_div_of_lt (by positivity) hden).trans_eq' (by norm_num)
  have hp2 : ‖∫ s in (0 : ℝ)..δ,
      sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖ ≤ 1 / 64 := by
    have hδ_uIcc : δ ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_le1⟩
    have hi_norm : IntervalIntegrable
        (fun s : ℝ ↦ ‖sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖)
        MeasureTheory.volume 0 δ :=
      ((((hck.mul hcu).norm).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable).mono_set
        (Set.uIcc_subset_uIcc_left hδ_uIcc)
    have hii : IntervalIntegrable (fun s : ℝ ↦ (1 / 16 : ℝ) * sepCounterFredKReal t s)
        MeasureTheory.volume 0 δ :=
      ((continuousOn_const.mul ((sepCounterFredKReal_continuousOn_Icc ht_Icc).mono
        (Set.Icc_subset_Icc_right hδ_le1))).mono
        (by rw [uIcc_of_le hδ_pos.le])).intervalIntegrable
    have hbi : ∫ s in (0 : ℝ)..δ,
          ‖sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖ ≤
        ∫ s in (0 : ℝ)..δ, (1 / 16 : ℝ) * sepCounterFredKReal t s :=
      intervalIntegral.integral_mono_on hδ_pos.le hi_norm hii fun s hs ↦ by
        have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ_le1⟩
        rw [norm_mul, sepCounterFredK_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (sepCounterFredKReal_nonneg ht_pos.le hs.1), mul_comm]
        have hu_s : ‖u (Set.projIcc 0 1 zero_le_one s) - 1‖ ≤ 1 / 16 := by
          rw [Set.projIcc_of_mem zero_le_one hs1]
          exact (hu_close s hs).le
        exact mul_le_mul_of_nonneg_right hu_s (sepCounterFredKReal_nonneg ht_pos.le hs.1)
    have hir : IntervalIntegrable (fun s : ℝ ↦ sepCounterFredKReal t s)
        MeasureTheory.volume 0 1 :=
      ((sepCounterFredKReal_continuousOn_Icc ht_Icc).mono
        (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hadd_r := intervalIntegral.integral_add_adjacent_intervals
      (hir.mono_set (Set.uIcc_subset_uIcc_left hδ_uIcc))
      (hir.mono_set (Set.uIcc_subset_uIcc_right hδ_uIcc))
    have hnonneg_tail : 0 ≤ ∫ s in δ..1, sepCounterFredKReal t s :=
      intervalIntegral.integral_nonneg hδ_le1 fun s hs ↦
        sepCounterFredKReal_nonneg ht_pos.le (hδ_pos.le.trans hs.1)
    have hsub : ∫ s in (0 : ℝ)..δ, sepCounterFredKReal t s ≤
        ∫ s in (0 : ℝ)..1, sepCounterFredKReal t s := by linarith
    calc _ ≤ ∫ s in (0 : ℝ)..δ,
          ‖sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hδ_pos.le
      _ ≤ ∫ s in (0 : ℝ)..δ, (1 / 16 : ℝ) * sepCounterFredKReal t s := hbi
      _ = (1 / 16) * ∫ s in (0 : ℝ)..δ, sepCounterFredKReal t s :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / 16) * (1 / 4) := mul_le_mul_of_nonneg_left
          (hsub.trans (sepCounterFredKReal_integral_le ht_Icc)) (by norm_num)
      _ = 1 / 64 := by norm_num
  have hp3 : ‖∫ s in δ..1,
      sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖ ≤ 1 / 16 := by
    have hb : ‖∫ s in δ..1,
        sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖ ≤
        (t / (2 * δ ^ 2)) * (‖u‖ + 1) * |1 - δ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le hδ_le1] at hs
      have hs0 : 0 ≤ s := hδ_pos.le.trans hs.1.le
      have hk_le : ‖sepCounterFredK (t : ℂ) (s : ℂ)‖ ≤ t / (2 * δ ^ 2) := by
        rw [sepCounterFredK_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (sepCounterFredKReal_nonneg ht_pos.le hs0)]
        have hne0 : ¬ (t = 0 ∧ s = 0) := fun h ↦ ht_pos.ne' h.1
        simp only [sepCounterFredKReal, hne0, ↓reduceIte]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsδ : δ ≤ s := hs.1.le
        have hpow1 : δ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hδ_pos.le hsδ 2
        have hpow2 : s ^ 3 ≤ (t + s) ^ 3 := pow_le_pow_left₀ hs0 (by linarith) 3
        nlinarith [mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ t * s),
          mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ t)]
      have hu_le : ‖u (Set.projIcc 0 1 zero_le_one s) - 1‖ ≤ ‖u‖ + 1 :=
        (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm u _) (by norm_num))
      rw [norm_mul]
      exact mul_le_mul hk_le hu_le (norm_nonneg _) (by positivity)
    have hlen : |1 - δ| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hδ_le1)]; linarith
    have hprod_le : (t / (2 * δ ^ 2)) * (‖u‖ + 1) ≤ 1 / 16 := by
      have hmul : (t / (2 * δ ^ 2)) * (‖u‖ + 1) ≤
          ((δ ^ 2 / (8 * (‖u‖ + 1))) / (2 * δ ^ 2)) * (‖u‖ + 1) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ht_le_tail (by positivity)) (by positivity)
      have hsimp : ((δ ^ 2 / (8 * (‖u‖ + 1))) / (2 * δ ^ 2)) * (‖u‖ + 1) = 1 / 16 := by
        have h1 : δ ≠ 0 := hδ_pos.ne'
        have h2 : ‖u‖ + 1 ≠ 0 := by positivity
        field_simp [h1, h2]; norm_num
      exact hmul.trans_eq hsimp
    calc _ ≤ (t / (2 * δ ^ 2)) * (‖u‖ + 1) * |1 - δ| := hb
      _ ≤ (t / (2 * δ ^ 2)) * (‖u‖ + 1) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ ≤ 1 / 16 := by linarith [hprod_le]
  have htri : ‖∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℂ) (s : ℂ)‖ -
      (‖∫ s in (0 : ℝ)..δ,
          sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖ +
        ‖∫ s in δ..1,
          sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)‖) ≤
      ‖u ⟨t, ht_Icc⟩ - 1‖ := by
    rw [hdiff_eq, hsplit]
    set A : ℂ := ∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℂ) (s : ℂ)
    set B₁ : ℂ := ∫ s in (0 : ℝ)..δ,
      sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)
    set B₂ : ℂ := ∫ s in δ..1,
      sepCounterFredK (t : ℂ) (s : ℂ) * (u (Set.projIcc 0 1 zero_le_one s) - 1)
    have h2 := norm_add_le (A + (B₁ + B₂)) (-(B₁ + B₂))
    rw [add_neg_cancel_right, norm_neg] at h2
    have h3 := norm_add_le B₁ B₂
    linarith
  linarith

/-- Separate-continuity solvability counterexample on `HC(B(1/2, 1/2))`: there is no `u`
satisfying `IsMemHC (B(1/2, 1/2)) u` that solves `(I - K) u = 1` on `closure (B(1/2, 1/2))` for
`sepCounterFredK`. -/
theorem sepCounterFredK_no_solution_hc :
    ¬ ∃ u : ℂ → ℂ, IsMemHC (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)) u ∧
      ∀ z ∈ closure (Metric.ball ((1 / 2 : ℝ) : ℂ) (1 / 2)),
        u z - ∫ s in (0 : ℝ)..1, sepCounterFredK z (s : ℂ) * u (s : ℂ) = 1 := by
  rintro ⟨u, huHC, hu⟩
  have hD := isAdmissible_halfBall
  refine sepCounterFredK_no_solution_icc ⟨⟨fun t ↦ u (t : ℝ),
    huHC.continuousOn.comp_continuous (Complex.continuous_ofReal.comp continuous_subtype_val)
      fun t ↦ hD.mem_closure_of_mem_Icc t.2⟩, fun t ↦ ?_⟩
  have hcongr : (∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℝ) (s : ℂ) *
      u (Set.projIcc 0 1 zero_le_one s : ℝ)) =
      ∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℝ) (s : ℂ) * u (s : ℂ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      simp [Set.projIcc_of_mem zero_le_one hs]
  change u (t : ℝ) - (∫ s in (0 : ℝ)..1, sepCounterFredK (t : ℝ) (s : ℂ) *
      u (Set.projIcc 0 1 zero_le_one s : ℝ)) = 1
  rw [hcongr]
  exact hu (t : ℝ) (hD.mem_closure_of_mem_Icc t.2)

end Papers.arxiv_2503_11569
