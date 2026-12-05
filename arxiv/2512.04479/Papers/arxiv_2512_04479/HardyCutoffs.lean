module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.StabilityGluing

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Quintic Cutoffs, Weak Leibniz Rule, and Hardy Collar Estimates

Smooth quintic $C^2$ transition cutoffs, a 1D weak Leibniz multiplication rule in $H^1(a, b)$,
and 1D Hardy/Poincaré collar $L^2$ bounds for `BarH2 lam` functions vanishing to second order at
the collar endpoints, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_04479.quinticStep`, `Papers.arxiv_2512_04479.quinticStep_def`,
  `Papers.arxiv_2512_04479.quinticStepDeriv`, `Papers.arxiv_2512_04479.quinticStepDeriv_def`,
  `Papers.arxiv_2512_04479.quinticStepDeriv2`, `Papers.arxiv_2512_04479.quinticStepDeriv2_def`,
  `Papers.arxiv_2512_04479.continuous_quinticStepDeriv`,
  `Papers.arxiv_2512_04479.continuous_quinticStepDeriv2`,
  `Papers.arxiv_2512_04479.hasDerivAt_quinticStep`,
  `Papers.arxiv_2512_04479.hasDerivAt_quinticStepDeriv`,
  `Papers.arxiv_2512_04479.quinticStep_bounds`.
* `Papers.arxiv_2512_04479.hasWeakLineDerivOn_mul_of_hasDerivAt`.
* `Papers.arxiv_2512_04479.hardy_collar_bound`,
  `Papers.arxiv_2512_04479.collar_cutoff_L2_bound`.

## Source correspondence

* `1D_Dissipation.tex`:
  * Section 4.3, Theorem 4.2: smooth cutoff functions, weak product rule, and
    Hardy-type boundary-collar estimates used in proving density of variations supported away from
    $\mathcal{B}_h$ inside $\mathcal{S}_h^2$.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section HardyCutoffs

variable {lam : ℝ}

/-- Quintic `C²` transition step on `[0, 1]`: `quinticStep 0 = 0`, `quinticStep 1 = 1`, with zero
first and second derivatives at `0` and `1` and bounded derivatives on `ℝ`. -/
def quinticStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 1 else 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3

theorem quinticStep_def (s : ℝ) :
    quinticStep s =
      if s ≤ 0 then 0 else if 1 ≤ s then 1 else 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3 := by
  rfl

theorem quinticStep_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : quinticStep s = 0 := by
  rw [quinticStep_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

theorem quinticStep_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : quinticStep s = 1 := by
  rw [quinticStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

/-- First derivative of `quinticStep`. -/
def quinticStepDeriv (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 * (1 - s) ^ 2

theorem quinticStepDeriv_def (s : ℝ) :
    quinticStepDeriv s =
      if s ≤ 0 then 0 else if 1 ≤ s then 0 else 30 * s ^ 2 * (1 - s) ^ 2 := by
  rfl

theorem quinticStepDeriv_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) :
    quinticStepDeriv s = 0 := by
  rw [quinticStepDeriv_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

theorem quinticStepDeriv_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    quinticStepDeriv s = 0 := by
  rw [quinticStepDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

/-- Second derivative of `quinticStep`. -/
def quinticStepDeriv2 (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s * (1 - s) * (1 - 2 * s)

theorem quinticStepDeriv2_def (s : ℝ) :
    quinticStepDeriv2 s =
      if s ≤ 0 then 0 else if 1 ≤ s then 0 else 60 * s * (1 - s) * (1 - 2 * s) := by
  rfl

theorem quinticStepDeriv2_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) :
    quinticStepDeriv2 s = 0 := by
  rw [quinticStepDeriv2_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

theorem quinticStepDeriv2_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    quinticStepDeriv2 s = 0 := by
  rw [quinticStepDeriv2_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

theorem continuous_quinticStepDeriv : Continuous quinticStepDeriv := by
  let q : ℝ → ℝ := fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2
  have hproj : quinticStepDeriv = fun s ↦ q (projIcc 0 1 zero_le_one s) := funext fun s ↦ by
    dsimp [quinticStepDeriv, q]
    split_ifs with h1 h2
    · rw [projIcc_of_le_left zero_le_one h1]; simp
    · rw [projIcc_of_right_le zero_le_one h2]; simp
    · push Not at h1 h2; rw [projIcc_of_mem zero_le_one ⟨h1.le, h2.le⟩]
  rw [hproj]
  exact (by fun_prop : Continuous q).comp (continuous_subtype_val.comp continuous_projIcc)

theorem continuous_quinticStepDeriv2 : Continuous quinticStepDeriv2 := by
  let p : ℝ → ℝ := fun s ↦ 60 * s * (1 - s) * (1 - 2 * s)
  have hproj : quinticStepDeriv2 = fun s ↦ p (projIcc 0 1 zero_le_one s) := funext fun s ↦ by
    dsimp [quinticStepDeriv2, p]
    split_ifs with h1 h2
    · rw [projIcc_of_le_left zero_le_one h1]; simp
    · rw [projIcc_of_right_le zero_le_one h2]; simp
    · push Not at h1 h2; rw [projIcc_of_mem zero_le_one ⟨h1.le, h2.le⟩]
  rw [hproj]
  exact (by fun_prop : Continuous p).comp (continuous_subtype_val.comp continuous_projIcc)

/-- Helper: if `F` is continuous on `ℝ` and `HasDerivAt F (F' t) t` holds for all
`t ∉ ({0, 1} : Set ℝ)` with `F'` continuous on `ℝ`, then `HasDerivAt F (F' s) s` holds at every
`s : ℝ`. -/
private lemma hasDerivAt_of_off_zero_one {F F' : ℝ → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ t : ℝ, t ≠ 0 → t ≠ 1 → HasDerivAt F (F' t) t) (s : ℝ) :
    HasDerivAt F (F' s) s := by
  let P : ℝ → ℝ := fun x ↦ F 0 + ∫ t in (0 : ℝ)..x, F' t
  have hdP : ∀ x, HasDerivAt P (F' x) x := fun x ↦ by
    simpa [P] using (intervalIntegral.integral_hasDerivAt_right (hF'.intervalIntegrable 0 x)
      (hF'.stronglyMeasurableAtFilter volume (𝓝 x)) hF'.continuousAt).const_add (F 0)
  have hstep : ∀ a b : ℝ, a < b → (∀ t ∈ Ioo a b, t ≠ 0 ∧ t ≠ 1) → F b - F a = P b - P a := by
    intro a b hab hno
    have hdiff : ∀ t ∈ Ioo a b, HasDerivAt (F - P) 0 t := fun t ht ↦ by
      simpa using (hd t (hno t ht).1 (hno t ht).2).sub (hdP t)
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (F - P) (fun _ ↦ 0) hab
      (hF.sub (by fun_prop : Continuous fun x ↦ F 0 + ∫ t in (0 : ℝ)..x, F' t)).continuousOn
      hdiff
    simp only [Pi.sub_apply] at hsl
    have h0 := (div_eq_iff (sub_ne_zero.2 hab.ne')).1 hsl.symm
    linarith
  have heq : F = P := funext fun x ↦ by
    have hP0 : P 0 = F 0 := by simp [P]
    rcases lt_trichotomy x 0 with hx0 | rfl | hx_pos
    · linarith [hstep x 0 hx0 fun t ht ↦ ⟨ht.2.ne, by linarith [ht.2]⟩]
    · exact hP0.symm
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx_gt1
      · linarith [hstep 0 x hx_pos fun t ht ↦ ⟨ht.1.ne', by linarith [ht.2]⟩]
      · linarith [hstep 0 1 zero_lt_one fun t ht ↦ ⟨ht.1.ne', ht.2.ne⟩]
      · linarith [hstep 0 1 zero_lt_one fun t ht ↦ ⟨ht.1.ne', ht.2.ne⟩,
          hstep 1 x hx_gt1 fun t ht ↦ ⟨by linarith [ht.1], ht.1.ne'⟩]
  rw [heq]; exact hdP s

theorem hasDerivAt_quinticStep (s : ℝ) :
    HasDerivAt quinticStep (quinticStepDeriv s) s := by
  have hcont : Continuous quinticStep := by
    let p0 : ℝ → ℝ := fun x ↦ 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3
    have hproj : quinticStep = fun x ↦ p0 (projIcc 0 1 zero_le_one x) := funext fun x ↦ by
      dsimp [quinticStep, p0]
      split_ifs with h1 h2
      · rw [projIcc_of_le_left zero_le_one h1]; norm_num
      · rw [projIcc_of_right_le zero_le_one h2]; norm_num
      · push Not at h1 h2; rw [projIcc_of_mem zero_le_one ⟨h1.le, h2.le⟩]
    rw [hproj]
    exact (by fun_prop : Continuous p0).comp (continuous_subtype_val.comp continuous_projIcc)
  refine hasDerivAt_of_off_zero_one hcont continuous_quinticStepDeriv (fun t ht0 ht1 ↦ ?_) s
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have heq : quinticStep =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht_neg] with x (hx : x < 0)
      dsimp [quinticStep]; split_ifs <;> linarith
    have hd0 : quinticStepDeriv t = 0 := by dsimp [quinticStepDeriv]; split_ifs <;> linarith
    rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · have heq : quinticStep =ᶠ[𝓝 t] fun x ↦ 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with x (hx : x ∈ Ioo 0 1)
        dsimp [quinticStep]; split_ifs <;> linarith [hx.1, hx.2]
      have hds : quinticStepDeriv t = 30 * t ^ 2 * (1 - t) ^ 2 := by
        dsimp [quinticStepDeriv]; split_ifs <;> linarith
      rw [hds]
      exact (((((hasDerivAt_pow 5 t).const_mul 6).sub ((hasDerivAt_pow 4 t).const_mul 15)).add
        ((hasDerivAt_pow 3 t).const_mul 10)).congr_deriv (by ring)).congr_of_eventuallyEq heq
    · have heq : quinticStep =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds ht_gt1] with x (hx : 1 < x)
        dsimp [quinticStep]; split_ifs <;> linarith
      have hd1 : quinticStepDeriv t = 0 := by dsimp [quinticStepDeriv]; split_ifs <;> linarith
      rw [hd1]; exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq

theorem hasDerivAt_quinticStepDeriv (s : ℝ) :
    HasDerivAt quinticStepDeriv (quinticStepDeriv2 s) s := by
  refine hasDerivAt_of_off_zero_one continuous_quinticStepDeriv continuous_quinticStepDeriv2
    (fun t ht0 ht1 ↦ ?_) s
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have heq : quinticStepDeriv =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht_neg] with x (hx : x < 0)
      dsimp [quinticStepDeriv]; split_ifs <;> linarith
    have hd0 : quinticStepDeriv2 t = 0 := by dsimp [quinticStepDeriv2]; split_ifs <;> linarith
    rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
    · have heq : quinticStepDeriv =ᶠ[𝓝 t] fun x ↦ 30 * x ^ 4 - 60 * x ^ 3 + 30 * x ^ 2 := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with x (hx : x ∈ Ioo 0 1)
        dsimp [quinticStepDeriv]
        split_ifs with h1 h2
        · linarith [hx.1]
        · linarith [hx.2]
        · ring
      have hds : quinticStepDeriv2 t = 60 * t * (1 - t) * (1 - 2 * t) := by
        dsimp [quinticStepDeriv2]; split_ifs <;> linarith
      rw [hds]
      exact (((((hasDerivAt_pow 4 t).const_mul 30).sub ((hasDerivAt_pow 3 t).const_mul 60)).add
        ((hasDerivAt_pow 2 t).const_mul 30)).congr_deriv (by ring)).congr_of_eventuallyEq heq
    · have heq : quinticStepDeriv =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds ht_gt1] with x (hx : 1 < x)
        dsimp [quinticStepDeriv]; split_ifs <;> linarith
      have hd1 : quinticStepDeriv2 t = 0 := by dsimp [quinticStepDeriv2]; split_ifs <;> linarith
      rw [hd1]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq

theorem quinticStep_bounds (s : ℝ) :
    quinticStep s ∈ Icc 0 1 ∧ |quinticStepDeriv s| ≤ 2 ∧ |quinticStepDeriv2 s| ≤ 15 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [quinticStep]
    split_ifs with h1 h2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · push Not at h1 h2
      have hlo : 0 ≤ s ^ 3 * (6 * s ^ 2 - 15 * s + 10) :=
        mul_nonneg (pow_nonneg h1.le 3) (by nlinarith [sq_nonneg (s - 5 / 4)])
      have hhi : 0 ≤ (1 - s) ^ 3 * (6 * s ^ 2 + 3 * s + 1) :=
        mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
      exact ⟨by nlinarith, by nlinarith⟩
  · dsimp [quinticStepDeriv]
    split_ifs with h1 h2
    · simp
    · simp
    · push Not at h1 h2
      rw [abs_of_nonneg (by positivity)]
      have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hsq : s ^ 2 * (1 - s) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hprod 2
      linarith
  · dsimp [quinticStepDeriv2]
    split_ifs with h1 h2
    · simp
    · simp
    · push Not at h1 h2
      have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have habs : |1 - 2 * s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 60 * s * (1 - s))]
      calc 60 * s * (1 - s) * |1 - 2 * s| ≤ (60 * (1 / 4)) * 1 :=
            mul_le_mul (by linarith) habs (abs_nonneg _) (by norm_num)
        _ = 15 := by norm_num

/-- Weak Leibniz rule on `(a, b)` for `c * u` when `c` has continuous derivative `c'` on `ℝ` and
`u ∈ C([a, b])` has weak derivative `u' ∈ L²(a, b)`. -/
theorem hasWeakLineDerivOn_mul_of_hasDerivAt {a b : ℝ} (hab : a < b) {c c' u u' : ℝ → ℝ}
    (hc_deriv : ∀ y, HasDerivAt c (c' y) y) (hc'_cont : Continuous c')
    (hu_cont : ContinuousOn u (Icc a b)) (hu' : MemLp u' 2 (volume.restrict (Ioo a b)))
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1) :
    MemLp (fun y ↦ c' y * u y + c y * u' y) 2 (volume.restrict (Ioo a b)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun y ↦ c y * u y) (fun y ↦ c' y * u y + c y * u' y) 1 := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  have hmemLp_c0 : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      MemLp g 2 (volume.restrict (Ioo a b)) := fun g hg ↦ by
    obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine MemLp.of_bound ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) Cg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hCg y (Ioo_subset_Icc_self hy)
  have hc_cont : Continuous c := continuous_iff_continuousAt.2 fun y ↦ (hc_deriv y).continuousAt
  have hc_c1 : ContDiff ℝ 1 c :=
    contDiff_one_iff_deriv.2 ⟨fun y ↦ (hc_deriv y).differentiableAt,
      (funext fun y ↦ (hc_deriv y).deriv) ▸ hc'_cont⟩
  have hcu_memLp : MemLp (fun y ↦ c y * u y) 2 (volume.restrict (Ioo a b)) :=
    hmemLp_c0 _ (hc_cont.continuousOn.mul hu_cont)
  have hc'u_memLp : MemLp (fun y ↦ c' y * u y) 2 (volume.restrict (Ioo a b)) :=
    hmemLp_c0 _ (hc'_cont.continuousOn.mul hu_cont)
  obtain ⟨Cc, hCc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont.continuousOn
  have hcu'_memLp : MemLp (fun y ↦ c y * u' y) 2 (volume.restrict (Ioo a b)) := by
    have hsm : AEStronglyMeasurable (fun y ↦ c y * u' y) (volume.restrict (Ioo a b)) :=
      hc_cont.aestronglyMeasurable.mul hu'.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hsm).2 ?_
    refine ((hu'.integrable_sq).const_mul (Cc ^ 2)).mono' (hsm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_pow, norm_mul, mul_pow, Real.norm_eq_abs (u' y), sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hCc y (Ioo_subset_Icc_self hy)) 2) (sq_nonneg _)
  have hsum_memLp : MemLp (fun y ↦ c' y * u y + c y * u' y) 2 (volume.restrict (Ioo a b)) :=
    hc'u_memLp.add hcu'_memLp
  refine ⟨hsum_memLp, TauCeti.hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, IntegrableOn.locallyIntegrableOn (hcu_memLp.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hsum_memLp.integrable one_le_two), fun θ ↦ ?_⟩⟩
  have hθ_smooth := θ.contDiff
  have hθ_tsupp : tsupport (θ : ℝ → ℝ) ⊆ Ioo a b := θ.tsupport_subset
  have hθa : (θ : ℝ → ℝ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm' ↦ lt_irrefl a (hθ_tsupp hm').1
  have hθb : (θ : ℝ → ℝ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm' ↦ lt_irrefl b (hθ_tsupp hm').2
  have hθ_c1 : ContDiff ℝ 1 (θ : ℝ → ℝ) := hθ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hld_eq : ∀ y, lineDeriv ℝ (θ : ℝ → ℝ) y 1 = deriv (θ : ℝ → ℝ) y := fun y ↦
    (hθ_c1.differentiable one_ne_zero y).lineDeriv_eq_fderiv
  have hibp := hw.integral_deriv_smul_eq_sub (hu'.integrable one_le_two) hu_cont EventuallyEq.rfl
    hab.le (hc_c1.mul hθ_c1)
  have hderiv_prod : deriv (fun x ↦ c x * (θ : ℝ → ℝ) x) =
      fun y ↦ c' y * (θ : ℝ → ℝ) y + c y * deriv (θ : ℝ → ℝ) y := funext fun y ↦
    ((hc_deriv y).mul (hθ_c1.differentiable one_ne_zero y).hasDerivAt).deriv
  rw [hderiv_prod] at hibp
  simp only [hθa, hθb, mul_zero, smul_eq_mul] at hibp
  have hint_Ioo : ∀ g : ℝ → ℝ, (∀ x ∉ Ioo a b, g x = 0) → (∫ x, g x) = ∫ x in a..b, g x :=
    fun g hg ↦ by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) hg,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  rw [hint_Ioo _ (fun x hx ↦ by
      rw [hld_eq]
      simp [Function.notMem_support.1 fun hm' ↦ hx (hθ_tsupp (support_deriv_subset hm'))]),
    hint_Ioo _ (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm' ↦ hx (hθ_tsupp hm')])]
  have hi1 : IntervalIntegrable (fun t ↦ c' t * (θ : ℝ → ℝ) t * u t) volume a b :=
    ((hc'_cont.continuousOn.mul hθ_c1.continuous.continuousOn).mul
      hu_cont).intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun t ↦ c t * deriv (θ : ℝ → ℝ) t * u t) volume a b :=
    ((hc_cont.continuousOn.mul (hθ_c1.continuous_deriv le_rfl).continuousOn).mul
      hu_cont).intervalIntegrable_of_Icc hab.le
  have hi4 : IntervalIntegrable (fun t ↦ c t * (θ : ℝ → ℝ) t * u' t) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (((hmemLp_c0 _ hθ_c1.continuous.continuousOn).integrable_mul hcu'_memLp).congr
        (Eventually.of_forall fun t ↦ by simp only [Pi.mul_apply]; ring))
  have h1 : (∫ x in a..b, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • (c x * u x)) =
      ∫ t in a..b, c t * deriv (θ : ℝ → ℝ) t * u t :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hld_eq, smul_eq_mul]; ring
  have h2 : (∫ x in a..b, (θ : ℝ → ℝ) x • (c' x * u x + c x * u' x)) =
      (∫ t in a..b, c' t * (θ : ℝ → ℝ) t * u t) + ∫ t in a..b, c t * (θ : ℝ → ℝ) t * u' t := by
    rw [← intervalIntegral.integral_add hi1 hi4]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [smul_eq_mul]; ring
  have h3 : (∫ t in a..b, (c' t * (θ : ℝ → ℝ) t + c t * deriv (θ : ℝ → ℝ) t) * u t) =
      (∫ t in a..b, c' t * (θ : ℝ → ℝ) t * u t) + ∫ t in a..b, c t * deriv (θ : ℝ → ℝ) t * u t := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h1, h2]; linarith [hibp, h3]

/-- One-dimensional Hardy/Poincaré collar estimates for `v ∈ BarH2 lam` vanishing to second
order (`v(r) = v'(r) = 0`) at `r ∈ [0, lam]`. -/
theorem hardy_collar_bound (hlam : 0 < lam) (v : BarH2 lam) {r y δ : ℝ}
    (hr : r ∈ Icc 0 lam) (hy : y ∈ Icc 0 lam) (hδ : 0 < δ) (hdist : |y - r| ≤ δ)
    (hvr : invDefVal hlam v r = 0) (hsr : invDefStrain hlam v r = 0) :
    |invDefStrain hlam v y| ≤
        Real.sqrt δ * Real.sqrt (∫ t in min r y..max r y, invDefCurv v t ^ 2) ∧
      |invDefVal hlam v y| ≤
        δ * (Real.sqrt δ * Real.sqrt (∫ t in min r y..max r y, invDefCurv v t ^ 2)) := by
  let I_curv := ∫ t in min r y..max r y, invDefCurv v t ^ 2
  have hstr_t : ∀ t ∈ Icc (min r y) (max r y),
      |invDefStrain hlam v t| ≤ Real.sqrt δ * Real.sqrt I_curv := by
    intro t ht
    have htIcc : t ∈ Icc 0 lam := ⟨(le_min hr.1 hy.1).trans ht.1, ht.2.trans (max_le hr.2 hy.2)⟩
    have hftc := integral_invDefCurv_eq_sub hlam v hr htIcc
    rw [hsr, sub_zero] at hftc
    let a' := min r t; let b' := max r t
    have hab' : a' ≤ b' := min_le_max
    have hdist_le := abs_le.1 hdist
    have hlo_ry : r - δ ≤ min r y := le_min (by linarith) (by linarith)
    have hhi_ry : max r y ≤ r + δ := max_le (by linarith) (by linarith)
    have hlen : b' - a' ≤ δ := by
      rcases le_total r t with hrt | htr
      · simp only [a', b', min_eq_left hrt, max_eq_right hrt]; linarith [ht.2]
      · simp only [a', b', min_eq_right htr, max_eq_left htr]; linarith [ht.1]
    have ha'_ge : min r y ≤ a' := le_min (min_le_left r y) ht.1
    have hb'_le : b' ≤ max r y := max_le (le_max_left r y) ht.2
    have hint_abs : |invDefStrain hlam v t| ≤ ∫ s in a'..b', |invDefCurv v s| := by
      rw [← hftc]
      rcases le_total r t with hrt | htr
      · simp only [a', b', min_eq_left hrt, max_eq_right hrt]
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := invDefCurv v) (μ := volume) hrt
      · simp only [a', b', min_eq_right htr, max_eq_left htr]
        rw [intervalIntegral.integral_symm t r, abs_neg]
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := invDefCurv v) (μ := volume) htr
    have hsub_uIcc : uIcc a' b' ⊆ uIcc 0 lam := by
      rw [uIcc_of_le hab', uIcc_of_le hlam.le]
      exact Icc_subset_Icc ((le_min hr.1 hy.1).trans ha'_ge) (hb'_le.trans (max_le hr.2 hy.2))
    have hcs := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hab' (g := fun s ↦ |invDefCurv v s|)
      (by simpa only [sq_abs] using (intervalIntegrable_invDefCurv_sq hlam v).mono_set hsub_uIcc)
    simp only [sq_abs] at hcs
    have hsub_int : ∫ s in a'..b', invDefCurv v s ^ 2 ≤ I_curv := by
      dsimp [I_curv]
      rw [intervalIntegral.integral_of_le hab', intervalIntegral.integral_of_le min_le_max,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set
        (MeasureTheory.IntegrableOn.mono_set ((memLp_invDefCurv v).integrable_sq)
          (Ioo_subset_Ioo (le_min hr.1 hy.1) (max_le hr.2 hy.2)))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo ha'_ge hb'_le))
    exact hint_abs.trans (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hlen)
      (Real.sqrt_le_sqrt hsub_int) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  refine ⟨hstr_t y ⟨min_le_right r y, le_max_right r y⟩, ?_⟩
  have hftc_v := integral_invDefStrain_eq_sub hlam v hr hy
  rw [hvr, sub_zero] at hftc_v
  have hint_v : |invDefVal hlam v y| ≤ ∫ t in min r y..max r y, |invDefStrain hlam v t| := by
    rw [← hftc_v]
    rcases le_total r y with hry | hyr
    · simp only [min_eq_left hry, max_eq_right hry]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := invDefStrain hlam v) (μ := volume) hry
    · simp only [min_eq_right hyr, max_eq_left hyr]
      rw [intervalIntegral.integral_symm y r, abs_neg]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := invDefStrain hlam v) (μ := volume) hyr
  have hmono := intervalIntegral.integral_mono_on (μ := volume) min_le_max
    ((continuous_invDefStrain hlam v).abs.intervalIntegrable _ _) intervalIntegrable_const hstr_t
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen_ry : max r y - min r y ≤ δ := by
    rcases le_total r y with hry | hyr
    · simp only [min_eq_left hry, max_eq_right hry]
      rwa [abs_of_nonneg (sub_nonneg.2 hry)] at hdist
    · simp only [min_eq_right hyr, max_eq_left hyr]
      rw [abs_of_nonpos (sub_nonpos.2 hyr)] at hdist; linarith
  change |invDefVal hlam v y| ≤ δ * (Real.sqrt δ * Real.sqrt I_curv)
  exact hint_v.trans (hmono.trans (mul_le_mul_of_nonneg_right hlen_ry (by positivity)))

/-- `L²` bound on a `δ`-collar `[r₁, r₂]` (`r₂ - r₁ = δ`) for a smooth cutoff `c` satisfying
`|c - 1| ≤ 1`, `|c'| ≤ 4 / δ`, `|c''| ≤ 60 / δ²`, when `η` vanishes to second order at an
endpoint `r₀ ∈ {r₁, r₂}`. -/
theorem collar_cutoff_L2_bound (hlam : 0 < lam) (η : BarH2 lam) {r₁ r₂ r₀ δ : ℝ}
    (hr₁ : r₁ ∈ Icc 0 lam) (hr₂ : r₂ ∈ Icc 0 lam) (hδ : 0 < δ) (hlen : r₂ - r₁ = δ)
    (hr₀ : r₀ = r₁ ∨ r₀ = r₂) (hη0 : invDefVal hlam η r₀ = 0) (hη'0 : invDefStrain hlam η r₀ = 0)
    {c c' c'' : ℝ → ℝ} (hc_int : IntervalIntegrable
      (fun y ↦ (c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y +
        (c y - 1) * invDefCurv η y) ^ 2) volume r₁ r₂)
    (hc0 : ∀ y ∈ Icc r₁ r₂, |c y - 1| ≤ 1)
    (hc1 : ∀ y ∈ Icc r₁ r₂, |c' y| ≤ 4 / δ)
    (hc2 : ∀ y ∈ Icc r₁ r₂, |c'' y| ≤ 60 / δ ^ 2) :
    ∫ y in r₁..r₂, (c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y +
      (c y - 1) * invDefCurv η y) ^ 2 ≤ 9250 * ∫ t in r₁..r₂, invDefCurv η t ^ 2 := by
  have hr₁₂ : r₁ ≤ r₂ := by linarith
  have hr₀Icc : r₀ ∈ Icc 0 lam := hr₀.elim (· ▸ hr₁) (· ▸ hr₂)
  let M := ∫ t in r₁..r₂, invDefCurv η t ^ 2
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg hr₁₂ fun _ _ ↦ sq_nonneg _
  have hsub_uIcc : uIcc r₁ r₂ ⊆ uIcc 0 lam := by
    rw [uIcc_of_le hr₁₂, uIcc_of_le hlam.le]
    exact Icc_subset_Icc hr₁.1 hr₂.2
  have hcurv_int := (intervalIntegrable_invDefCurv_sq hlam η).mono_set hsub_uIcc
  have hpt : ∀ y ∈ Icc r₁ r₂, (c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y +
      (c y - 1) * invDefCurv η y) ^ 2 ≤ 2 * (68 ^ 2 / δ * M) + 2 * invDefCurv η y ^ 2 := by
    intro y hy
    have hyIcc : y ∈ Icc 0 lam := ⟨hr₁.1.trans hy.1, hy.2.trans hr₂.2⟩
    have hdist : |y - r₀| ≤ δ := abs_le.2 (hr₀.elim
      (fun h ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (fun h ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    obtain ⟨hstr_y, hval_y⟩ := hardy_collar_bound hlam η hr₀Icc hyIcc hδ hdist hη0 hη'0
    have hsub_int : ∫ t in min r₀ y..max r₀ y, invDefCurv η t ^ 2 ≤ M := by
      dsimp [M]
      rw [intervalIntegral.integral_of_le min_le_max, intervalIntegral.integral_of_le hr₁₂,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set
        (MeasureTheory.IntegrableOn.mono_set ((memLp_invDefCurv η).integrable_sq)
          (Ioo_subset_Ioo hr₁.1 hr₂.2))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo
          (le_min (hr₀.elim (fun h ↦ by linarith) (fun h ↦ by linarith)) hy.1)
          (max_le (hr₀.elim (fun h ↦ by linarith) (fun h ↦ by linarith)) hy.2)))
    have hval_le : |invDefVal hlam η y| ≤ δ * (Real.sqrt δ * Real.sqrt M) := hval_y.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_int) (Real.sqrt_nonneg _)) hδ.le)
    have hstr_le : |invDefStrain hlam η y| ≤ Real.sqrt δ * Real.sqrt M := hstr_y.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsub_int) (Real.sqrt_nonneg _))
    have hsqδ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
    have hsqrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
    have ht1 : |c'' y| * |invDefVal hlam η y| ≤ (60 / Real.sqrt δ) * Real.sqrt M := by
      calc |c'' y| * |invDefVal hlam η y| ≤ (60 / δ ^ 2) * (δ * (Real.sqrt δ * Real.sqrt M)) :=
            mul_le_mul (hc2 y hy) hval_le (abs_nonneg _) (by positivity)
        _ = (60 / (Real.sqrt δ ^ 2) ^ 2) * (Real.sqrt δ ^ 2 * (Real.sqrt δ * Real.sqrt M)) := by
            rw [hsqδ]
        _ = (60 / Real.sqrt δ) * Real.sqrt M := by field_simp [hsqrt_ne]
    have ht2 : 2 * |c' y| * |invDefStrain hlam η y| ≤ (8 / Real.sqrt δ) * Real.sqrt M := by
      calc 2 * |c' y| * |invDefStrain hlam η y| ≤ 2 * (4 / δ) * (Real.sqrt δ * Real.sqrt M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hc1 y hy) (by norm_num)) hstr_le
              (abs_nonneg _) (by positivity)
        _ = (8 / Real.sqrt δ ^ 2) * (Real.sqrt δ * Real.sqrt M) := by rw [hsqδ]; ring
        _ = (8 / Real.sqrt δ) * Real.sqrt M := by field_simp [hsqrt_ne]
    have ht3 : |c y - 1| * |invDefCurv η y| ≤ |invDefCurv η y| := by
      simpa using mul_le_mul_of_nonneg_right (hc0 y hy) (abs_nonneg _)
    have htri := (abs_add_le
      (c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y)
      ((c y - 1) * invDefCurv η y)).trans (add_le_add (abs_add_le _ _) le_rfl)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have hlin : |c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y +
        (c y - 1) * invDefCurv η y| ≤ (68 / Real.sqrt δ) * Real.sqrt M + |invDefCurv η y| := by
      calc |c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y +
            (c y - 1) * invDefCurv η y|
          ≤ (60 / Real.sqrt δ) * Real.sqrt M + (8 / Real.sqrt δ) * Real.sqrt M +
              |invDefCurv η y| := by linarith
        _ = (68 / Real.sqrt δ) * Real.sqrt M + |invDefCurv η y| := by ring
    have hsq1 : ((68 / Real.sqrt δ) * Real.sqrt M) ^ 2 = 68 ^ 2 / δ * M := by
      rw [mul_pow, div_pow, hsqδ, Real.sq_sqrt hM_nn]
    rw [← sq_abs]
    calc |c'' y * invDefVal hlam η y + 2 * c' y * invDefStrain hlam η y +
          (c y - 1) * invDefCurv η y| ^ 2
        ≤ ((68 / Real.sqrt δ) * Real.sqrt M + |invDefCurv η y|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlin 2
      _ ≤ 2 * (68 ^ 2 / δ * M) + 2 * invDefCurv η y ^ 2 := by
          rw [← sq_abs (invDefCurv η y)]
          nlinarith [sq_nonneg ((68 / Real.sqrt δ) * Real.sqrt M - |invDefCurv η y|)]
  have hmono := intervalIntegral.integral_mono_on hr₁₂ hc_int
    (intervalIntegrable_const.add (hcurv_int.const_mul 2)) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcurv_int.const_mul 2),
    intervalIntegral.integral_const, smul_eq_mul, hlen,
    intervalIntegral.integral_const_mul] at hmono
  have hcancel : δ * (2 * (68 ^ 2 / δ * M)) = 9248 * M := by field_simp [hδ.ne']; ring
  dsimp [M] at hmono hcancel; linarith

end HardyCutoffs

end Papers.arxiv_2512_04479

end
