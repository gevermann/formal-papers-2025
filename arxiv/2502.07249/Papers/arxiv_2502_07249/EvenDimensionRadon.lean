module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divyansh Agrawal, Nisha Singhal, "𝑑-plane
   transform: Unique and non-unique continuation", arXiv:2502.07249,
   https://arxiv.org/abs/2502.07249, DOI: https://doi.org/10.1090/proc/17262. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.DPlane
public import PaperLib.Analysis.RadonTransform.DPlaneNormal
public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Analysis.RadonTransform.RadialRecurrence

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Inversion

/-!
# Non-Unique Continuation for Odd-Dimensional Radon and Even-Dimensional $d$-Plane Transforms

Formalizes Section 2.1 and Section 4.1 (via the $d$-plane transform reduction) of Divyansh Agrawal
and Nisha Singhal, *d-plane transform: unique and non-unique continuation* (`arXiv:2502.07249`),
under standard Lean axioms:

1. **Odd-dimensional hyperplane Radon counterexamples** (`\label{lucp-rad}`,
   `exists_radonTransform_counterexample_of_odd_dim`): for odd $n \ge 3$ and any bounded open
   $U \subset \mathbb{R}^n$, constructs a nontrivial smooth compactly supported radial function
   $f \in C_c^\infty(\mathbb{R}^n)$ vanishing on $U$ whose hyperplane Radon transform
   `MeasureTheory.radonTransform` (and $(n - 1)$-plane transform `MeasureTheory.dPlaneTransform`)
   vanishes on every hyperplane intersecting $U$.
2. **Even-dimensional $d$-plane counterexamples** (`\label{lucp-rd}`,
   `exists_dPlaneTransform_counterexample_of_even`): for even $0 < d < n$ and any bounded open
   $U \subset \mathbb{R}^n$, lifts the radial odd-dimensional counterexample from
   $\mathbb{R}^{d+1}$ to $\mathbb{R}^n$ and uses orthogonal congruence of $d$-planes into
   $\mathbb{R}^{d+1} \times \{0\}^{n - d - 1}$ to show $R_d f(\xi) = 0$ whenever $\xi \cap U \neq
   \emptyset$.
3. **Failure of unique continuation for the normal operator** (`\label{lucp-nd}`,
   `exists_dPlaneNormal_counterexample_of_even`): proves that for even $0 < d < n$ and any bounded
   open $U \subset \mathbb{R}^n$, there exists a nontrivial $f \in C_c^\infty(\mathbb{R}^n)$
   vanishing on $U$ with $\mathcal{N}_d f|_U = 0$, as an immediate corollary of
   `exists_dPlaneTransform_counterexample_of_even`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07249

open MeasureTheory InnerProductSpace Module Filter Topology Set intervalIntegral
open scoped ContDiff FourierTransform Real

section OddDimRadonCounterexample

/-- Construct a smooth even function $h \in C^\infty(\mathbb{R})$ supported in
$(-3, -1) \cup (1, 3)$ with $h(2) = 1 \neq 0$. -/
private lemma exists_even_contDiff_bump_Ioo_one_three :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Function.Even h ∧ h ≠ 0 ∧
      (∀ t : ℝ, |t| ≤ 1 → h t = 0) ∧ (∀ t : ℝ, 3 ≤ |t| → h t = 0) := by
  obtain ⟨φ, hφ_supp, _, hφ_cd, _, hφ_two⟩ :=
    exists_contDiff_tsupport_subset (s := Ioo (1 : ℝ) 3) (x := (2 : ℝ)) (n := (⊤ : ℕ∞))
      (Ioo_mem_nhds one_lt_two (by norm_num : (2 : ℝ) < 3))
  have hφ_zero_of_notMem : ∀ t : ℝ, t ∉ Ioo (1 : ℝ) 3 → φ t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hφ_supp hmem)
  have hφ_cd_infty : ContDiff ℝ ∞ φ := hφ_cd.of_le (by exact_mod_cast le_top)
  refine ⟨fun t ↦ φ t + φ (-t), hφ_cd_infty.add (hφ_cd_infty.comp contDiff_neg),
    fun t ↦ by simp [add_comm], ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · intro hzero
    have h2 := congr_fun hzero 2
    have hneg2 : φ (-2) = 0 := hφ_zero_of_notMem (-2) (by norm_num)
    simp only [Pi.zero_apply, hφ_two, hneg2, add_zero, one_ne_zero] at h2
  · have ht1 : t ∉ Ioo (1 : ℝ) 3 := fun h ↦ by linarith [abs_le.mp ht, h.1]
    have ht2 : -t ∉ Ioo (1 : ℝ) 3 := fun h ↦ by linarith [abs_le.mp ht, h.1]
    simp [hφ_zero_of_notMem t ht1, hφ_zero_of_notMem (-t) ht2]
  · have ht1 : t ∉ Ioo (1 : ℝ) 3 := fun h ↦ by
      rcases le_abs.mp ht with hpos | hneg <;> linarith [h.1, h.2]
    have ht2 : -t ∉ Ioo (1 : ℝ) 3 := fun h ↦ by
      rcases le_abs.mp ht with hpos | hneg <;> linarith [h.1, h.2]
    simp [hφ_zero_of_notMem t ht1, hφ_zero_of_notMem (-t) ht2]

/-- One step of the radial differentiation operator $(D_{\mathrm{rad}} g)(r) = (2r)^{-1} g'(r)$. -/
noncomputable def radialDerivStep (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * r)⁻¹ * deriv g r

/-- Definitional unfolding of `radialDerivStep`. -/
lemma radialDerivStep_def (g : ℝ → ℝ) :
    radialDerivStep g = fun r ↦ (2 * r)⁻¹ * deriv g r := rfl

/-- Pointwise evaluation of `radialDerivStep`. -/
@[simp, grind =]
theorem radialDerivStep_apply (g : ℝ → ℝ) (r : ℝ) :
    radialDerivStep g r = (2 * r)⁻¹ * deriv g r := rfl

private lemma contDiffOn_Ioi_radialDerivStep {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiffOn ℝ ∞ (radialDerivStep g) (Ioi 0) := by
  have hinv : ContDiffOn ℝ ∞ (fun r : ℝ ↦ (2 * r)⁻¹) (Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn.inv fun r hr ↦ mul_ne_zero two_ne_zero hr.ne'
  have hder : ContDiffOn ℝ ∞ (deriv g) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hg).2
  exact hinv.mul hder

private lemma contDiffOn_Ioi_radialDerivStep_iterate (k : ℕ) {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioi 0)) :
    ContDiffOn ℝ ∞ ((radialDerivStep^[k]) h) (Ioi 0) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_Ioi_radialDerivStep ih

private lemma radialDerivStep_eq_zero_of_Ioc {g : ℝ → ℝ}
    (hg_zero : ∀ r : ℝ, r ∈ Ioc 0 1 → g r = 0) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    radialDerivStep g r = 0 := by
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · have hleft : derivWithin g (Iio 1) 1 = 0 := by
      have hev : g =ᶠ[𝓝[<] 1] (fun _ : ℝ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ hg_zero t ⟨ht.1, ht.2.le⟩
      rw [hev.derivWithin_eq (hg_zero 1 ⟨zero_lt_one, le_refl 1⟩)]
      simp
    have huniq : UniqueDiffWithinAt ℝ (Iio (1 : ℝ)) 1 := uniqueDiffWithinAt_Iio 1
    by_cases hdiff : DifferentiableAt ℝ g 1
    · rw [radialDerivStep_apply, ← hdiff.derivWithin huniq, hleft, mul_zero]
    · rw [radialDerivStep_apply, deriv_zero_of_not_differentiableAt hdiff, mul_zero]
  · have hev : g =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hr.1 hlt) fun t ht ↦ hg_zero t ⟨ht.1, ht.2.le⟩
    rw [radialDerivStep_apply, hev.deriv_eq, deriv_const, mul_zero]

private lemma radialDerivStep_iterate_eq_zero_of_Ioc (k : ℕ) {h : ℝ → ℝ}
    (hh_zero : ∀ r : ℝ, r ∈ Ioc 0 1 → h r = 0) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    (radialDerivStep^[k]) h r = 0 := by
  induction k generalizing r with
  | zero => exact hh_zero r hr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact radialDerivStep_eq_zero_of_Ioc (fun t ht ↦ ih ht) hr

private lemma radialDerivStep_eq_zero_of_three_le {g : ℝ → ℝ}
    (hg_zero : ∀ r : ℝ, 3 ≤ r → g r = 0) {r : ℝ} (hr : 3 ≤ r) :
    radialDerivStep g r = 0 := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · have hright : derivWithin g (Ioi 3) 3 = 0 := by
      have hev : g =ᶠ[𝓝[>] 3] (fun _ : ℝ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (3 : ℝ) < 4)) fun t ht ↦
          hg_zero t ht.1.le
      rw [hev.derivWithin_eq (hg_zero 3 (le_refl 3))]
      simp
    have huniq : UniqueDiffWithinAt ℝ (Ioi (3 : ℝ)) 3 := uniqueDiffWithinAt_Ioi 3
    by_cases hdiff : DifferentiableAt ℝ g 3
    · rw [radialDerivStep_apply, ← hdiff.derivWithin huniq, hright, mul_zero]
    · rw [radialDerivStep_apply, deriv_zero_of_not_differentiableAt hdiff, mul_zero]
  · have hev : g =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun t ht ↦ hg_zero t ht.le
    rw [radialDerivStep_apply, hev.deriv_eq, deriv_const, mul_zero]

private lemma radialDerivStep_iterate_eq_zero_of_three_le (k : ℕ) {h : ℝ → ℝ}
    (hh_zero : ∀ r : ℝ, 3 ≤ r → h r = 0) {r : ℝ} (hr : 3 ≤ r) :
    (radialDerivStep^[k]) h r = 0 := by
  induction k generalizing r with
  | zero => exact hh_zero r hr
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact radialDerivStep_eq_zero_of_three_le (fun t ht ↦ ih ht) hr

/-- Radial inverse profile for the odd-dimensional Radon transform in dimension $n = 2m + 3$:
$$F(r) = \frac{(-1)^{m+1} \cdot 2}{\omega_{n-2}\, m!} (D_{\mathrm{rad}}^{m+1} h)(r) \quad (r > 0),$$
and $F(r) = 0$ for $r \le 0$. -/
noncomputable def oddDimRadialProfile (n : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then
    let m := (n - 3) / 2
    ((-1 : ℝ) ^ (m + 1) * 2 /
      (MvPolynomial.sphereSurfaceArea (n - 1) * (m.factorial : ℝ))) *
      ((radialDerivStep^[m + 1]) h r)
  else 0

/-- Definitional unfolding of `oddDimRadialProfile`. -/
lemma oddDimRadialProfile_def (n : ℕ) (h : ℝ → ℝ) (r : ℝ) :
    oddDimRadialProfile n h r =
      if 0 < r then
        let m := (n - 3) / 2
        ((-1 : ℝ) ^ (m + 1) * 2 /
          (MvPolynomial.sphereSurfaceArea (n - 1) * (m.factorial : ℝ))) *
          ((radialDerivStep^[m + 1]) h r)
      else 0 := rfl

private lemma oddDimRadialProfile_eq_zero_of_le_one {n : ℕ} {h : ℝ → ℝ}
    (hh_zero : ∀ t : ℝ, |t| ≤ 1 → h t = 0) {r : ℝ} (hr : r ≤ 1) :
    oddDimRadialProfile n h r = 0 := by
  rw [oddDimRadialProfile_def]
  split_ifs with hpos
  · have hiter := radialDerivStep_iterate_eq_zero_of_Ioc ((n - 3) / 2 + 1)
      (fun t ht ↦ hh_zero t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) ⟨hpos, hr⟩
    simp [hiter]
  · rfl

private lemma oddDimRadialProfile_eq_zero_of_three_le {n : ℕ} {h : ℝ → ℝ}
    (hh_zero : ∀ t : ℝ, 3 ≤ |t| → h t = 0) {r : ℝ} (hr : 3 ≤ r) :
    oddDimRadialProfile n h r = 0 := by
  have hpos : 0 < r := by linarith
  rw [oddDimRadialProfile_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hpos hn)]
  have hiter := radialDerivStep_iterate_eq_zero_of_three_le ((n - 3) / 2 + 1)
    (fun t ht ↦ hh_zero t (le_abs.mpr (Or.inl ht))) hr
  simp [hiter]

private lemma contDiff_oddDimRadialProfile (n : ℕ) {h : ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_zero : ∀ t : ℝ, |t| ≤ 1 → h t = 0) :
    ContDiff ℝ ∞ (oddDimRadialProfile n h) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r 1 with hr1 | hr1
  · have hev : oddDimRadialProfile n h =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hr1) fun t ht ↦
        oddDimRadialProfile_eq_zero_of_le_one hh_zero ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos : 0 < r := by linarith
    have hon : ContDiffOn ℝ ∞ (fun t : ℝ ↦
        ((-1 : ℝ) ^ ((n - 3) / 2 + 1) * 2 /
          (MvPolynomial.sphereSurfaceArea (n - 1) * (((n - 3) / 2).factorial : ℝ))) *
          ((radialDerivStep^[((n - 3) / 2) + 1]) h t)) (Ioi 0) :=
      contDiffOn_const.mul (contDiffOn_Ioi_radialDerivStep_iterate _ hh_cd.contDiffOn)
    have hat := hon.contDiffAt (Ioi_mem_nhds hpos)
    refine hat.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpos] with t (ht : 0 < t)
    rw [oddDimRadialProfile_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ht hn)]

private lemma contDiff_radialLift {n : ℕ} {F : ℝ → ℝ}
    (hF_cd : ContDiff ℝ ∞ F) (hF_zero : ∀ r : ℝ, r ≤ 1 → F r = 0) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ F ‖y‖) =ᶠ[𝓝 0] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun y hy ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact hF_zero ‖y‖ hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (hF_cd.contDiffAt).comp x (contDiffAt_norm ℝ hx)

private lemma hasCompactSupport_radialLift {n : ℕ} {F : ℝ → ℝ}
    (hF_three : ∀ r : ℝ, 3 ≤ r → F r = 0) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (hF_three ‖x‖ hlt.le)

/-- Single integration-by-parts step for $(r^2 - s^2)^k (D_{\mathrm{rad}} g)(r) r$ ($k \ge 1$) on
$[a, 3]$ with $a > 0$ and $g(3) = 0$. -/
private lemma integral_sub_sq_pow_succ_mul_radialDerivStep {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ 1 g (Ioi 0)) (hg3 : g 3 = 0)
    {a : ℝ} (ha : 0 < a) (ha3 : a ≤ 3) (s : ℝ) (k : ℕ) :
    ∫ r in a..3, (r ^ 2 - s ^ 2) ^ (k + 1) * radialDerivStep g r * r =
      -(1 / 2 : ℝ) * (a ^ 2 - s ^ 2) ^ (k + 1) * g a -
        ((k + 1 : ℕ) : ℝ) * ∫ r in a..3, (r ^ 2 - s ^ 2) ^ k * g r * r := by
  let H : ℝ → ℝ := fun r ↦ (r ^ 2 - s ^ 2) ^ (k + 1) * g r
  have hsub : uIcc a 3 ⊆ Ioi 0 := by
    rw [uIcc_of_le ha3]
    intro r hr
    exact lt_of_lt_of_le ha hr.1
  have hH_deriv_at : ∀ r ∈ uIcc a 3,
      HasDerivAt H (((k + 1 : ℕ) : ℝ) * (2 * r) * (r ^ 2 - s ^ 2) ^ k * g r +
        (r ^ 2 - s ^ 2) ^ (k + 1) * deriv g r) r := fun r hr ↦ by
    have hr_pos : 0 < r := hsub hr
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (r ^ 2 - s ^ 2) ^ k * (2 * r)) r := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - s ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).sub_const (s ^ 2)
      exact hsq.pow (k + 1)
    have hd2 : HasDerivAt g (deriv g r) r :=
      ((hg_cd.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hr_pos)).hasDerivAt
    convert hd1.mul hd2 using 1
    ring
  have hint1 : IntervalIntegrable
      (fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (2 * r) * (r ^ 2 - s ^ 2) ^ k * g r) volume a 3 := by
    have hcont : ContinuousOn
        (fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (2 * r) * (r ^ 2 - s ^ 2) ^ k * g r) (uIcc a 3) :=
      (by fun_prop : ContinuousOn (fun r : ℝ ↦
        ((k + 1 : ℕ) : ℝ) * (2 * r) * (r ^ 2 - s ^ 2) ^ k) (uIcc a 3)).mul
        ((hg_cd.mono hsub).continuousOn)
    exact hcont.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun r : ℝ ↦ (r ^ 2 - s ^ 2) ^ (k + 1) * deriv g r) volume a 3 := by
    have hder_cont : ContinuousOn (deriv g) (Ioi 0) :=
      hg_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    have hcont : ContinuousOn
        (fun r : ℝ ↦ (r ^ 2 - s ^ 2) ^ (k + 1) * deriv g r) (uIcc a 3) :=
      (by fun_prop : ContinuousOn (fun r : ℝ ↦ (r ^ 2 - s ^ 2) ^ (k + 1)) (uIcc a 3)).mul
        (hder_cont.mono hsub)
    exact hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv_at (hint1.add hint2)
  have hH3 : H 3 = 0 := by simp [H, hg3]
  rw [hH3, zero_sub, intervalIntegral.integral_add hint1 hint2] at hftc
  have h1 : (∫ r in a..3, ((k + 1 : ℕ) : ℝ) * (2 * r) * (r ^ 2 - s ^ 2) ^ k * g r) =
      2 * ((k + 1 : ℕ) : ℝ) * ∫ r in a..3, (r ^ 2 - s ^ 2) ^ k * g r * r := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun r _ ↦ by ring
  have h2 : (∫ r in a..3, (r ^ 2 - s ^ 2) ^ (k + 1) * radialDerivStep g r * r) =
      (1 / 2 : ℝ) * ∫ r in a..3, (r ^ 2 - s ^ 2) ^ (k + 1) * deriv g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun r hr ↦ ?_
    have hr_ne : r ≠ 0 := (hsub hr).ne'
    rw [radialDerivStep_apply]
    field_simp [hr_ne]
  dsimp only [H] at hftc
  linarith

/-- Base-case FTC step for $(D_{\mathrm{rad}} g)(r) r = \frac{1}{2} g'(r)$ on $[a, 3]$ with $a > 0$
and $g(3) = 0$. -/
private lemma integral_mul_radialDerivStep {g : ℝ → ℝ}
    (hg_cd : ContDiffOn ℝ 1 g (Ioi 0)) (hg3 : g 3 = 0)
    {a : ℝ} (ha : 0 < a) (ha3 : a ≤ 3) :
    ∫ r in a..3, radialDerivStep g r * r = -(1 / 2 : ℝ) * g a := by
  have hsub : uIcc a 3 ⊆ Ioi 0 := by
    rw [uIcc_of_le ha3]
    intro r hr
    exact lt_of_lt_of_le ha hr.1
  have hder_int : IntervalIntegrable (deriv g) volume a 3 :=
    ((hg_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ ((hg_cd.differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds (hsub hr))).hasDerivAt) hder_int
  rw [hg3, zero_sub] at hftc
  have hcongr : (∫ r in a..3, radialDerivStep g r * r) = (1 / 2 : ℝ) * ∫ r in a..3, deriv g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun r hr ↦ ?_
    have hr_ne : r ≠ 0 := (hsub hr).ne'
    rw [radialDerivStep_apply]
    field_simp [hr_ne]
  linarith

/-- Iterated integration by parts for $(r^2 - s^2)^m (D_{\mathrm{rad}}^{m+1} h)(r) r$ on $[a, 3]$
when all intermediate boundary terms vanish ($a = |s|$ with $s \neq 0$, or $a = 1$ with all
iterates vanishing at $1$). -/
private lemma integral_sub_sq_pow_mul_radialDerivStep_iterate {h : ℝ → ℝ}
    (hh_cd : ContDiff ℝ ∞ h) (hh_three : ∀ t : ℝ, 3 ≤ |t| → h t = 0)
    {a : ℝ} (ha : 0 < a) (ha3 : a ≤ 3) (s : ℝ)
    (hbnd : ∀ j : ℕ, (a ^ 2 - s ^ 2) * ((radialDerivStep^[j]) h a) = 0) (m : ℕ) :
    ∫ r in a..3, (r ^ 2 - s ^ 2) ^ m * ((radialDerivStep^[m + 1]) h r) * r =
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / 2 * h a := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Function.iterate_one, Nat.factorial_zero, Nat.cast_one,
      pow_one]
    have hg3 : h 3 = 0 := hh_three 3 (by norm_num)
    rw [integral_mul_radialDerivStep (hh_cd.of_le (by simp)).contDiffOn hg3 ha ha3]
    ring
  | succ m ih =>
    have hg_cd : ContDiffOn ℝ 1 ((radialDerivStep^[m + 1]) h) (Ioi 0) :=
      (contDiffOn_Ioi_radialDerivStep_iterate (m + 1) hh_cd.contDiffOn).of_le (by simp)
    have hg3 : (radialDerivStep^[m + 1]) h 3 = 0 :=
      radialDerivStep_iterate_eq_zero_of_three_le (m + 1)
        (fun t ht ↦ hh_three t (le_abs.mpr (Or.inl ht))) (le_refl 3)
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply',
      integral_sub_sq_pow_succ_mul_radialDerivStep hg_cd hg3 ha ha3 s m]
    have hbnd_m : (a ^ 2 - s ^ 2) ^ (m + 1) * ((radialDerivStep^[m + 1]) h a) = 0 := by
      have hpow : (a ^ 2 - s ^ 2) ^ (m + 1) = (a ^ 2 - s ^ 2) ^ m * (a ^ 2 - s ^ 2) := pow_succ _ m
      rw [hpow, mul_assoc, hbnd (m + 1), mul_zero]
    rw [mul_assoc (-(1 / 2 : ℝ)), hbnd_m, mul_zero, zero_sub, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- Change-of-variables identity $\int_0^\infty \rho^{2m+1} F(\sqrt{s^2 + \rho^2})\,d\rho =
\int_{|s|}^\infty (r^2 - s^2)^m F(r) r\,dr$ for continuous compactly supported $F$. -/
private lemma integral_Ioi_pow_mul_comp_sqrt_eq (F : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    (∫ ρ in Ioi (0 : ℝ), ρ ^ (2 * m + 1) * F √(s ^ 2 + ρ ^ 2)) =
      ∫ r in Ioi |s|, (r ^ 2 - s ^ 2) ^ m * F r * r := by
  let φ : ℝ → ℝ := fun ρ ↦ √(s ^ 2 + ρ ^ 2)
  let φ' : ℝ → ℝ := fun ρ ↦ ρ / √(s ^ 2 + ρ ^ 2)
  let g : ℝ → ℝ := fun r ↦ (r ^ 2 - s ^ 2) ^ m * F r * r
  have himg : φ '' Ioi (0 : ℝ) = Ioi |s| := by
    ext r
    simp only [mem_image, mem_Ioi, φ]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨ρ, hρ, rfl⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith)
    · have hr_pos : 0 < r := lt_of_le_of_lt (abs_nonneg s) hr
      have hs2 : |s| ^ 2 < r ^ 2 := by
        nlinarith [abs_nonneg s]
      rw [sq_abs] at hs2
      refine ⟨√(r ^ 2 - s ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
      rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_sq hr_pos.le]
  have hinj : InjOn φ (Ioi (0 : ℝ)) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    have hρ₁_pos : 0 < ρ₁ := hρ₁
    have hρ₂_pos : 0 < ρ₂ := hρ₂
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) heq
    dsimp only [φ] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' ρ) (Ioi (0 : ℝ)) ρ := fun ρ hρ ↦ by
    have hρ_pos : 0 < ρ := hρ
    have hpos : 0 < s ^ 2 + ρ ^ 2 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ s ^ 2 + t ^ 2) (2 * ρ) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_add (s ^ 2)
    have hd2 := (hd1.sqrt hpos.ne').hasDerivWithinAt (s := Ioi (0 : ℝ))
    convert hd2 using 1
    dsimp only [φ']
    have hne : √(s ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
  have hρ_pos : 0 < ρ := hρ
  have hpos : 0 < s ^ 2 + ρ ^ 2 := by positivity
  have hr_pos : 0 < √(s ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hpos
  have habs : |φ' ρ| = ρ / √(s ^ 2 + ρ ^ 2) := abs_of_pos (div_pos hρ_pos hr_pos)
  rw [smul_eq_mul, habs]
  dsimp only [g, φ]
  rw [Real.sq_sqrt hpos.le, add_sub_cancel_left]
  have hne : √(s ^ 2 + ρ ^ 2) ≠ 0 := hr_pos.ne'
  field_simp [hne]
  rw [pow_succ, pow_mul]
  ring

/-- Slice evaluation of the radial lift $f(x) = F(\|x\|)$ in odd dimension $n = 2m + 3$:
$R f(u, s) = h(s)$ for every unit vector $u \in \mathbb{S}^{n-1}$ and every $s \in \mathbb{R}$. -/
theorem radonTransform_radialLift_eq {n : ℕ} (hn2 : 2 ≤ n) (hn_odd : Odd n)
    {h : ℝ → ℝ} (hh_cd : ContDiff ℝ ∞ h) (hh_even : Function.Even h)
    (hh_one : ∀ t : ℝ, |t| ≤ 1 → h t = 0) (hh_three : ∀ t : ℝ, 3 ≤ |t| → h t = 0)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (s : ℝ) :
    radonTransform (fun x ↦ (oddDimRadialProfile n h ‖x‖ : ℂ)) u s = ((h s : ℝ) : ℂ) := by
  let F := oddDimRadialProfile n h
  have hF_cd : ContDiff ℝ ∞ F := contDiff_oddDimRadialProfile n hh_cd hh_one
  have hF_one : ∀ r : ℝ, r ≤ 1 → F r = 0 :=
    fun r hr ↦ oddDimRadialProfile_eq_zero_of_le_one hh_one hr
  have hF_three : ∀ r : ℝ, 3 ≤ r → F r = 0 :=
    fun r hr ↦ oddDimRadialProfile_eq_zero_of_three_le hh_three hr
  have hf_cd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖) :=
    contDiff_radialLift hF_cd hF_one
  have hf_cpt : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ F ‖x‖) :=
    hasCompactSupport_radialLift hF_three
  rw [radonTransform_apply]
  have hslice_real :
      (∫ y : ↥(orthogonalHyperplane u), (F ‖s • u + y.1‖ : ℂ)) =
        ((∫ y : ↥(orthogonalHyperplane u), F ‖s • u + y.1‖ : ℝ) : ℂ) :=
    integral_ofReal
  rw [hslice_real]
  congr 1
  -- Polar coordinates on the `(n - 1)`-dimensional subspace `orthogonalHyperplane u`
  have hfin_H : Module.finrank ℝ ↥(orthogonalHyperplane u) = n - 1 :=
    (AffineDPlane.ofHyperplane u hu s).finrank_dir
  have hn1_pos : 1 ≤ n - 1 := by omega
  have : Nontrivial ↥(orthogonalHyperplane u) :=
    Module.nontrivial_of_finrank_pos (by rw [hfin_H]; omega)
  let gH : ↥(orthogonalHyperplane u) → ℝ := fun y ↦ F ‖s • u + y.1‖
  have hgH_int : Integrable gH volume := by
    have hι : Topology.IsClosedEmbedding (fun y : ↥(orthogonalHyperplane u) ↦ s • u + y.1) :=
      (Homeomorph.addLeft (s • u)).isClosedEmbedding.comp
        (orthogonalHyperplane u).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
    exact (hf_cd.continuous.comp hι.continuous).integrable_of_hasCompactSupport
      (hf_cpt.comp_isClosedEmbedding hι)
  have hpolar := TauCeti.integral_eq_integral_Ioi_integral_toSphere gH hgH_int
  rw [hfin_H] at hpolar
  have hnorm_orth : ∀ (ρ : ℝ) (v : Metric.sphere (0 : ↥(orthogonalHyperplane u)) 1),
      ‖s • u + (ρ • v.1).1‖ = √(s ^ 2 + ρ ^ 2) := fun ρ v ↦ by
    have horth : ⟪s • u, (ρ • v.1).1⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        (mem_orthogonalHyperplane_iff u _).mp (ρ • v.1).2, mul_zero]
    have hnsq : ‖s • u + (ρ • v.1).1‖ ^ 2 = s ^ 2 + ρ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs,
        sq_abs, Submodule.norm_coe, norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_eq_abs,
        sq_abs]
    rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
  have hsphere_eval : ∀ ρ : ℝ,
      (∫ v : Metric.sphere (0 : ↥(orthogonalHyperplane u)) 1, gH (ρ • v.1)
        ∂(volume : Measure ↥(orthogonalHyperplane u)).toSphere) =
        MvPolynomial.sphereSurfaceArea (n - 1) * F √(s ^ 2 + ρ ^ 2) := fun ρ ↦ by
    have hcongr : (fun v : Metric.sphere (0 : ↥(orthogonalHyperplane u)) 1 ↦ gH (ρ • v.1)) =
        fun _ ↦ F √(s ^ 2 + ρ ^ 2) := funext fun v ↦ by
      dsimp only [gH]
      rw [hnorm_orth]
    rw [hcongr, MeasureTheory.integral_const, Measure.real, TauCeti.toSphere_volume_apply_univ,
      hfin_H, ← MvPolynomial.sphereSurfaceArea_def,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos hn1_pos).le, smul_eq_mul]
  rw [hpolar]
  simp_rw [hsphere_eval]
  let m := (n - 3) / 2
  have hn_eq : n - 1 - 1 = 2 * m + 1 := by
    obtain ⟨k, hk⟩ := hn_odd
    dsimp only [m]
    omega
  rw [hn_eq]
  have hpull :
      (∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) •
        (MvPolynomial.sphereSurfaceArea (n - 1) * F √(s ^ 2 + r ^ 2))) =
        MvPolynomial.sphereSurfaceArea (n - 1) *
          ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * F √(s ^ 2 + r ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rw [hpull, integral_Ioi_pow_mul_comp_sqrt_eq F m s]
  -- Evaluate the radial integral `∫ r in Ioi |s|, (r ^ 2 - s ^ 2) ^ m * F r * r`
  rcases le_or_gt 3 |s| with hs3 | hs3
  · have hzero : (∫ r in Ioi |s|, (r ^ 2 - s ^ 2) ^ m * F r * r) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      rw [hF_three r (by linarith [mem_Ioi.mp hr]), mul_zero, zero_mul]
    rw [hzero, mul_zero, hh_three s hs3]
  · -- Truncate `Ioi |s|` at `3` since `F r = 0` for `r ≥ 3`
    have htrunc : (∫ r in Ioi |s|, (r ^ 2 - s ^ 2) ^ m * F r * r) =
        ∫ r in |s|..3, (r ^ 2 - s ^ 2) ^ m * F r * r := by
      rw [intervalIntegral.integral_of_le hs3.le]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self ?_
      refine ae_of_all _ fun r hr ↦ ?_
      have hr3 : 3 ≤ r := by
        simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_le] at hr
        rcases hr.2 with h1 | h2
        · exact absurd hr.1 h1
        · exact h2.le
      rw [hF_three r hr3, mul_zero, zero_mul]
    rw [htrunc]
    let c : ℝ := (-1 : ℝ) ^ (m + 1) * 2 /
      (MvPolynomial.sphereSurfaceArea (n - 1) * (m.factorial : ℝ))
    have hc_mul : MvPolynomial.sphereSurfaceArea (n - 1) *
        (c * ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / 2)) = 1 := by
      have hω_ne : MvPolynomial.sphereSurfaceArea (n - 1) ≠ 0 :=
        (MvPolynomial.sphereSurfaceArea_pos hn1_pos).ne'
      have hfact_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      dsimp only [c]
      calc
        MvPolynomial.sphereSurfaceArea (n - 1) *
            ((-1 : ℝ) ^ (m + 1) * 2 /
              (MvPolynomial.sphereSurfaceArea (n - 1) * (m.factorial : ℝ)) *
              ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / 2)) =
            ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) *
              (MvPolynomial.sphereSurfaceArea (n - 1) / MvPolynomial.sphereSurfaceArea (n - 1)) *
              ((m.factorial : ℝ) / (m.factorial : ℝ)) * (2 / 2) := by ring
        _ = 1 * 1 * 1 * 1 := by rw [hsign, div_self hω_ne, div_self hfact_ne, div_self two_ne_zero]
        _ = 1 := by ring
    rcases le_or_gt |s| 1 with hs1 | hs1
    · -- Case `|s| ≤ 1`: `F r = 0` on `[|s|, 1]`, integrate by parts on `[1, 3]`
      have hsplit : (∫ r in |s|..3, (r ^ 2 - s ^ 2) ^ m * F r * r) =
          (∫ r in |s|..1, (r ^ 2 - s ^ 2) ^ m * F r * r) +
            ∫ r in 1..3, (r ^ 2 - s ^ 2) ^ m * F r * r :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous (fun r ↦ (r ^ 2 - s ^ 2) ^ m * F r * r)).intervalIntegrable
            |s| 1)
          ((by fun_prop : Continuous (fun r ↦ (r ^ 2 - s ^ 2) ^ m * F r * r)).intervalIntegrable
            1 3)).symm
      have hleft_zero : (∫ r in |s|..1, (r ^ 2 - s ^ 2) ^ m * F r * r) = 0 := by
        rw [intervalIntegral.integral_of_le hs1]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        rw [hF_one r hr.2, mul_zero, zero_mul]
      have hcongr_13 : (∫ r in 1..3, (r ^ 2 - s ^ 2) ^ m * F r * r) =
          c * ∫ r in 1..3, (r ^ 2 - s ^ 2) ^ m * ((radialDerivStep^[m + 1]) h r) * r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hr
        have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
        dsimp only [F, m, c]
        rw [oddDimRadialProfile_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hr_pos hn)]
        ring
      have hbnd1 : ∀ j : ℕ, (1 ^ 2 - s ^ 2) * ((radialDerivStep^[j]) h 1) = 0 := fun j ↦ by
        have hj := radialDerivStep_iterate_eq_zero_of_Ioc j
          (fun t ht ↦ hh_one t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) ⟨zero_lt_one, le_refl 1⟩
        rw [hj, mul_zero]
      rw [hsplit, hleft_zero, zero_add, hcongr_13,
        integral_sub_sq_pow_mul_radialDerivStep_iterate hh_cd hh_three zero_lt_one (by norm_num) s
          hbnd1 m,
        ← mul_assoc c, ← mul_assoc (MvPolynomial.sphereSurfaceArea (n - 1)), hc_mul, one_mul,
        hh_one 1 (by norm_num), hh_one s hs1]
    · -- Case `1 < |s| < 3`: `|s| > 0`, integrate by parts on `[|s|, 3]`
      have hs_pos : 0 < |s| := lt_trans zero_lt_one hs1
      have hcongr_s3 : (∫ r in |s|..3, (r ^ 2 - s ^ 2) ^ m * F r * r) =
          c * ∫ r in |s|..3, (r ^ 2 - s ^ 2) ^ m * ((radialDerivStep^[m + 1]) h r) * r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs3.le] at hr
        have hr_pos : 0 < r := lt_of_lt_of_le hs_pos hr.1
        dsimp only [F, m, c]
        rw [oddDimRadialProfile_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hr_pos hn)]
        ring
      have hbnd_s : ∀ j : ℕ, (|s| ^ 2 - s ^ 2) * ((radialDerivStep^[j]) h |s|) = 0 := fun j ↦ by
        rw [sq_abs, sub_self, zero_mul]
      have heven_abs : h |s| = h s := by
        rcases le_total 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0]
        · rw [abs_of_nonpos hs0, hh_even s]
      rw [hcongr_s3,
        integral_sub_sq_pow_mul_radialDerivStep_iterate hh_cd hh_three hs_pos hs3.le s hbnd_s m,
        ← mul_assoc c, ← mul_assoc (MvPolynomial.sphereSurfaceArea (n - 1)), hc_mul, one_mul,
        heven_abs]

/-- Unit-ball radial counterexample to unique continuation for the odd-dimensional Radon
transform ($n \ge 3$ odd): produces a smooth compactly supported radial function $f(x) = F(\|x\|)$
vanishing on $B(0, 1)$ whose Radon transform vanishes on every hyperplane intersecting $B(0, 1)$. -/
theorem exists_radonTransform_counterexample_unitBall_of_odd_dim {n : ℕ} (hn2 : 2 ≤ n)
    (hn_odd : Odd n) :
    ∃ F : ℝ → ℝ,
      ContDiff ℝ ∞ F ∧
      (∀ r : ℝ, r ≤ 1 → F r = 0) ∧
      (∀ r : ℝ, 3 ≤ r → F r = 0) ∧
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F ‖x‖
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      f ≠ 0 ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f x = 0) ∧
      (∀ (u : EuclideanSpace ℝ (Fin n)) (s : ℝ),
        ‖u‖ = 1 → |s| < 1 → radonTransform (fun x ↦ (f x : ℂ)) u s = 0) ∧
      (∀ ξ : AffineDPlane n (n - 1),
        (ξ.carrier ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty →
          dPlaneTransform f ξ = 0) := by
  obtain ⟨h, hh_cd, hh_even, hh_ne, hh_one, hh_three⟩ := exists_even_contDiff_bump_Ioo_one_three
  let F := oddDimRadialProfile n h
  have hF_cd : ContDiff ℝ ∞ F := contDiff_oddDimRadialProfile n hh_cd hh_one
  have hF_one : ∀ r : ℝ, r ≤ 1 → F r = 0 :=
    fun r hr ↦ oddDimRadialProfile_eq_zero_of_le_one hh_one hr
  have hF_three : ∀ r : ℝ, 3 ≤ r → F r = 0 :=
    fun r hr ↦ oddDimRadialProfile_eq_zero_of_three_le hh_three hr
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F ‖x‖
  have hf_cd : ContDiff ℝ ∞ f := contDiff_radialLift hF_cd hF_one
  have hf_cpt : HasCompactSupport f := hasCompactSupport_radialLift hF_three
  have hu₀ : ‖(EuclideanSpace.single ⟨0, by omega⟩ 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hh_ne
    ext s
    have hrad := radonTransform_radialLift_eq hn2 hn_odd hh_cd hh_even hh_one hh_three _ hu₀ s
    have hfC0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x : ℂ)) = 0 := by
      ext x
      simp [hf0]
    rw [hfC0, radonTransform_zero] at hrad
    exact Complex.ofReal_eq_zero.mp hrad.symm
  have hf_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hF_one ‖x‖ hx.le
  have hrad_ball : ∀ (u : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      ‖u‖ = 1 → |s| < 1 → radonTransform (fun x ↦ (f x : ℂ)) u s = 0 := fun u s hu hs ↦ by
    rw [radonTransform_radialLift_eq hn2 hn_odd hh_cd hh_even hh_one hh_three u hu s,
      hh_one s hs.le, Complex.ofReal_zero]
  refine ⟨F, hF_cd, hF_one, hF_three, hf_cd, hf_cpt, hf_ne, hf_ball, hrad_ball, ?_⟩
  intro ξ ⟨x, hxξ, hxB⟩
  have hperp_dim : Module.finrank ℝ ↥ξ.dirᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal ξ.dir
    rw [ξ.finrank_dir, finrank_euclideanSpace_fin] at hsum
    omega
  have : Nontrivial ↥ξ.dirᗮ := Module.nontrivial_of_finrank_pos (by rw [hperp_dim]; omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : ↥ξ.dirᗮ)
  have hv_norm_ne : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hv)
  let u : EuclideanSpace ℝ (Fin n) := ‖v.1‖⁻¹ • v.1
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hv_norm_ne]
  have hu_mem : u ∈ ξ.dirᗮ := ξ.dirᗮ.smul_mem _ v.2
  have hspan_eq : (ℝ ∙ u) = ξ.dirᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)) ?_
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)), hperp_dim]
  have hdir_eq : ξ.dir = orthogonalHyperplane u := by
    rw [orthogonalHyperplane_def, hspan_eq, Submodule.orthogonal_orthogonal]
  let s : ℝ := ⟪ξ.offset, u⟫_ℝ
  have hoff_eq : ξ.offset = s • u := by
    have hmem_span : ξ.offset ∈ (ℝ ∙ u) := by
      rw [hspan_eq]
      exact ξ.offset_mem_orthogonal
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hc_eq : c = s := by
      dsimp only [s]
      rw [← hc, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one]
    rw [← hc, hc_eq]
  have hplane_eq : ξ = AffineDPlane.ofHyperplane u hu s :=
    AffineDPlane.ext hdir_eq hoff_eq
  have hs_lt : |s| < 1 := by
    rw [hplane_eq, AffineDPlane.mem_ofHyperplane_carrier_iff] at hxξ
    rw [Metric.mem_ball, dist_zero_right] at hxB
    have hcs := abs_real_inner_le_norm x u
    rw [hxξ, hu, mul_one] at hcs
    exact lt_of_le_of_lt hcs hxB
  rw [hplane_eq]
  exact Complex.ofReal_eq_zero.mp
    ((ofReal_dPlaneTransform_ofHyperplane f u hu s).trans (hrad_ball u s hu hs_lt))

/-- **Non-unique continuation for the odd-dimensional hyperplane Radon transform**: for $n \ge 2$
odd and any bounded set $U \subset \mathbb{R}^n$, there exists $f \in C_c^\infty(\mathbb{R}^n)$
with $f \neq 0$ and $f|_U = 0$ such that $R f(u, s) = 0$ (and $R_{n-1} f(\xi) = 0$) for every
hyperplane meeting $U$. -/
theorem exists_radonTransform_counterexample_of_odd_dim {n : ℕ} (hn2 : 2 ≤ n) (hn_odd : Odd n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      f ≠ 0 ∧
      (∀ x ∈ U, f x = 0) ∧
      (∀ (u : EuclideanSpace ℝ (Fin n)) (s : ℝ),
        ‖u‖ = 1 →
          (((fun y : ↥(orthogonalHyperplane u) ↦ s • u + y.1) '' Set.univ) ∩ U).Nonempty →
            radonTransform (fun x ↦ (f x : ℂ)) u s = 0) ∧
      (∀ ξ : AffineDPlane n (n - 1), (ξ.carrier ∩ U).Nonempty → dPlaneTransform f ξ = 0) := by
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hU_sub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hx0 := Metric.mem_closedBall.mp (hR₀ hx)
    rw [dist_zero_right] at hx0
    dsimp only [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨F, _, _, _, hf₀_cd, hf₀_cpt, hf₀_ne, hf₀_ball, _, hf₀_dplane⟩ :=
    exists_radonTransform_counterexample_unitBall_of_odd_dim hn2 hn_odd
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F ‖R⁻¹ • x‖
  have hf_cd : ContDiff ℝ ∞ f :=
    hf₀_cd.comp (contDiff_id.const_smul R⁻¹)
  have hf_cpt : HasCompactSupport f :=
    hf₀_cpt.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR_ne))
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hf₀_ne
    ext y
    have hy := congr_fun hf0 (R • y)
    dsimp only [f] at hy
    rw [inv_smul_smul₀ hR_ne] at hy
    exact hy
  have hf_U : ∀ x ∈ U, f x = 0 := fun x hx ↦ by
    have hxB := Metric.mem_ball.mp (hU_sub hx)
    rw [dist_zero_right] at hxB
    dsimp only [f]
    refine hf₀_ball (R⁻¹ • x) ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hR_pos.le]
    exact (inv_mul_lt_iff₀ hR_pos).mpr (by linarith)
  have hf_dplane : ∀ ξ : AffineDPlane n (n - 1),
      (ξ.carrier ∩ U).Nonempty → dPlaneTransform f ξ = 0 := fun ξ ⟨x, hxξ, hxU⟩ ↦ by
    have hscale_eq : ξ = (ξ.scale R⁻¹).scale R := by
      rw [AffineDPlane.scale_mul, mul_inv_cancel₀ hR_ne, AffineDPlane.scale_one]
    have hmeet_ball :
        ((ξ.scale R⁻¹).carrier ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
      refine ⟨R⁻¹ • x, (AffineDPlane.mem_scale_carrier_iff (inv_ne_zero hR_ne) ξ (R⁻¹ • x)).mpr
        (by rwa [inv_inv, smul_inv_smul₀ hR_ne]), ?_⟩
      have hxB := Metric.mem_ball.mp (hU_sub hxU)
      rw [dist_zero_right] at hxB
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg hR_pos.le]
      exact (inv_mul_lt_iff₀ hR_pos).mpr (by linarith)
    have hcomp_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ f (R • y)) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ F ‖y‖ := by
      ext y
      dsimp only [f]
      rw [inv_smul_smul₀ hR_ne]
    rw [hscale_eq, dPlaneTransform_scale hR_ne f (ξ.scale R⁻¹), hcomp_eq,
      hf₀_dplane (ξ.scale R⁻¹) hmeet_ball, mul_zero]
  refine ⟨f, hf_cd, hf_cpt, hf_ne, hf_U, ?_, hf_dplane⟩
  intro u s hu ⟨x, hx_slice, hxU⟩
  have hx_plane : x ∈ (AffineDPlane.ofHyperplane u hu s).carrier := by
    rw [AffineDPlane.mem_ofHyperplane_carrier_iff]
    rcases hx_slice with ⟨y, _, rfl⟩
    exact inner_smul_add_orthogonalHyperplane u hu s y
  have hd0 := hf_dplane (AffineDPlane.ofHyperplane u hu s) ⟨x, hx_plane, hxU⟩
  exact ((ofReal_dPlaneTransform_ofHyperplane f u hu s).symm.trans
    (by rw [hd0, Complex.ofReal_zero]))

end OddDimRadonCounterexample

section EvenDimDPlaneCounterexample

/-- Canonical coordinate embedding $\mathbb{R}^m \to_{\ell i}[\mathbb{R}] \mathbb{R}^n$ ($m \le n$)
padding trailing coordinates with zero. -/
private noncomputable def coordEmbed {n m : ℕ} (hm : m ≤ n) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 < m then y ⟨i.1, h⟩ else 0)
  map_add' y z := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' c y := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  norm_map' y := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 < m then y ⟨i.1, h⟩ else 0)‖ ^ 2 =
        ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      let emb : Fin m ↪ Fin n := ⟨fun k ↦ ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩,
        fun _ _ hab ↦ Fin.ext (Fin.mk.inj hab)⟩
      have hsum : ∑ k : Fin m, (if h : (emb k).1 < m then y.ofLp ⟨(emb k).1, h⟩ else 0) ^ 2 =
          ∑ i ∈ Finset.univ.map emb, (if h : i.1 < m then y.ofLp ⟨i.1, h⟩ else 0) ^ 2 :=
        (Finset.sum_map Finset.univ emb (fun i ↦
          (if h : i.1 < m then y.ofLp ⟨i.1, h⟩ else 0) ^ 2)).symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun i _ hi ↦ by
        have hnot : ¬ i.1 < m := fun hlt ↦
          hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]), ← hsum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [emb]
      split_ifs with hlt <;> [rfl; exact absurd k.2 hlt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Restriction onto the first $m$ coordinates $\mathbb{R}^n \to_L[\mathbb{R}] \mathbb{R}^m$
($m \le n$). -/
private noncomputable def coordProj {n m : ℕ} (hm : m ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun k : Fin m ↦ x ⟨k.1, Nat.lt_of_lt_of_le k.2 hm⟩)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma coordProj_coordEmbed {n m : ℕ} (hm : m ≤ n) (y : EuclideanSpace ℝ (Fin m)) :
    coordProj hm (coordEmbed hm y) = y := by
  ext k
  simp [coordProj, coordEmbed]

private lemma coordEmbed_coordProj_of_mem {n m : ℕ} (hm : m ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ canonicalDSubspace n m) :
    coordEmbed hm (coordProj hm x) = x := by
  ext i
  dsimp only [coordEmbed, coordProj, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hlt
  · rfl
  · exact (hx i (Nat.not_lt.mp hlt)).symm

private lemma norm_coordProj_of_mem {n m : ℕ} (hm : m ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ canonicalDSubspace n m) :
    ‖coordProj hm x‖ = ‖x‖ := by
  calc
    ‖coordProj hm x‖ = ‖coordEmbed hm (coordProj hm x)‖ :=
      ((coordEmbed hm).norm_map _).symm
    _ = ‖x‖ := by rw [coordEmbed_coordProj_of_mem hm hx]

private lemma inner_coordProj_of_mem {n m : ℕ} (hm : m ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ canonicalDSubspace n m)
    (hy : y ∈ canonicalDSubspace n m) :
    ⟪coordProj hm x, coordProj hm y⟫_ℝ = ⟪x, y⟫_ℝ := by
  calc
    ⟪coordProj hm x, coordProj hm y⟫_ℝ =
        ⟪coordEmbed hm (coordProj hm x), coordEmbed hm (coordProj hm y)⟫_ℝ :=
      ((coordEmbed hm).inner_map_map _ _).symm
    _ = ⟪x, y⟫_ℝ := by rw [coordEmbed_coordProj_of_mem hm hx, coordEmbed_coordProj_of_mem hm hy]

/-- Every affine $d$-plane $\xi$ in $\mathbb{R}^n$ ($d + 1 \le n$) can be mapped by a linear
isometry equivalence $A : \mathbb{R}^n \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$ into the
canonical coordinate subspace $\mathbb{R}^{d+1} \times \{0\}^{n - d - 1}$. -/
private lemma exists_isometry_image_affineDPlane_subset_canonical {n d : ℕ} (hd1 : d + 1 ≤ n)
    (ξ : AffineDPlane n d) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (ξ.mapIsometry A).dir ≤ canonicalDSubspace n (d + 1) ∧
      (ξ.mapIsometry A).offset ∈ canonicalDSubspace n (d + 1) := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ ξ.offset
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ξ.dir ⊔ L
  have hspan_le : Module.finrank ℝ L ≤ 1 := by
    by_cases hoff : ξ.offset = 0
    · rw [show L = ℝ ∙ ξ.offset from rfl, hoff, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [show L = ℝ ∙ ξ.offset from rfl, finrank_span_singleton hoff]
  have hW_dim : Module.finrank ℝ W ≤ d + 1 := by
    change Module.finrank ℝ ↥(ξ.dir ⊔ L) ≤ d + 1
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq ξ.dir L
    rw [ξ.finrank_dir] at hsup
    omega
  have hsum_W := Submodule.finrank_add_finrank_orthogonal W
  rw [finrank_euclideanSpace_fin] at hsum_W
  let k : ℕ := d + 1 - Module.finrank ℝ W
  have hk_le : k ≤ Module.finrank ℝ Wᗮ := by omega
  let b := Module.finBasis ℝ Wᗮ
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (Submodule.span ℝ (Set.range (b ∘ Fin.castLE hk_le))).map Wᗮ.subtype
  have hW'_le : W' ≤ Wᗮ := Submodule.map_subtype_le Wᗮ _
  have hW'_dim : Module.finrank ℝ W' = k := by
    rw [(Submodule.equivMapOfInjective Wᗮ.subtype Wᗮ.injective_subtype _).symm.finrank_eq,
      finrank_span_eq_card
        (b.linearIndependent.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)),
      Fintype.card_fin]
  have hdisj : Disjoint W W' := by
    rw [Submodule.disjoint_def]
    intro x hxW hxW'
    have horth := (Submodule.mem_orthogonal W x).mp (hW'_le hxW') x hxW
    exact inner_self_eq_zero.mp horth
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W ⊔ W'
  have hV_dim : Module.finrank ℝ V = d + 1 := by
    change Module.finrank ℝ ↥(W ⊔ W') = d + 1
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hdisj.eq_bot, finrank_bot, add_zero, hW'_dim] at hsup
    omega
  obtain ⟨U, hU⟩ := exists_orthogonalGroup_map_canonicalGrassmannSubspace hd1 ⟨V, hV_dim⟩
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (orthogonalGroupLinearIsometryEquiv U).symm
  have hAV : ∀ v ∈ V, A v ∈ canonicalDSubspace n (d + 1) := fun v hv ↦ by
    have hv' : v ∈ ((canonicalGrassmannSubspace hd1).mapIsometry
        (orthogonalGroupLinearIsometryEquiv U)).1 := by
      rw [hU]
      exact hv
    rcases Submodule.mem_map.mp hv' with ⟨z, hz, rfl⟩
    change (orthogonalGroupLinearIsometryEquiv U).symm
      (orthogonalGroupLinearIsometryEquiv U z) ∈ canonicalDSubspace n (d + 1)
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hz
  refine ⟨A, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hAV y (Submodule.mem_sup_left (Submodule.mem_sup_left hy))
  · exact hAV ξ.offset
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))

/-- Unit-ball counterexample for the even-dimensional $d$-plane transform ($0 < d < n$ even). -/
theorem exists_dPlaneTransform_counterexample_unitBall_of_even {n d : ℕ} (hd0 : 0 < d)
    (hdn : d < n) (hd_even : Even d) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      f ≠ 0 ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f x = 0) ∧
      (∀ ξ : AffineDPlane n d,
        (ξ.carrier ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty →
          dPlaneTransform f ξ = 0) := by
  have hd1_le : d + 1 ≤ n := by omega
  have hd1_odd : Odd (d + 1) := hd_even.add_one
  obtain ⟨F, hF_cd, hF_one, hF_three, _, _, hfd_ne, _, _, hf_d_unit⟩ :=
    exists_radonTransform_counterexample_unitBall_of_odd_dim (by omega : 2 ≤ d + 1) hd1_odd
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F ‖x‖
  have hf_cd : ContDiff ℝ ∞ f := contDiff_radialLift hF_cd hF_one
  have hf_cpt : HasCompactSupport f := hasCompactSupport_radialLift hF_three
  have hf_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, f x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hF_one ‖x‖ hx.le
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hfd_ne
    ext y
    have hy0 := congr_fun hf0 (coordEmbed hd1_le y)
    dsimp only [f] at hy0
    rwa [(coordEmbed hd1_le).norm_map y] at hy0
  refine ⟨f, hf_cd, hf_cpt, hf_ne, hf_ball, ?_⟩
  intro ξ ⟨x₀, hx₀ξ, hx₀B⟩
  obtain ⟨A, hA_dir, hA_off⟩ := exists_isometry_image_affineDPlane_subset_canonical hd1_le ξ
  have hf_inv : f ∘ A.symm = f := by
    ext z
    dsimp only [Function.comp_apply, f]
    rw [A.symm.norm_map]
  have htr := dPlaneTransform_mapIsometry A f ξ
  rw [hf_inv] at htr
  rw [← htr]
  let η : AffineDPlane n d := ξ.mapIsometry A
  let σ₀ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := η.dir.map (coordProj hd1_le)
  have hσ₀_dim : Module.finrank ℝ σ₀ = d := by
    have hinj_dir : Set.InjOn (coordProj hd1_le) η.dir := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h1 := congr_arg (coordEmbed hd1_le) heq
      rwa [coordEmbed_coordProj_of_mem hd1_le (hA_dir hy₁),
        coordEmbed_coordProj_of_mem hd1_le (hA_dir hy₂)] at h1
    have hrange : LinearMap.range ((coordProj hd1_le).comp η.dir.subtype) = σ₀ := by
      ext z; simp [σ₀]
    suffices Module.finrank ℝ σ₀ = Module.finrank ℝ ↥η.dir from this.trans η.finrank_dir
    rw [← hrange]
    exact (LinearEquiv.ofInjective ((coordProj hd1_le).comp η.dir.subtype)
      (fun a b hab ↦ Subtype.ext (hinj_dir a.2 b.2 hab))).finrank_eq.symm
  let η₀ : AffineDPlane (d + 1) d :=
    { dir := σ₀
      finrank_dir := by simpa [Nat.add_sub_cancel] using hσ₀_dim
      offset := coordProj hd1_le η.offset
      offset_mem_orthogonal := by
        rw [Submodule.mem_orthogonal]
        rintro w ⟨y, hy, rfl⟩
        rw [inner_coordProj_of_mem hd1_le (hA_dir hy) hA_off]
        exact (Submodule.mem_orthogonal η.dir η.offset).mp η.offset_mem_orthogonal y hy }
  let eDir : ↥η.dir ≃ₗᵢ[ℝ] ↥η₀.dir :=
    { toFun := fun y ↦ ⟨coordProj hd1_le y.1, Submodule.mem_map_of_mem y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _)
      invFun := fun z ↦ ⟨coordEmbed hd1_le z.1, by
        rcases Submodule.mem_map.mp z.2 with ⟨y, hy, hyz⟩
        have h1 := congr_arg (coordEmbed hd1_le) hyz
        rw [coordEmbed_coordProj_of_mem hd1_le (hA_dir hy)] at h1
        rwa [← h1]⟩
      left_inv := fun y ↦ Subtype.ext (coordEmbed_coordProj_of_mem hd1_le (hA_dir y.2))
      right_inv := fun z ↦ Subtype.ext (coordProj_coordEmbed hd1_le z.1)
      norm_map' := fun y ↦ norm_coordProj_of_mem hd1_le (hA_dir y.2) }
  have hmeet_d :
      (η₀.carrier ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).Nonempty := by
    have hx₁_mem : A x₀ ∈ η.carrier := by
      rw [AffineDPlane.mem_mapIsometry_carrier_iff, LinearIsometryEquiv.symm_apply_apply]
      exact hx₀ξ
    have hx₁_can : A x₀ ∈ canonicalDSubspace n (d + 1) := by
      have hsub : A x₀ - η.offset ∈ η.dir := (η.mem_carrier_iff (A x₀)).mp hx₁_mem
      have hsum := (canonicalDSubspace n (d + 1)).add_mem (hA_dir hsub) hA_off
      rwa [sub_add_cancel] at hsum
    refine ⟨coordProj hd1_le (A x₀), ?_, ?_⟩
    · rw [AffineDPlane.mem_carrier_iff]
      have hsub : A x₀ - η.offset ∈ η.dir := (η.mem_carrier_iff (A x₀)).mp hx₁_mem
      change coordProj hd1_le (A x₀) - coordProj hd1_le η.offset ∈ σ₀
      rw [← map_sub]
      exact Submodule.mem_map_of_mem hsub
    · rw [Metric.mem_ball, dist_zero_right, norm_coordProj_of_mem hd1_le hx₁_can, A.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hx₀B
  have hmp : MeasurePreserving eDir.toHomeomorph.toMeasurableEquiv volume volume :=
    eDir.measurePreserving
  have hcongr : (fun y : ↥η.dir ↦ F ‖y.1 + η.offset‖) =
      (fun z : ↥η₀.dir ↦ F ‖z.1 + η₀.offset‖) ∘ eDir.toHomeomorph.toMeasurableEquiv := by
    ext y
    have hmem_sum : y.1 + η.offset ∈ canonicalDSubspace n (d + 1) :=
      (canonicalDSubspace n (d + 1)).add_mem (hA_dir y.2) hA_off
    change F ‖y.1 + η.offset‖ = F ‖coordProj hd1_le y.1 + coordProj hd1_le η.offset‖
    rw [← map_add, norm_coordProj_of_mem hd1_le hmem_sum]
  rw [dPlaneTransform_apply]
  dsimp only [f]
  rw [hcongr]
  exact (hmp.integral_comp' (fun z : ↥η₀.dir ↦ F ‖z.1 + η₀.offset‖)).trans
    (by simpa [dPlaneTransform_apply, Nat.add_sub_cancel] using hf_d_unit η₀ hmeet_d)

/-- **Non-unique continuation for the even-dimensional $d$-plane transform**: for $0 < d < n$
even and any bounded set $U \subset \mathbb{R}^n$, there exists
$f \in C_c^\infty(\mathbb{R}^n)$ with $f \neq 0$ and $f|_U = 0$ such that $R_d f(\xi) = 0$ for
every affine $d$-plane $\xi$ intersecting $U$. -/
theorem exists_dPlaneTransform_counterexample_of_even {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    (hd_even : Even d) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_bdd : Bornology.IsBounded U) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      f ≠ 0 ∧
      (∀ x ∈ U, f x = 0) ∧
      (∀ ξ : AffineDPlane n d, (ξ.carrier ∩ U).Nonempty → dPlaneTransform f ξ = 0) := by
  obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hU_sub : U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hx0 := Metric.mem_closedBall.mp (hR₀ hx)
    rw [dist_zero_right] at hx0
    dsimp only [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨f₀, hf₀_cd, hf₀_cpt, hf₀_ne, hf₀_ball, hf₀_dplane⟩ :=
    exists_dPlaneTransform_counterexample_unitBall_of_even hd0 hdn hd_even
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f₀ (R⁻¹ • x)
  have hf_cd : ContDiff ℝ ∞ f := hf₀_cd.comp (contDiff_id.const_smul R⁻¹)
  have hf_cpt : HasCompactSupport f :=
    hf₀_cpt.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR_ne))
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hf₀_ne
    ext y
    have hy := congr_fun hf0 (R • y)
    dsimp only [f] at hy
    rw [inv_smul_smul₀ hR_ne] at hy
    exact hy
  have hf_U : ∀ x ∈ U, f x = 0 := fun x hx ↦ by
    have hxB := Metric.mem_ball.mp (hU_sub hx)
    rw [dist_zero_right] at hxB
    refine hf₀_ball (R⁻¹ • x) ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hR_pos.le]
    exact (inv_mul_lt_iff₀ hR_pos).mpr (by linarith)
  refine ⟨f, hf_cd, hf_cpt, hf_ne, hf_U, fun ξ ⟨x, hxξ, hxU⟩ ↦ ?_⟩
  have hscale_eq : ξ = (ξ.scale R⁻¹).scale R := by
    rw [AffineDPlane.scale_mul, mul_inv_cancel₀ hR_ne, AffineDPlane.scale_one]
  have hmeet_ball :
      ((ξ.scale R⁻¹).carrier ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
    refine ⟨R⁻¹ • x, (AffineDPlane.mem_scale_carrier_iff (inv_ne_zero hR_ne) ξ (R⁻¹ • x)).mpr
      (by rwa [inv_inv, smul_inv_smul₀ hR_ne]), ?_⟩
    have hxB := Metric.mem_ball.mp (hU_sub hxU)
    rw [dist_zero_right] at hxB
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg hR_pos.le]
    exact (inv_mul_lt_iff₀ hR_pos).mpr (by linarith)
  have hcomp_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ f (R • y)) = f₀ := by
    ext y
    dsimp only [f]
    rw [inv_smul_smul₀ hR_ne]
  rw [hscale_eq, dPlaneTransform_scale hR_ne f (ξ.scale R⁻¹), hcomp_eq,
    hf₀_dplane (ξ.scale R⁻¹) hmeet_ball, mul_zero]

end EvenDimDPlaneCounterexample

section NormalOperatorCounterexample

/-- **Non-unique continuation for the even-dimensional $d$-plane normal operator (via $d$-plane
counterexamples)**: for $0 < d < n$ even and any bounded set $U \subset \mathbb{R}^n$,
there exists $f \in C_c^\infty(\mathbb{R}^n)$ with $f \neq 0$ and $f|_U = 0$ such that
$\mathcal{N}_d f(x) = 0$ for every $x \in U$. -/
theorem exists_dPlaneNormal_counterexample_of_even {n d : ℕ} (hd0 : 0 < d) (hdn : d < n)
    (hd_even : Even d) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_bdd : Bornology.IsBounded U) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧
      f ≠ 0 ∧
      (∀ x ∈ U, f x = 0) ∧
      (∀ x ∈ U, dPlaneNormal (d := d) f x = 0) := by
  obtain ⟨f, hf_cd, hf_cpt, hf_ne, hf_U, hf_dplane⟩ :=
    exists_dPlaneTransform_counterexample_of_even hd0 hdn hd_even hU_bdd
  exact ⟨f, hf_cd, hf_cpt, hf_ne, hf_U,
    fun x hx ↦ dPlaneNormal_eq_zero_of_forall_inter_nonempty hf_dplane hx⟩

end NormalOperatorCounterexample

end Papers.arxiv_2502_07249
