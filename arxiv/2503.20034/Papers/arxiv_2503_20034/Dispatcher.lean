module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Shira Tanny, "On the
   (Dis)connection between growth and primitive periodic points", arXiv:2503.20034,
   https://arxiv.org/abs/2503.20034, DOI: https://doi.org/10.1112/blms.70287. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2503_20034.Basic

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Analysis.SeveralComplexVariables.SubharmonicPuncture
import PaperLib.Analysis.SeveralComplexVariablesDbar.SingularHormander
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Entire Dispatcher Functions of Order Zero via Hörmander's `∂̄`-Estimate

Formalizes the dispatcher existence lemma of Adi Glücksam and
Shira Tanny, *On the (Dis)connection Between Growth and Primitive Periodic Points*
(`arXiv:2503.20034`, `P-periodic-points.tex`), constructing entire
functions
$f : \mathbb{C} \to \mathbb{C}$ with uniform growth bound
$M_f(r) \le C \exp(C \log^2(r + 1))$ ($C > 1$ independent of $J$ and $M$) that interpolate
$f(2^n) = M$ for $n \in J$ and $f(2^n) = 0$ for $n \in \mathbb{N}_{\ge 2} \setminus J$.

## Main declarations

- `Papers.arxiv_2503_20034.exists_dispatcher_function`: full dispatcher existence theorem for any
  subset
  `J ⊆ {n : ℕ | 2 ≤ n}` (finite, infinite, or empty) and any `M : ℂ` with
  `∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2`.
- `Papers.arxiv_2503_20034.exists_dispatcher_function_nonempty`: specialization for nonempty `J`
  under the
  hypothesis `‖M‖ ≤ ((sInf J : ℕ) : ℝ) ^ 2`.
- `Papers.arxiv_2503_20034.exists_singleton_dispatcher`: singleton specialization `J = {m}`, `M =
  m ^ 2`
  (`2 ≤ m`) with uniform constant `C_D > 0` independent of `m`, feeding directly into
  `Papers.arxiv_2503_20034.exists_holomorphic_ppp_c2`.

## Source correspondence

In `P-periodic-points.tex`:

- Section 3.1 (`\label{subsec:dispatcher}`, lines 151--262):
  `Papers.arxiv_2503_20034.exists_dispatcher_function`,
  `Papers.arxiv_2503_20034.exists_dispatcher_function_nonempty`,
  `Papers.arxiv_2503_20034.exists_singleton_dispatcher`.

## Formalization Notes

None (the statement generalizes the real parameter bound $M \le (\min J)^2$ to arbitrary
`M : ℂ` with `∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2`, covering $J = \emptyset$ cleanly, with the nonempty
`sInf J` specialization provided in `exists_dispatcher_function_nonempty`).
-/

public section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Real Topology

namespace Papers.arxiv_2503_20034

/-! ### Step 1: Subharmonic radial weight and disjoint punctured disks -/

section WeightAndDisks

private def weightConst : ℝ := 2048

private noncomputable def logMaxExp (z : ℂ) : ℝ :=
  Real.log (max ‖z‖ (Real.exp 1))

private noncomputable def baseWeight (z : ℂ) : ℝ :=
  weightConst * (logMaxExp z) ^ 2

private noncomputable def diskCenter (k : ℕ) : ℂ :=
  (2 : ℂ) ^ (k + 2)

private noncomputable def punctureRadius (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 2) / 8

private noncomputable def cutoffRadius (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 2) / 4

private noncomputable def laplacianLower (k : ℕ) : ℝ :=
  2 * weightConst / ((2 : ℝ) ^ (k + 3)) ^ 2

private lemma one_le_logMaxExp (z : ℂ) : 1 ≤ logMaxExp z := by
  rw [logMaxExp]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (max ‖z‖ (Real.exp 1)) :=
        Real.log_le_log (Real.exp_pos 1) (le_max_right ‖z‖ (Real.exp 1))

private lemma nonneg_logMaxExp (z : ℂ) : 0 ≤ logMaxExp z :=
  zero_le_one.trans (one_le_logMaxExp z)

private lemma continuous_logMaxExp : Continuous logMaxExp := by
  refine Continuous.log (continuous_norm.max continuous_const) fun z ↦ ?_
  exact ((Real.exp_pos 1).trans_le (le_max_right ‖z‖ (Real.exp 1))).ne'

private lemma continuous_baseWeight : Continuous baseWeight :=
  continuous_const.mul (continuous_logMaxExp.pow 2)

private lemma coe_max_real (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

private lemma coe_logMaxExp_eq_max (z : ℂ) :
    ((logMaxExp z : ℝ) : EReal) = max (ENNReal.log (ENNReal.ofReal ‖z‖)) (1 : EReal) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [logMaxExp, max_eq_right (Real.exp_pos 1).le]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_one, ← coe_max_real, EReal.coe_eq_coe_iff]
    rcases le_total ‖z‖ (Real.exp 1) with hle | hle
    · have hlog : Real.log ‖z‖ ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log hpos hle
      simp [logMaxExp, max_eq_right hle, max_eq_right hlog]
    · have hlog : 1 ≤ Real.log ‖z‖ := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) hle
      simp [logMaxExp, max_eq_left hle, max_eq_left hlog]

private lemma isPlurisubharmonicOn_logMaxExp :
    IsPlurisubharmonicOn (fun z ↦ (logMaxExp z : EReal)) Set.univ := by
  have hlog : IsPlurisubharmonicOn (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖z‖)) Set.univ :=
    isPlurisubharmonicOn_log_ofReal_norm isOpen_univ differentiableOn_id
  have h1 : IsPlurisubharmonicOn (fun _ : ℂ ↦ (1 : EReal)) Set.univ :=
    isPlurisubharmonicOn_coe_const (1 : ℝ) Set.univ
  exact (hlog.max h1).congr fun z _ ↦ (coe_logMaxExp_eq_max z).symm

private lemma isPlurisubharmonicOn_baseWeight :
    IsPlurisubharmonicOn (fun z ↦ (baseWeight z : EReal)) Set.univ := by
  let ψ : ℝ → ℝ := fun t ↦ weightConst * (max t 0) ^ 2
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    have hsq : ConvexOn ℝ Set.univ (fun s : ℝ ↦ s ^ 2) := Even.convexOn_pow (by decide)
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmax_le : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
      refine max_le ?_
        (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left y 0) hb)
    have hsq1 : (max (a * x + b * y) 0) ^ 2 ≤ (a * max x 0 + b * max y 0) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ 0) hmax_le 2
    have hsq2 : (a * max x 0 + b * max y 0) ^ 2 ≤ a * (max x 0) ^ 2 + b * (max y 0) ^ 2 :=
      hsq.2 (mem_univ _) (mem_univ _) ha hb hab
    have hC : (0 : ℝ) ≤ weightConst := by norm_num [weightConst]
    dsimp only [ψ]
    simp only [smul_eq_mul]
    nlinarith
  have hψ_mono : Monotone ψ := fun x y hxy ↦ by
    dsimp only [ψ]
    have hC : (0 : ℝ) ≤ weightConst := by norm_num [weightConst]
    have hmax : max x 0 ≤ max y 0 := max_le_max hxy le_rfl
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right x 0) hmax 2) hC
  have hcomp := (isPlurisubharmonicOn_logMaxExp.comp_convexOn_monotone
    continuous_logMaxExp.continuousOn hψ_conv hψ_mono).2
  refine hcomp.congr fun z _ ↦ ?_
  dsimp only [ψ, baseWeight]
  rw [max_eq_left (nonneg_logMaxExp z)]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma two_le_exp_one : 2 ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp 1]

private noncomputable def radialLogSq (t : ℝ) : ℝ :=
  (weightConst / 4) * (Real.log t) ^ 2

private lemma baseWeight_eq_radialLogSq_norm_sq {z : ℂ} (hz : 3 < ‖z‖) :
    baseWeight z = radialLogSq (‖z‖ ^ 2) := by
  have hexp : Real.exp 1 ≤ ‖z‖ := exp_one_lt_three.le.trans hz.le
  simp only [baseWeight, logMaxExp, max_eq_left hexp, radialLogSq, Real.log_pow, Nat.cast_ofNat]
  ring

private lemma contDiffAt_radialLogSq {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 2 radialLogSq t :=
  contDiffAt_const.mul (((Real.contDiffAt_log).2 ht.ne').pow 2)

private lemma deriv_radialLogSq {t : ℝ} (ht : 0 < t) :
    deriv radialLogSq t = (weightConst / 2) * Real.log t * t⁻¹ := by
  have hd : HasDerivAt radialLogSq ((weightConst / 2) * Real.log t * t⁻¹) t := by
    have h1 := ((Real.hasDerivAt_log ht.ne').pow 2).const_mul (weightConst / 4)
    have h2 : (weightConst / 4) * ((2 : ℕ) * Real.log t ^ (2 - 1) * t⁻¹) =
        (weightConst / 2) * Real.log t * t⁻¹ := by
      norm_num; ring
    exact h2 ▸ h1
  exact hd.deriv

private lemma deriv_deriv_radialLogSq {t : ℝ} (ht : 0 < t) :
    deriv (deriv radialLogSq) t = (weightConst / 2) * (1 - Real.log t) * (t ^ 2)⁻¹ := by
  have hev : deriv radialLogSq =ᶠ[𝓝 t] fun s ↦ (weightConst / 2) * Real.log s * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using deriv_radialLogSq hs
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun s ↦ (weightConst / 2) * Real.log s * s⁻¹)
      ((weightConst / 2) * (1 - Real.log t) * (t ^ 2)⁻¹) t := by
    have hmul := ((Real.hasDerivAt_log ht.ne').const_mul (weightConst / 2)).mul
      (hasDerivAt_inv ht.ne')
    convert hmul using 1
    field_simp [ht.ne']
    ring
  exact hd.deriv

private lemma laplacian_baseWeight_of_three_lt_norm {z : ℂ} (hz : 3 < ‖z‖) :
    ContDiffAt ℝ 2 baseWeight z ∧ Δ baseWeight z = 2 * weightConst / ‖z‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ := zero_lt_three.trans hz
  have ht_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hz_pos
  have hev : baseWeight =ᶠ[𝓝 z] (radialLogSq ∘ fun w : ℂ ↦ ‖w‖ ^ 2) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact baseWeight_eq_radialLogSq_norm_sq hw
  have hF : ContDiffAt ℝ 2 radialLogSq (‖z‖ ^ 2) := contDiffAt_radialLogSq ht_pos
  have hq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  refine ⟨(hF.comp z hq).congr_of_eventuallyEq hev, ?_⟩
  rw [(laplacian_congr_nhds hev).eq_of_nhds, hF.laplacian_comp (q := fun w : ℂ ↦ ‖w‖ ^ 2) hq]
  have hΔq : Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
    rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]
    norm_num
  have hgradq : ‖(∇ (fun w : ℂ ↦ ‖w‖ ^ 2)) z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    have hfderiv : fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 2 • innerSL ℝ z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv
    have hgrad : (∇ (fun w : ℂ ↦ ‖w‖ ^ 2)) z = (2 : ℝ) • z := by
      apply (InnerProductSpace.toDual ℝ ℂ).injective
      ext v
      rw [InnerProductSpace.toDual_apply_apply, gradient,
        InnerProductSpace.toDual_symm_apply, hfderiv]
      simp
      ring
    rw [hgrad, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  rw [deriv_deriv_radialLogSq ht_pos, deriv_radialLogSq ht_pos, hgradq, hΔq]
  field_simp [hz_pos.ne']
  ring

private lemma norm_diskCenter (k : ℕ) : ‖diskCenter k‖ = (2 : ℝ) ^ (k + 2) := by
  simp [diskCenter]

private lemma norm_ge_of_mem_closedBall_cutoff {k : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (diskCenter k) (cutoffRadius k)) :
    (3 / 4 : ℝ) * (2 : ℝ) ^ (k + 2) ≤ ‖z‖ := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have htri : ‖diskCenter k‖ - ‖z - diskCenter k‖ ≤ ‖z‖ := by
    linarith [norm_sub_norm_le (diskCenter k) z, norm_sub_rev (diskCenter k) z]
  rw [norm_diskCenter] at htri
  dsimp only [cutoffRadius] at hz
  linarith

private lemma norm_le_of_mem_closedBall_cutoff {k : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (diskCenter k) (cutoffRadius k)) :
    ‖z‖ ≤ (5 / 4 : ℝ) * (2 : ℝ) ^ (k + 2) := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have htri : ‖z‖ ≤ ‖z - diskCenter k‖ + ‖diskCenter k‖ := by
    have h := norm_add_le (z - diskCenter k) (diskCenter k)
    rwa [sub_add_cancel] at h
  rw [norm_diskCenter] at htri
  dsimp only [cutoffRadius] at hz
  linarith

private lemma three_lt_norm_of_mem_ball_cutoff {k : ℕ} {z : ℂ}
    (hz : z ∈ ball (diskCenter k) (cutoffRadius k)) : 3 < ‖z‖ := by
  rw [mem_ball, dist_eq_norm] at hz
  have htri : ‖diskCenter k‖ - ‖z - diskCenter k‖ ≤ ‖z‖ := by
    linarith [norm_sub_norm_le (diskCenter k) z, norm_sub_rev (diskCenter k) z]
  rw [norm_diskCenter] at htri
  dsimp only [cutoffRadius] at hz
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma pairwise_disjoint_closedBall_cutoff :
    Pairwise fun i j ↦ Disjoint (closedBall (diskCenter i) (cutoffRadius i))
      (closedBall (diskCenter j) (cutoffRadius j)) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (closedBall (diskCenter i) (cutoffRadius i))
      (closedBall (diskCenter j) (cutoffRadius j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hzi hzj ↦ ?_
    have h1 := norm_le_of_mem_closedBall_cutoff hzi
    have h2 := norm_ge_of_mem_closedBall_cutoff hzj
    have hpow : (2 : ℝ) ^ (i + 3) ≤ (2 : ℝ) ^ (j + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hstep : (2 : ℝ) ^ (i + 3) = 2 * (2 : ℝ) ^ (i + 2) := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (i + 2) := by positivity
    linarith
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · exact (hij rfl).elim
  · exact (hlt h).symm

private lemma punctureRadius_lt_cutoffRadius (k : ℕ) : punctureRadius k < cutoffRadius k := by
  dsimp only [punctureRadius, cutoffRadius]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  linarith

private lemma pairwise_disjoint_ball_puncture :
    Pairwise fun i j ↦ Disjoint (ball (diskCenter i) (punctureRadius i))
      (ball (diskCenter j) (punctureRadius j)) := by
  intro i j hij
  exact (pairwise_disjoint_closedBall_cutoff hij).mono
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (punctureRadius_lt_cutoffRadius i).le))
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (punctureRadius_lt_cutoffRadius j).le))

private lemma laplacianLower_le_laplacian_baseWeight {k : ℕ} {z : ℂ}
    (hz : z ∈ ball (diskCenter k) (punctureRadius k)) :
    laplacianLower k ≤ Δ baseWeight z := by
  have hz_cut : z ∈ ball (diskCenter k) (cutoffRadius k) :=
    ball_subset_ball (punctureRadius_lt_cutoffRadius k).le hz
  have h3 := three_lt_norm_of_mem_ball_cutoff hz_cut
  rw [(laplacian_baseWeight_of_three_lt_norm h3).2]
  dsimp only [laplacianLower]
  have hC : (0 : ℝ) < 2 * weightConst := by norm_num [weightConst]
  have hle : ‖z‖ ≤ (2 : ℝ) ^ (k + 3) := by
    have h1 := norm_le_of_mem_closedBall_cutoff (ball_subset_closedBall hz_cut)
    have h2 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    linarith
  exact div_le_div_of_nonneg_left hC.le (sq_pos_of_pos (zero_lt_three.trans h3))
    (pow_le_pow_left₀ (norm_nonneg z) hle 2)

private lemma baseWeight_le_on_closedBall_puncture {k : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (diskCenter k) (punctureRadius k)) :
    baseWeight z ≤ weightConst * ((k + 3 : ℕ) : ℝ) ^ 2 := by
  have hz_cut : z ∈ closedBall (diskCenter k) (cutoffRadius k) :=
    closedBall_subset_closedBall (punctureRadius_lt_cutoffRadius k).le hz
  have hge := norm_ge_of_mem_closedBall_cutoff hz_cut
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : 3 ≤ ‖z‖ := by linarith
  have hnorm_le : ‖z‖ ≤ (2 : ℝ) ^ (k + 3) := by
    have h1 := norm_le_of_mem_closedBall_cutoff hz_cut
    have h2 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    linarith
  have hexp : Real.exp 1 ≤ ‖z‖ := exp_one_lt_three.le.trans h3
  have hlog_le : Real.log ‖z‖ ≤ ((k + 3 : ℕ) : ℝ) := by
    calc Real.log ‖z‖ ≤ Real.log ((2 : ℝ) ^ (k + 3)) :=
          Real.log_le_log (by linarith) hnorm_le
      _ = ((k + 3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 3)
      _ ≤ ((k + 3 : ℕ) : ℝ) * 1 := by
          gcongr
          rw [← Real.log_exp 1]
          exact Real.log_le_log (by norm_num) two_le_exp_one
      _ = ((k + 3 : ℕ) : ℝ) := mul_one _
  have hC : (0 : ℝ) ≤ weightConst := by norm_num [weightConst]
  simp only [baseWeight, logMaxExp, max_eq_left hexp]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2) hC

private lemma sSup_baseWeight_ball_puncture_le (k : ℕ) :
    sSup (baseWeight '' ball (diskCenter k) (punctureRadius k)) ≤
      weightConst * ((k + 3 : ℕ) : ℝ) ^ 2 := by
  have hp_pos : 0 < punctureRadius k := by dsimp [punctureRadius]; positivity
  refine csSup_le ((nonempty_ball.2 hp_pos).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact baseWeight_le_on_closedBall_puncture (ball_subset_closedBall hz)

private lemma sSup_baseWeight_sphere_puncture_le (k : ℕ) :
    sSup (baseWeight '' sphere (diskCenter k) (punctureRadius k)) ≤
      weightConst * ((k + 3 : ℕ) : ℝ) ^ 2 := by
  have hp_pos : 0 < punctureRadius k := by dsimp [punctureRadius]; positivity
  refine csSup_le ((NormedSpace.sphere_nonempty.2 hp_pos.le).image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact baseWeight_le_on_closedBall_puncture (sphere_subset_closedBall hz)

private lemma puncture_decay_coeff_eq_four (k : ℕ) :
    (1 / 4 : ℝ) * (punctureRadius k) ^ 2 * laplacianLower k = 4 := by
  dsimp only [punctureRadius, laplacianLower, weightConst]
  have hstep : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
  have hne : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
  rw [hstep]
  field_simp [hne]
  ring

private lemma baseWeight_ge_on_closedBall_cutoff {k : ℕ} {z : ℂ}
    (hz : z ∈ closedBall (diskCenter k) (cutoffRadius k)) :
    weightConst * ((k : ℝ) * Real.log 2) ^ 2 ≤ baseWeight z := by
  have hge := norm_ge_of_mem_closedBall_cutoff hz
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : Real.exp 1 ≤ ‖z‖ := by linarith [exp_one_lt_three]
  have h2k : (2 : ℝ) ^ k ≤ ‖z‖ := by
    have hstep : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    linarith
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log ‖z‖ := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2k
  have hC : (0 : ℝ) ≤ weightConst := by norm_num [weightConst]
  have hnn : 0 ≤ (k : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)
  simp only [baseWeight, logMaxExp, max_eq_left h3]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog 2) hC

end WeightAndDisks

/-! ### Step 2: Smooth bump cutoffs, model map, and universal weighted `L²` bound -/

section CutoffsAndModel

attribute [local instance] Classical.propDecidable

private noncomputable def unitBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private noncomputable def cutoffFun (k : ℕ) (w : ℂ) : ℝ :=
  unitBump (((2 : ℝ) ^ (k + 2))⁻¹ • (w - diskCenter k))

private lemma contDiff_cutoffFun (k : ℕ) : ContDiff ℝ ∞ (cutoffFun k) :=
  unitBump.contDiff.comp
    ((contDiff_const_smul (((2 : ℝ) ^ (k + 2))⁻¹)).comp (contDiff_id.sub contDiff_const))

private lemma cutoffFun_nonneg (k : ℕ) (w : ℂ) : 0 ≤ cutoffFun k w :=
  unitBump.nonneg

private lemma cutoffFun_le_one (k : ℕ) (w : ℂ) : cutoffFun k w ≤ 1 :=
  unitBump.le_one

private lemma cutoffFun_eq_one_of_mem_closedBall_puncture {k : ℕ} {w : ℂ}
    (hw : w ∈ closedBall (diskCenter k) (punctureRadius k)) : cutoffFun k w = 1 := by
  refine unitBump.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [mem_closedBall, dist_eq_norm] at hw
  dsimp only [punctureRadius, unitBump] at hw ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  calc ((2 : ℝ) ^ (k + 2))⁻¹ * ‖w - diskCenter k‖
      ≤ ((2 : ℝ) ^ (k + 2))⁻¹ * ((2 : ℝ) ^ (k + 2) / 8) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 1 / 8 := by field_simp [hpos.ne']

private lemma cutoffFun_eq_zero_of_notMem_closedBall_cutoff {k : ℕ} {w : ℂ}
    (hw : w ∉ closedBall (diskCenter k) (cutoffRadius k)) : cutoffFun k w = 0 := by
  refine unitBump.zero_of_le_dist ?_
  rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [mem_closedBall, dist_eq_norm, not_le] at hw
  dsimp only [cutoffRadius, unitBump] at hw ⊢
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  calc (1 / 4 : ℝ) = ((2 : ℝ) ^ (k + 2))⁻¹ * ((2 : ℝ) ^ (k + 2) / 4) := by
        field_simp [hpos.ne']
    _ ≤ ((2 : ℝ) ^ (k + 2))⁻¹ * ‖w - diskCenter k‖ :=
        mul_le_mul_of_nonneg_left hw.le (by positivity)

private lemma cutoffFun_eventuallyEq_zero_of_notMem_closedBall_cutoff {k : ℕ} {w : ℂ}
    (hw : w ∉ closedBall (diskCenter k) (cutoffRadius k)) :
    cutoffFun k =ᶠ[𝓝 w] 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with y hy
  exact cutoffFun_eq_zero_of_notMem_closedBall_cutoff hy

private lemma conjWirtingerDeriv_cutoffFun_eq_zero_of_notMem_closedBall_cutoff {k : ℕ} {w : ℂ}
    (hw : w ∉ closedBall (diskCenter k) (cutoffRadius k)) :
    TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1 = 0 := by
  have hev : (fun z ↦ (cutoffFun k z : ℂ)) =ᶠ[𝓝 w] 0 :=
    (cutoffFun_eventuallyEq_zero_of_notMem_closedBall_cutoff hw).mono fun y hy ↦ by simp [hy]
  rw [hev.conjWirtingerDeriv_eq, Pi.zero_def,
    (differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero, zero_apply]

private lemma conjWirtingerDeriv_cutoffFun_eq_zero_of_mem_ball_puncture {k : ℕ} {w : ℂ}
    (hw : w ∈ ball (diskCenter k) (punctureRadius k)) :
    TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1 = 0 := by
  have hev : (fun z ↦ (cutoffFun k z : ℂ)) =ᶠ[𝓝 w] fun _ ↦ (1 : ℂ) := by
    filter_upwards [closedBall_mem_nhds_of_mem hw] with y hy
    simp [cutoffFun_eq_one_of_mem_closedBall_puncture hy]
  rw [hev.conjWirtingerDeriv_eq,
    (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero, zero_apply]

private noncomputable def unitBumpComplex : ℂ → ℂ :=
  fun y ↦ (unitBump y : ℂ)

private lemma contDiff_unitBumpComplex : ContDiff ℝ ∞ unitBumpComplex :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff

private lemma exists_cutoffGradBound :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (w : ℂ),
      ‖TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1‖ ≤
        A * ((2 : ℝ) ^ (k + 2))⁻¹ := by
  have hcont : Continuous fun y : ℂ ↦ ‖fderiv ℝ unitBumpComplex y‖ :=
    (contDiff_unitBumpComplex.continuous_fderiv (by simp)).norm
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 4)).exists_bound_of_continuousOn
    hcont.continuousOn
  simp only [Real.norm_of_nonneg (norm_nonneg _)] at hA₀
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_right A₀ 1)
  have hA_all : ∀ y : ℂ, ‖fderiv ℝ unitBumpComplex y‖ ≤ A := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : ℂ) (1 / 4)
    · exact (hA₀ y hy).trans (le_max_left A₀ 1)
    · have hev : unitBumpComplex =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with x hx
        have hzero : unitBump x = 0 := unitBump.zero_of_le_dist (by
          rw [Set.mem_compl_iff, mem_closedBall, not_le] at hx
          exact hx.le)
        simp [unitBumpComplex, hzero]
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact hA_pos.le
  refine ⟨A, hA_pos, fun k w ↦ ?_⟩
  let c : ℝ := (2 : ℝ) ^ (k + 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let aff : ℂ → ℂ := fun z ↦ c⁻¹ • (z - diskCenter k)
  have haff : HasFDerivAt aff (c⁻¹ • ContinuousLinearMap.id ℝ ℂ) w :=
    ((hasFDerivAt_id w).sub_const (diskCenter k)).const_smul c⁻¹
  have hcomp : HasFDerivAt (fun z ↦ (cutoffFun k z : ℂ))
      ((fderiv ℝ unitBumpComplex (aff w)).comp (c⁻¹ • ContinuousLinearMap.id ℝ ℂ)) w :=
    ((contDiff_unitBumpComplex.differentiable (by simp) (aff w)).hasFDerivAt).comp w haff
  have hnorm_id : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm_sc : ‖c⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ c⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hnorm_id
  calc ‖TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1‖
      ≤ ‖fderiv ℝ (fun z ↦ (cutoffFun k z : ℂ)) w‖ * ‖(1 : ℂ)‖ :=
        TauCeti.norm_conjWirtingerDeriv_apply_le _ w 1
    _ = ‖(fderiv ℝ unitBumpComplex (aff w)).comp (c⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ := by
        rw [hcomp.fderiv, norm_one, mul_one]
    _ ≤ ‖fderiv ℝ unitBumpComplex (aff w)‖ * ‖c⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ A * c⁻¹ :=
        mul_le_mul (hA_all (aff w)) hnorm_sc (norm_nonneg _) hA_pos.le

private noncomputable def sumCutoffSeries (φ : ℕ → ℂ → ℂ) (J : Set ℕ) (M : ℂ) (w : ℂ) : ℂ :=
  ∑' k : ℕ, if k + 2 ∈ J then M * φ k w else 0

private lemma exists_local_cutoff_bound (w : ℂ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ y ∈ ball w 1, y ∉ closedBall (diskCenter k) (cutoffRadius k) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (‖w‖ + 1)
  refine ⟨K, fun k hk y hy hymem ↦ ?_⟩
  have hy_norm : ‖y‖ < ‖w‖ + 1 := by
    rw [mem_ball, dist_eq_norm] at hy
    have htri : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by
      have h := norm_add_le (y - w) w
      rwa [sub_add_cancel] at h
    linarith
  have hk_lt_pow : (K : ℝ) < (2 : ℝ) ^ (k + 1) := by
    have h1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans_le h2
  have hge := norm_ge_of_mem_closedBall_cutoff hymem
  have hstep : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  linarith

private lemma sumCutoffSeries_eq_sum_range {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ k y, y ∉ closedBall (diskCenter k) (cutoffRadius k) → φ k y = 0)
    {J : Set ℕ} {M : ℂ} {w : ℂ} {K : ℕ}
    (hK : ∀ k ≥ K, ∀ y ∈ ball w 1, y ∉ closedBall (diskCenter k) (cutoffRadius k))
    {y : ℂ} (hy : y ∈ ball w 1) :
    sumCutoffSeries φ J M y = ∑ k ∈ Finset.range K, if k + 2 ∈ J then M * φ k y else 0 := by
  dsimp only [sumCutoffSeries]
  refine tsum_eq_sum fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [hφ k y (hK k hk y hy), mul_zero, ite_self]

private lemma sumCutoffSeries_eq_of_mem_closedBall_cutoff {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ k y, y ∉ closedBall (diskCenter k) (cutoffRadius k) → φ k y = 0)
    {J : Set ℕ} {M : ℂ} {k : ℕ} {w : ℂ}
    (hw : w ∈ closedBall (diskCenter k) (cutoffRadius k)) :
    sumCutoffSeries φ J M w = if k + 2 ∈ J then M * φ k w else 0 := by
  dsimp only [sumCutoffSeries]
  refine tsum_eq_single k fun j hj ↦ ?_
  have hnot : w ∉ closedBall (diskCenter j) (cutoffRadius j) :=
    Set.disjoint_left.1 (pairwise_disjoint_closedBall_cutoff hj.symm) hw
  rw [hφ j w hnot, mul_zero, ite_self]

private lemma sumCutoffSeries_eq_of_forall_notMem_closedBall_cutoff {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ k y, y ∉ closedBall (diskCenter k) (cutoffRadius k) → φ k y = 0)
    {J : Set ℕ} {M : ℂ} {w : ℂ}
    (hw : ∀ k : ℕ, w ∉ closedBall (diskCenter k) (cutoffRadius k)) :
    sumCutoffSeries φ J M w = 0 := by
  dsimp only [sumCutoffSeries]
  have h0 : ∀ k : ℕ, (if k + 2 ∈ J then M * φ k w else 0) = 0 := fun k ↦ by
    rw [hφ k w (hw k), mul_zero, ite_self]
  simp_rw [h0]
  exact tsum_zero

private noncomputable def modelCutoff (J : Set ℕ) (M : ℂ) (w : ℂ) : ℂ :=
  sumCutoffSeries (fun k z ↦ (cutoffFun k z : ℂ)) J M w

private noncomputable def dbarRhs (J : Set ℕ) (M : ℂ) (w : ℂ) : ℂ :=
  sumCutoffSeries (fun k z ↦ TauCeti.conjWirtingerDeriv (fun y ↦ (cutoffFun k y : ℂ)) z 1) J M w

private lemma cutoffFun_coe_eq_zero_of_notMem (k : ℕ) (y : ℂ)
    (hy : y ∉ closedBall (diskCenter k) (cutoffRadius k)) : (cutoffFun k y : ℂ) = 0 := by
  rw [cutoffFun_eq_zero_of_notMem_closedBall_cutoff hy, Complex.ofReal_zero]

private lemma contDiff_modelCutoff (J : Set ℕ) (M : ℂ) : ContDiff ℝ ∞ (modelCutoff J M) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  obtain ⟨K, hK⟩ := exists_local_cutoff_bound w
  have hev : modelCutoff J M =ᶠ[𝓝 w]
      fun y ↦ ∑ k ∈ Finset.range K, if k + 2 ∈ J then M * (cutoffFun k y : ℂ) else 0 := by
    filter_upwards [ball_mem_nhds w zero_lt_one] with y hy using
      sumCutoffSeries_eq_sum_range cutoffFun_coe_eq_zero_of_notMem hK hy
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContDiffAt.sum fun k _ ↦ ?_
  by_cases hk : k + 2 ∈ J
  · simp only [hk, ↓reduceIte]
    exact contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun k)).contDiffAt)
  · simp only [hk, ↓reduceIte]
    exact contDiffAt_const

private lemma contDiff_dbarRhs (J : Set ℕ) (M : ℂ) : ContDiff ℝ ∞ (dbarRhs J M) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  obtain ⟨K, hK⟩ := exists_local_cutoff_bound w
  have hev : dbarRhs J M =ᶠ[𝓝 w] fun y ↦ ∑ k ∈ Finset.range K, if k + 2 ∈ J then
      M * TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) y 1 else 0 := by
    filter_upwards [ball_mem_nhds w zero_lt_one] with y hy using
      sumCutoffSeries_eq_sum_range
        (fun _ _ hz ↦ conjWirtingerDeriv_cutoffFun_eq_zero_of_notMem_closedBall_cutoff hz) hK hy
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContDiffAt.sum fun k _ ↦ ?_
  by_cases hk : k + 2 ∈ J
  · simp only [hk, ↓reduceIte]
    have hsm : ContDiffAt ℝ ∞ (fun z ↦ (cutoffFun k z : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun k)).contDiffAt
    exact contDiffAt_const.mul (hsm.conjWirtingerDeriv_apply (by simp) 1)
  · simp only [hk, ↓reduceIte]
    exact contDiffAt_const

private lemma conjWirtingerDeriv_modelCutoff (J : Set ℕ) (M : ℂ) (w : ℂ) :
    TauCeti.conjWirtingerDeriv (modelCutoff J M) w 1 = dbarRhs J M w := by
  obtain ⟨K, hK⟩ := exists_local_cutoff_bound w
  have hev : modelCutoff J M =ᶠ[𝓝 w]
      fun y ↦ ∑ k ∈ Finset.range K, if k + 2 ∈ J then M * (cutoffFun k y : ℂ) else 0 := by
    filter_upwards [ball_mem_nhds w zero_lt_one] with y hy using
      sumCutoffSeries_eq_sum_range cutoffFun_coe_eq_zero_of_notMem hK hy
  have hdiff : ∀ k ∈ Finset.range K,
      DifferentiableAt ℝ (fun y ↦ if k + 2 ∈ J then M * (cutoffFun k y : ℂ) else 0) w := by
    intro k _
    by_cases hk : k + 2 ∈ J
    · simp only [hk, ↓reduceIte]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun k)).differentiable
        (by simp) w).const_mul M
    · simp only [hk, ↓reduceIte]
      exact differentiableAt_const 0
  dsimp only [dbarRhs]
  rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_fun_sum hdiff, sum_apply,
    sumCutoffSeries_eq_sum_range
      (fun _ _ hz ↦ conjWirtingerDeriv_cutoffFun_eq_zero_of_notMem_closedBall_cutoff hz)
      hK (mem_ball_self zero_lt_one)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k + 2 ∈ J
  · simp only [hk, ↓reduceIte]
    have hsm : (fun y ↦ M * (cutoffFun k y : ℂ)) = M • (fun y ↦ (cutoffFun k y : ℂ)) := rfl
    rw [hsm, TauCeti.conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul]
  · simp only [hk, ↓reduceIte]
    rw [(differentiableAt_const (0 : ℂ)).conjWirtingerDeriv_eq_zero, zero_apply]

private lemma modelCutoff_eq_of_mem_closedBall_cutoff {J : Set ℕ} {M : ℂ} {k : ℕ} {w : ℂ}
    (hw : w ∈ closedBall (diskCenter k) (cutoffRadius k)) :
    modelCutoff J M w = if k + 2 ∈ J then M * (cutoffFun k w : ℂ) else 0 :=
  sumCutoffSeries_eq_of_mem_closedBall_cutoff cutoffFun_coe_eq_zero_of_notMem hw

private lemma dbarRhs_eq_of_mem_closedBall_cutoff {J : Set ℕ} {M : ℂ} {k : ℕ} {w : ℂ}
    (hw : w ∈ closedBall (diskCenter k) (cutoffRadius k)) :
    dbarRhs J M w = if k + 2 ∈ J then
      M * TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1 else 0 :=
  sumCutoffSeries_eq_of_mem_closedBall_cutoff
    (fun _ _ hz ↦ conjWirtingerDeriv_cutoffFun_eq_zero_of_notMem_closedBall_cutoff hz) hw

private lemma modelCutoff_eq_of_forall_notMem_closedBall_cutoff {J : Set ℕ} {M : ℂ} {w : ℂ}
    (hw : ∀ k : ℕ, w ∉ closedBall (diskCenter k) (cutoffRadius k)) :
    modelCutoff J M w = 0 :=
  sumCutoffSeries_eq_of_forall_notMem_closedBall_cutoff cutoffFun_coe_eq_zero_of_notMem hw

private lemma dbarRhs_eq_of_forall_notMem_closedBall_cutoff {J : Set ℕ} {M : ℂ} {w : ℂ}
    (hw : ∀ k : ℕ, w ∉ closedBall (diskCenter k) (cutoffRadius k)) :
    dbarRhs J M w = 0 :=
  sumCutoffSeries_eq_of_forall_notMem_closedBall_cutoff
    (fun _ _ hz ↦ conjWirtingerDeriv_cutoffFun_eq_zero_of_notMem_closedBall_cutoff hz) hw

private lemma modelCutoff_diskCenter {J : Set ℕ} {M : ℂ} (k : ℕ) :
    modelCutoff J M (diskCenter k) = if k + 2 ∈ J then M else 0 := by
  have hp_pos : 0 < punctureRadius k := by dsimp [punctureRadius]; positivity
  have hmem : diskCenter k ∈ closedBall (diskCenter k) (cutoffRadius k) :=
    closedBall_subset_closedBall (punctureRadius_lt_cutoffRadius k).le
      (mem_closedBall_self hp_pos.le)
  rw [modelCutoff_eq_of_mem_closedBall_cutoff hmem,
    cutoffFun_eq_one_of_mem_closedBall_puncture (mem_closedBall_self hp_pos.le),
    Complex.ofReal_one, mul_one]

private lemma measureReal_ball_pos_complex (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball z r) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne

private lemma volume_real_ball_complex (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = r ^ 2 * volume.real (ball (0 : ℂ) 1) := by
  rw [measureReal_def, Measure.addHaar_ball volume z hr, Complex.finrank_real_complex,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r), measureReal_def]

private lemma volume_real_closedBall_complex (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall z r) = r ^ 2 * volume.real (ball (0 : ℂ) 1) := by
  rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
    volume_real_ball_complex z hr]

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_sq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [exp_one_lt_three]
  have hexp_le : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  rw [← Real.log_exp (1 / 2)]
  exact Real.log_le_log (Real.exp_pos _) hexp_le

private lemma summable_exp_decay_majorant :
    Summable fun k : ℕ ↦
      ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2)) := by
  rw [← summable_nat_add_iff 5]
  have hgeom : Summable fun m : ℕ ↦ 16 * (Real.exp (-1)) ^ (m + 5) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by norm_num))).comp_injective (add_left_injective 5)).mul_left 16
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  let k : ℕ := m + 5
  have hk_real : (5 : ℝ) ≤ (k : ℝ) := by dsimp [k]; push_cast; linarith
  have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.exp (k : ℝ) := by
    have h1 : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k : ℝ)) zero_le_two)
  have hk2_pow : ((k + 2 : ℕ) : ℝ) ^ 4 ≤ 16 * Real.exp (4 * (k : ℝ)) := by
    calc ((k + 2 : ℕ) : ℝ) ^ 4 ≤ (2 * Real.exp (k : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hk2_le 4
      _ = 16 * (Real.exp (k : ℝ)) ^ 4 := by ring
      _ = 16 * Real.exp (4 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
  have hquad : 5 * (k : ℝ) ≤ weightConst * ((k : ℝ) * Real.log 2) ^ 2 := by
    have hlog := half_le_log_two
    have hsq_log : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
    have hC : (weightConst : ℝ) = 2048 := rfl
    nlinarith [sq_nonneg (k : ℝ)]
  calc ((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2))
      ≤ (16 * Real.exp (4 * (k : ℝ))) * Real.exp (-(5 * (k : ℝ))) :=
        mul_le_mul hk2_pow (Real.exp_le_exp.2 (neg_le_neg hquad))
          (Real.exp_pos _).le (by positivity)
    _ = 16 * (Real.exp (4 * (k : ℝ)) * Real.exp (-(5 * (k : ℝ)))) := by ring
    _ = 16 * Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_add]
        ring_nf
    _ = 16 * (Real.exp (-1)) ^ k := by
        rw [← Real.exp_nat_mul]
        ring_nf

private lemma integrable_dbarRhs_weighted {u : ℂ → EReal}
    (hu_psh : IsPlurisubharmonicOn u Set.univ)
    (hu_out : ∀ z, (∀ k, z ∉ ball (diskCenter k) (punctureRadius k)) →
      u z = (baseWeight z : EReal))
    {A : ℝ} (hA_pos : 0 < A)
    (hA_grad : ∀ (k : ℕ) (w : ℂ),
      ‖TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1‖ ≤
        A * ((2 : ℝ) ^ (k + 2))⁻¹)
    {J : Set ℕ} {M : ℂ} (hM : ∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2) :
    let V₁ : ℝ := volume.real (ball (0 : ℂ) 1)
    let I_univ : ℝ := ∑' k : ℕ, (A ^ 2 * V₁ / 16) *
      (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2)))
    Integrable (fun z : ℂ ↦ ‖dbarRhs J M z‖ ^ 2 * Real.exp (-(u z).toReal)) volume ∧
      ∫ z : ℂ, ‖dbarRhs J M z‖ ^ 2 * Real.exp (-(u z).toReal) ≤ I_univ := by
  intro V₁ I_univ
  let Φ : ℂ → ℝ := fun z ↦ ‖dbarRhs J M z‖ ^ 2 * Real.exp (-(u z).toReal)
  let B : ℕ → Set ℂ := fun k ↦ closedBall (diskCenter k) (cutoffRadius k)
  let term : ℕ → ℝ := fun k ↦ (A ^ 2 * V₁ / 16) *
    (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2)))
  have hu_usc : UpperSemicontinuous u := fun x y hy ↦ by
    simpa [nhdsWithin_univ] using hu_psh.upperSemicontinuousOn x (mem_univ x) y hy
  have hu_meas : Measurable u :=
    measurable_of_Iio fun a ↦ (hu_usc.isOpen_preimage a).measurableSet
  have hΦ_nonneg : ∀ z : ℂ, 0 ≤ Φ z := fun z ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hΦ_meas : Measurable Φ :=
    ((contDiff_dbarRhs J M).continuous.measurable.norm.pow_const 2).mul
      (Real.continuous_exp.measurable.comp hu_meas.ereal_toReal.neg)
  have hΦ_ind : Φ = (⋃ k : ℕ, B k).indicator Φ := by
    ext z
    by_cases hz : z ∈ ⋃ k : ℕ, B k
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      rw [mem_iUnion, not_exists] at hz
      simp [Φ, dbarRhs_eq_of_forall_notMem_closedBall_cutoff hz]
  have hΦ_le_on_B : ∀ (k : ℕ) (w : ℂ), w ∈ B k → Φ w ≤
      (A * ((2 : ℝ) ^ (k + 2))⁻¹ * ((k + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2)) := by
    intro k w hw
    by_cases hw_in : w ∈ ball (diskCenter k) (punctureRadius k)
    · have h0 : dbarRhs J M w = 0 := by
        rw [dbarRhs_eq_of_mem_closedBall_cutoff hw,
          conjWirtingerDeriv_cutoffFun_eq_zero_of_mem_ball_puncture hw_in]
        simp
      have hΦ0 : Φ w = 0 := by simp [Φ, h0]
      rw [hΦ0]
      positivity
    · have hnot_all : ∀ j : ℕ, w ∉ ball (diskCenter j) (punctureRadius j) := fun j hj ↦ by
        rcases eq_or_ne j k with rfl | hjk
        · exact hw_in hj
        · have hjB : w ∈ B j :=
            ball_subset_closedBall (ball_subset_ball (punctureRadius_lt_cutoffRadius j).le hj)
          exact Set.disjoint_left.1 (pairwise_disjoint_closedBall_cutoff hjk) hjB hw
      have hu_eq : (u w).toReal = baseWeight w := by
        rw [hu_out w hnot_all, EReal.toReal_coe]
      have hdbar_norm : ‖dbarRhs J M w‖ ≤ A * ((2 : ℝ) ^ (k + 2))⁻¹ * ((k + 2 : ℕ) : ℝ) ^ 2 := by
        rw [dbarRhs_eq_of_mem_closedBall_cutoff hw]
        by_cases hkJ : k + 2 ∈ J
        · simp only [hkJ, ↓reduceIte, norm_mul]
          have hM_le : ‖M‖ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := hM (k + 2) hkJ
          calc ‖M‖ * ‖TauCeti.conjWirtingerDeriv (fun z ↦ (cutoffFun k z : ℂ)) w 1‖
              ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * (A * ((2 : ℝ) ^ (k + 2))⁻¹) :=
                mul_le_mul hM_le (hA_grad k w) (norm_nonneg _) (by positivity)
            _ = A * ((2 : ℝ) ^ (k + 2))⁻¹ * ((k + 2 : ℕ) : ℝ) ^ 2 := by ring
        · simp only [hkJ, ↓reduceIte, norm_zero]
          positivity
      dsimp only [Φ]
      rw [hu_eq]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdbar_norm 2)
        (Real.exp_le_exp.2 (neg_le_neg (baseWeight_ge_on_closedBall_cutoff hw)))
        (Real.exp_pos _).le (by positivity)
  have hpiece_le : ∀ k : ℕ,
      ∫⁻ w in B k, ENNReal.ofReal (Φ w) ∂volume ≤ ENNReal.ofReal (term k) := by
    intro k
    let c_k : ℝ := (A * ((2 : ℝ) ^ (k + 2))⁻¹ * ((k + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
      Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2))
    have hc_nn : 0 ≤ c_k := by positivity
    have hvol : volume (B k) = ENNReal.ofReal (V₁ * (cutoffRadius k) ^ 2) := by
      have hcr : 0 ≤ cutoffRadius k := by dsimp [cutoffRadius]; positivity
      have hvr : volume.real (B k) = V₁ * (cutoffRadius k) ^ 2 := by
        rw [volume_real_closedBall_complex (diskCenter k) hcr]; ring
      rw [← hvr, measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
    have hprod : c_k * (V₁ * (cutoffRadius k) ^ 2) = term k := by
      dsimp only [c_k, cutoffRadius, term]
      have hne : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
      field_simp [hne]
      ring
    calc ∫⁻ w in B k, ENNReal.ofReal (Φ w) ∂volume
        ≤ ∫⁻ _ in B k, ENNReal.ofReal c_k ∂volume :=
          setLIntegral_mono' isClosed_closedBall.measurableSet fun w hw ↦
            ENNReal.ofReal_le_ofReal (hΦ_le_on_B k w hw)
      _ = ENNReal.ofReal c_k * volume (B k) := setLIntegral_const (B k) _
      _ = ENNReal.ofReal (c_k * (V₁ * (cutoffRadius k) ^ 2)) := by
          rw [hvol, ← ENNReal.ofReal_mul hc_nn]
      _ = ENNReal.ofReal (term k) := by rw [hprod]
  have hsum_term : Summable term :=
    summable_exp_decay_majorant.mul_left (A ^ 2 * V₁ / 16)
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    dsimp only [term]
    have hV1 : 0 ≤ V₁ := measureReal_nonneg
    positivity
  have hlint_total : ∫⁻ z : ℂ, ENNReal.ofReal (Φ z) ∂volume ≤ ENNReal.ofReal I_univ := by
    calc ∫⁻ z : ℂ, ENNReal.ofReal (Φ z) ∂volume
        = ∫⁻ z : ℂ, (⋃ k : ℕ, B k).indicator (fun w ↦ ENNReal.ofReal (Φ w)) z ∂volume := by
          refine lintegral_congr fun z ↦ ?_
          conv_lhs => rw [hΦ_ind]
          by_cases hz : z ∈ ⋃ k : ℕ, B k
          · simp [hz]
          · simp [hz]
      _ = ∫⁻ z in ⋃ k : ℕ, B k, ENNReal.ofReal (Φ z) ∂volume :=
          lintegral_indicator (MeasurableSet.iUnion fun _ ↦ isClosed_closedBall.measurableSet) _
      _ = ∑' k : ℕ, ∫⁻ z in B k, ENNReal.ofReal (Φ z) ∂volume :=
          lintegral_iUnion (fun _ ↦ isClosed_closedBall.measurableSet)
            pairwise_disjoint_closedBall_cutoff _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (term k) := tsum_le_tsum hpiece_le
      _ = ENNReal.ofReal I_univ := (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_term).symm
  have hΦ_int : Integrable Φ volume := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun z : ℂ ↦ ‖Φ z‖ₑ) = fun z ↦ ENNReal.ofReal (Φ z) from
      funext fun z ↦ Real.eNorm_eq_ofReal (hΦ_nonneg z)]
    exact hlint_total.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hΦ_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hterm_nn),
    ofReal_integral_eq_lintegral_ofReal hΦ_int (ae_of_all _ hΦ_nonneg)]
  exact hlint_total

end CutoffsAndModel

/-! ### Step 3 & Step 4: Area mean-value `L²` inequality and weighted Hörmander bounds -/

section AreaMeanValueAndHormander

private lemma norm_le_add_one_of_mem_closedBall_one {z w : ℂ} (hw : w ∈ closedBall z 1) :
    ‖w‖ ≤ ‖z‖ + 1 := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    have h := norm_add_le (w - z) z
    rwa [sub_add_cancel] at h
  linarith

private lemma integrableOn_norm_sq_ball {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hg : ContinuousOn g (closedBall z₀ r)) :
    IntegrableOn (fun w ↦ ‖g w‖ ^ 2) (ball z₀ r) :=
  (((hg.norm).pow 2).integrableOn_compact (isCompact_closedBall z₀ r)).mono_set
    ball_subset_closedBall

private lemma norm_sq_le_inv_volume_mul_setIntegral_norm_sq {h : ℂ → ℂ} {z₀ : ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hh : DifferentiableOn ℂ h (ball z₀ R)) :
    ‖h z₀‖ ^ 2 ≤ (volume.real (ball z₀ r))⁻¹ * ∫ w in ball z₀ r, ‖h w‖ ^ 2 := by
  have hcb : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball hrR
  have hhar : HarmonicOnNhd h (closedBall z₀ r) := fun w hw ↦
    (hh.analyticAt (isOpen_ball.mem_nhds (hcb hw))).harmonicAt
  have hmean : ∫ w in ball z₀ r, h w = volume.real (ball z₀ r) • h z₀ :=
    hhar.setIntegral_ball_eq
  have hcont : ContinuousOn h (closedBall z₀ r) := hh.continuousOn.mono hcb
  have hint1 : IntegrableOn (fun w ↦ ‖h w‖) (ball z₀ r) :=
    ((hcont.norm).integrableOn_compact (isCompact_closedBall z₀ r)).mono_set ball_subset_closedBall
  have hint2 : IntegrableOn (fun w ↦ ‖h w‖ ^ 2) (ball z₀ r) := integrableOn_norm_sq_ball hcont
  let V : ℝ := volume.real (ball z₀ r)
  let A : ℝ := ∫ w in ball z₀ r, ‖h w‖
  let B : ℝ := ∫ w in ball z₀ r, ‖h w‖ ^ 2
  have hV_pos : 0 < V := measureReal_ball_pos_complex z₀ hr
  have hVA : V * ‖h z₀‖ ≤ A := by
    calc V * ‖h z₀‖ = ‖V • h z₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg hV_pos.le]
      _ = ‖∫ w in ball z₀ r, h w‖ := by rw [hmean]
      _ ≤ ∫ w in ball z₀ r, ‖h w‖ := norm_integral_le_integral_norm _
  have hcs_nonneg : 0 ≤ ∫ w in ball z₀ r, (V * ‖h w‖ - A) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hcs_expand : ∫ w in ball z₀ r, (V * ‖h w‖ - A) ^ 2 = V * (V * B - A ^ 2) := by
    have heq : (fun w : ℂ ↦ (V * ‖h w‖ - A) ^ 2) =
        fun w ↦ V ^ 2 * ‖h w‖ ^ 2 - (2 * V * A * ‖h w‖ - A ^ 2) := by
      ext w; ring
    rw [heq, integral_sub (f := fun w ↦ V ^ 2 * ‖h w‖ ^ 2)
      (g := fun w ↦ 2 * V * A * ‖h w‖ - A ^ 2) (hint2.const_mul (V ^ 2))
      ((hint1.const_mul (2 * V * A)).sub (integrableOn_const measure_ball_lt_top.ne)),
      integral_sub (f := fun w ↦ 2 * V * A * ‖h w‖) (g := fun _ ↦ A ^ 2)
        (hint1.const_mul (2 * V * A)) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
    dsimp only [V, A, B]
    ring
  rw [hcs_expand] at hcs_nonneg
  have hA2_le : A ^ 2 ≤ V * B := by
    have hsub : 0 ≤ V * B - A ^ 2 := nonneg_of_mul_nonneg_right hcs_nonneg hV_pos
    linarith
  have hVA2 : (V * ‖h z₀‖) ^ 2 ≤ V * B :=
    (pow_le_pow_left₀ (mul_nonneg hV_pos.le (norm_nonneg _)) hVA 2).trans hA2_le
  rw [inv_mul_eq_div, le_div_iff₀ hV_pos]
  nlinarith

private lemma setIntegral_norm_sq_ball_le_of_weighted_l2_bound {u : ℂ → EReal}
    (hu_psh : IsPlurisubharmonicOn u Set.univ) (hu_ae : ∀ᵐ w ∂volume, u w ≠ ⊥)
    {h : ℂ → ℂ} {z₀ : ℂ} {r W_poly U_max I_bound : ℝ}
    (hcont : ContinuousOn h (closedBall z₀ r))
    (hW_nn : 0 ≤ W_poly) (hW : ∀ w ∈ closedBall z₀ r, (1 + ‖w‖ ^ 2) ^ 2 ≤ W_poly)
    (hU : ∀ w ∈ closedBall z₀ r, u w ≤ (U_max : EReal))
    (hint : Integrable (fun w : ℂ ↦ ‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal))
      volume)
    (hle : ∫ w : ℂ, ‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤ I_bound) :
    ∫ w in ball z₀ r, ‖h w‖ ^ 2 ≤ W_poly * Real.exp U_max * I_bound := by
  have hint2 : IntegrableOn (fun w ↦ ‖h w‖ ^ 2) (ball z₀ r) := integrableOn_norm_sq_ball hcont
  let K : ℝ := W_poly * Real.exp U_max
  have hK_nn : 0 ≤ K := mul_nonneg hW_nn (Real.exp_pos _).le
  have hae_le : ∀ᵐ w ∂volume.restrict (ball z₀ r),
      ‖h w‖ ^ 2 ≤ K * (‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae hu_ae] with w hw hw_ne
    have hw_cb : w ∈ closedBall z₀ r := ball_subset_closedBall hw
    have hu_coe : ((u w).toReal : EReal) = u w :=
      EReal.coe_toReal (hu_psh.ne_top (mem_univ w)) hw_ne
    have hu_real : (u w).toReal ≤ U_max :=
      EReal.coe_le_coe_iff.1 (hu_coe.symm ▸ hU w hw_cb)
    have hpoly_pos : 0 < (1 + ‖w‖ ^ 2) ^ 2 := by positivity
    have hpoly_le : (1 + ‖w‖ ^ 2) ^ 2 ≤ W_poly := hW w hw_cb
    have hexp_ge : 1 ≤ Real.exp U_max * Real.exp (-(u w).toReal) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖h w‖ ^ 2
        = (1 + ‖w‖ ^ 2) ^ 2 * (‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2) * 1 := by
          field_simp [hpoly_pos.ne']
      _ ≤ W_poly * (‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2) *
            (Real.exp U_max * Real.exp (-(u w).toReal)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hpoly_le (by positivity))
            hexp_ge zero_le_one (by positivity)
      _ = K * (‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) := by
          dsimp only [K]; ring
  calc ∫ w in ball z₀ r, ‖h w‖ ^ 2
      ≤ ∫ w in ball z₀ r, K * (‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) :=
        setIntegral_mono_ae_restrict hint2 (hint.integrableOn.const_mul K) hae_le
    _ = K * ∫ w in ball z₀ r, ‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) :=
        integral_const_mul K _
    _ ≤ K * ∫ w : ℂ, ‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ by positivity)) hK_nn
    _ ≤ K * I_bound := mul_le_mul_of_nonneg_left hle hK_nn

private lemma norm_sq_le_of_weighted_l2_bound {u : ℂ → EReal}
    (hu_psh : IsPlurisubharmonicOn u Set.univ) (hu_ae : ∀ᵐ w ∂volume, u w ≠ ⊥)
    {h : ℂ → ℂ} {z₀ : ℂ} {r R W_poly U_max I_bound : ℝ}
    (hr : 0 < r) (hrR : r < R) (hh : DifferentiableOn ℂ h (ball z₀ R))
    (hW_nn : 0 ≤ W_poly) (hW : ∀ w ∈ closedBall z₀ r, (1 + ‖w‖ ^ 2) ^ 2 ≤ W_poly)
    (hU : ∀ w ∈ closedBall z₀ r, u w ≤ (U_max : EReal))
    (hint : Integrable (fun w : ℂ ↦ ‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal))
      volume)
    (hle : ∫ w : ℂ, ‖h w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤ I_bound) :
    ‖h z₀‖ ^ 2 ≤ (r ^ 2 * volume.real (ball (0 : ℂ) 1))⁻¹ *
      (W_poly * Real.exp U_max * I_bound) := by
  have hint_ball := setIntegral_norm_sq_ball_le_of_weighted_l2_bound hu_psh hu_ae
    (hh.continuousOn.mono (closedBall_subset_ball hrR)) hW_nn hW hU hint hle
  have hvol : volume.real (ball z₀ r) = r ^ 2 * volume.real (ball (0 : ℂ) 1) :=
    volume_real_ball_complex z₀ hr.le
  have hvol_pos : 0 < r ^ 2 * volume.real (ball (0 : ℂ) 1) :=
    mul_pos (sq_pos_of_pos hr) (measureReal_ball_pos_complex 0 zero_lt_one)
  calc ‖h z₀‖ ^ 2
      ≤ (volume.real (ball z₀ r))⁻¹ * ∫ w in ball z₀ r, ‖h w‖ ^ 2 :=
        norm_sq_le_inv_volume_mul_setIntegral_norm_sq hr hrR hh
    _ ≤ (r ^ 2 * volume.real (ball (0 : ℂ) 1))⁻¹ * (W_poly * Real.exp U_max * I_bound) := by
        rw [hvol]
        exact mul_le_mul_of_nonneg_left hint_ball (inv_nonneg.2 hvol_pos.le)

private lemma log_add_two_le_one_add_log_add_one (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 2) ≤ 1 + Real.log (x + 1) := by
  have h1 : x + 2 ≤ Real.exp 1 * (x + 1) := by
    have hexp := two_le_exp_one
    nlinarith
  calc Real.log (x + 2) ≤ Real.log (Real.exp 1 * (x + 1)) := Real.log_le_log (by linarith) h1
    _ = Real.log (Real.exp 1) + Real.log (x + 1) :=
        Real.log_mul (Real.exp_pos 1).ne' (by linarith)
    _ = 1 + Real.log (x + 1) := by rw [Real.log_exp]

private lemma modelCutoff_norm_le_on_ball_one {J : Set ℕ} {M : ℂ}
    (hM : ∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2) {z w : ℂ} (hw : w ∈ ball z 1) :
    ‖modelCutoff J M w‖ ≤ 128 * Real.exp ((Real.log (‖z‖ + 1)) ^ 2) := by
  classical
  set t : ℝ := Real.log (‖z‖ + 1)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith [norm_nonneg z])
  by_cases hmem : ∃ k : ℕ, w ∈ closedBall (diskCenter k) (cutoffRadius k)
  · obtain ⟨k, hk⟩ := hmem
    rw [modelCutoff_eq_of_mem_closedBall_cutoff hk]
    by_cases hkJ : k + 2 ∈ J
    · simp only [hkJ, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (cutoffFun_nonneg k w)]
      have hw_norm : ‖w‖ ≤ ‖z‖ + 1 :=
        norm_le_add_one_of_mem_closedBall_one (ball_subset_closedBall hw)
      have hge := norm_ge_of_mem_closedBall_cutoff hk
      have hpow_le : (2 : ℝ) ^ (k + 2) ≤ (‖w‖ + 1) ^ 4 := by
        have hstep : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        have h1 : (2 : ℝ) ^ (k + 1) ≤ ‖w‖ + 1 := by linarith
        have h2 : k + 2 ≤ 4 * (k + 1) := by omega
        calc (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (4 * (k + 1)) :=
              pow_le_pow_right₀ (by norm_num) h2
          _ = ((2 : ℝ) ^ (k + 1)) ^ 4 := by rw [mul_comm 4 (k + 1), pow_mul]
          _ ≤ (‖w‖ + 1) ^ 4 := pow_le_pow_left₀ hpos.le h1 4
      have hk2_le : ((k + 2 : ℕ) : ℝ) ≤ 8 * (1 + t) := by
        have hlog1 : ((k + 2 : ℕ) : ℝ) * Real.log 2 ≤ 4 * Real.log (‖w‖ + 1) := by
          have h := Real.log_le_log (by positivity) hpow_le
          simpa [Real.log_pow] using h
        have hlog2 : Real.log (‖w‖ + 1) ≤ 1 + t :=
          (Real.log_le_log (by linarith [norm_nonneg w]) (by linarith)).trans
            (log_add_two_le_one_add_log_add_one ‖z‖ (norm_nonneg z))
        have hhalf := half_le_log_two
        have hk_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc ‖M‖ * cutoffFun k w
          ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * 1 :=
            mul_le_mul (hM (k + 2) hkJ) (cutoffFun_le_one k w) (cutoffFun_nonneg k w)
              (by positivity)
        _ ≤ (8 * (1 + t)) ^ 2 := by
            rw [mul_one]
            exact pow_le_pow_left₀ (by positivity) hk2_le 2
        _ ≤ 128 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
        _ ≤ 128 * Real.exp (t ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t ^ 2)]) (by norm_num)
    · simp only [hkJ, ↓reduceIte, norm_zero]
      positivity
  · push Not at hmem
    rw [modelCutoff_eq_of_forall_notMem_closedBall_cutoff hmem, norm_zero]
    positivity

private lemma puncture_weight_le_on_closedBall_one {u : ℂ → EReal}
    (hu_out : ∀ z, (∀ k, z ∉ ball (diskCenter k) (punctureRadius k)) →
      u z = (baseWeight z : EReal))
    (hu_le_sph : ∀ k, ∀ z ∈ ball (diskCenter k) (punctureRadius k),
      u z ≤ ((sSup (baseWeight '' sphere (diskCenter k) (punctureRadius k)) : ℝ) : EReal))
    {z w : ℂ} (hw : w ∈ closedBall z 1) :
    u w ≤ ((32 * weightConst * (1 + (Real.log (‖z‖ + 1)) ^ 2) : ℝ) : EReal) := by
  set t : ℝ := Real.log (‖z‖ + 1)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith [norm_nonneg z])
  have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := norm_le_add_one_of_mem_closedBall_one hw
  have hC : (0 : ℝ) ≤ weightConst := by norm_num [weightConst]
  by_cases hball : ∃ k : ℕ, w ∈ ball (diskCenter k) (punctureRadius k)
  · obtain ⟨k, hk⟩ := hball
    have hk_cut : w ∈ closedBall (diskCenter k) (cutoffRadius k) :=
      ball_subset_closedBall (ball_subset_ball (punctureRadius_lt_cutoffRadius k).le hk)
    have hge := norm_ge_of_mem_closedBall_cutoff hk_cut
    have hpow_le : (2 : ℝ) ^ (k + 3) ≤ (Real.exp 1) ^ 2 * (‖z‖ + 1) := by
      have hstep : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
      have hexp2 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith [two_le_exp_one]
      have hz1 : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
      nlinarith
    have hk3_le : ((k + 3 : ℕ) : ℝ) ≤ 2 * (2 + t) := by
      have hlog1 : ((k + 3 : ℕ) : ℝ) * Real.log 2 ≤ 2 + t := by
        calc ((k + 3 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 3)) :=
              (Real.log_pow 2 (k + 3)).symm
          _ ≤ Real.log ((Real.exp 1) ^ 2 * (‖z‖ + 1)) :=
              Real.log_le_log (by positivity) hpow_le
          _ = Real.log ((Real.exp 1) ^ 2) + Real.log (‖z‖ + 1) :=
              Real.log_mul (by positivity) (by linarith [norm_nonneg z])
          _ = 2 + t := by rw [Real.log_pow, Real.log_exp]; norm_num [t]
      have hhalf := half_le_log_two
      have hk_nn : (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine (hu_le_sph k w hk).trans
      (EReal.coe_le_coe_iff.2 ((sSup_baseWeight_sphere_puncture_le k).trans ?_))
    have hsq : ((k + 3 : ℕ) : ℝ) ^ 2 ≤ (2 * (2 + t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk3_le 2
    dsimp only [weightConst]
    nlinarith
  · push Not at hball
    rw [hu_out w hball, EReal.coe_le_coe_iff]
    have hmax_le : max ‖w‖ (Real.exp 1) ≤ Real.exp 1 * (‖z‖ + 1) := by
      refine max_le ?_ ?_
      · have hexp := two_le_exp_one
        nlinarith [norm_nonneg z]
      · exact le_mul_of_one_le_right (Real.exp_pos 1).le (by linarith [norm_nonneg z])
    have hlog_le : logMaxExp w ≤ 1 + t := by
      calc logMaxExp w ≤ Real.log (Real.exp 1 * (‖z‖ + 1)) :=
            Real.log_le_log ((Real.exp_pos 1).trans_le (le_max_right _ _)) hmax_le
        _ = 1 + t := by
            rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith [norm_nonneg z]), Real.log_exp]
    have hsq : (logMaxExp w) ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ (nonneg_logMaxExp w) hlog_le 2
    dsimp only [baseWeight, weightConst]
    nlinarith

private lemma alpha_eq_zero_at_diskCenter {u : ℂ → EReal}
    (hu_psh : IsPlurisubharmonicOn u Set.univ) (hu_ae : ∀ᵐ w ∂volume, u w ≠ ⊥)
    (hu_le_decay : ∀ k, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closedBall (diskCenter k) (δ * punctureRadius k),
      u z ≤ ((sSup (baseWeight '' ball (diskCenter k) (punctureRadius k)) -
        (1 / 4 : ℝ) * (punctureRadius k) ^ 2 * laplacianLower k * Real.log (1 / δ) : ℝ) : EReal))
    {α : ℂ → ℂ} {I_bound : ℝ}
    (hint : Integrable (fun w : ℂ ↦ ‖α w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal))
      volume)
    (hle : ∫ w : ℂ, ‖α w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤ I_bound)
    (k : ℕ) (hα_holo : DifferentiableOn ℂ α (ball (diskCenter k) (punctureRadius k))) :
    α (diskCenter k) = 0 := by
  have hp_pos : 0 < punctureRadius k := by dsimp [punctureRadius]; positivity
  let V₁ : ℝ := volume.real (ball (0 : ℂ) 1)
  have hV1_pos : 0 < V₁ := measureReal_ball_pos_complex 0 zero_lt_one
  let W_k : ℝ := (1 + ((2 : ℝ) ^ (k + 3)) ^ 2) ^ 2
  let U_k : ℝ := weightConst * ((k + 3 : ℕ) : ℝ) ^ 2
  let K_k : ℝ := ((punctureRadius k) ^ 2 * V₁)⁻¹ * (W_k * Real.exp U_k * I_bound)
  have hδ_bound : ∀ δ ∈ Ioo (0 : ℝ) 1, ‖α (diskCenter k)‖ ^ 2 ≤ K_k * δ ^ 2 := by
    intro δ hδ
    have hr_pos : 0 < δ * punctureRadius k := mul_pos hδ.1 hp_pos
    have hr_lt : δ * punctureRadius k < punctureRadius k := mul_lt_of_lt_one_left hp_pos hδ.2
    have hW_ball : ∀ w ∈ closedBall (diskCenter k) (δ * punctureRadius k),
        (1 + ‖w‖ ^ 2) ^ 2 ≤ W_k := by
      intro w hw
      have hw_cut : w ∈ closedBall (diskCenter k) (cutoffRadius k) :=
        closedBall_subset_closedBall (hr_lt.le.trans (punctureRadius_lt_cutoffRadius k).le) hw
      have hnorm : ‖w‖ ≤ (2 : ℝ) ^ (k + 3) := by
        have h1 := norm_le_of_mem_closedBall_cutoff hw_cut
        have h2 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
        linarith
      dsimp only [W_k]
      gcongr
    have hU_ball : ∀ w ∈ closedBall (diskCenter k) (δ * punctureRadius k),
        u w ≤ ((U_k + 4 * Real.log δ : ℝ) : EReal) := by
      intro w hw
      have h1 := hu_le_decay k δ hδ w hw
      have h2 : sSup (baseWeight '' ball (diskCenter k) (punctureRadius k)) -
          (1 / 4 : ℝ) * (punctureRadius k) ^ 2 * laplacianLower k * Real.log (1 / δ) ≤
          U_k + 4 * Real.log δ := by
        rw [puncture_decay_coeff_eq_four k, one_div, Real.log_inv]
        linarith [sSup_baseWeight_ball_puncture_le k]
      exact h1.trans (EReal.coe_le_coe_iff.2 h2)
    have hmain := norm_sq_le_of_weighted_l2_bound hu_psh hu_ae hr_pos hr_lt hα_holo
      (by dsimp [W_k]; positivity) hW_ball hU_ball hint hle
    have hexp_δ : Real.exp (U_k + 4 * Real.log δ) = Real.exp U_k * δ ^ 4 := by
      rw [Real.exp_add, show (4 : ℝ) * Real.log δ = (4 : ℕ) * Real.log δ by norm_num,
        Real.exp_nat_mul, Real.exp_log hδ.1]
    rw [hexp_δ] at hmain
    refine hmain.trans_eq ?_
    dsimp only [K_k, V₁]
    have hδ_ne : δ ≠ 0 := hδ.1.ne'
    have hp_ne : punctureRadius k ≠ 0 := hp_pos.ne'
    have hV_ne : volume.real (ball (0 : ℂ) 1) ≠ 0 := hV1_pos.ne'
    field_simp [hδ_ne, hp_ne, hV_ne]
  have htend : Tendsto (fun δ : ℝ ↦ K_k * δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun δ : ℝ ↦ K_k * δ ^ 2) (𝓝 (0 : ℝ)) (𝓝 (K_k * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.mul ((continuous_id.pow 2).tendsto (0 : ℝ))
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hev_le : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ‖α (diskCenter k)‖ ^ 2 ≤ K_k * δ ^ 2 :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun δ hδ ↦ hδ_bound δ hδ
  have hsq_zero : ‖α (diskCenter k)‖ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hev_le
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg (α (diskCenter k))])

private lemma entire_sub_alpha_norm_le {u : ℂ → EReal}
    (hu_psh : IsPlurisubharmonicOn u Set.univ) (hu_ae : ∀ᵐ w ∂volume, u w ≠ ⊥)
    (hu_out : ∀ z, (∀ k, z ∉ ball (diskCenter k) (punctureRadius k)) →
      u z = (baseWeight z : EReal))
    (hu_le_sph : ∀ k, ∀ z ∈ ball (diskCenter k) (punctureRadius k),
      u z ≤ ((sSup (baseWeight '' sphere (diskCenter k) (punctureRadius k)) : ℝ) : EReal))
    {J : Set ℕ} {M : ℂ} (hM : ∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2)
    {α : ℂ → ℂ} (hα_cont : Continuous α) {I_bound : ℝ}
    (hint : Integrable (fun w : ℂ ↦ ‖α w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal))
      volume)
    (hle : ∫ w : ℂ, ‖α w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤ I_bound)
    (hf_diff : Differentiable ℂ (fun z ↦ modelCutoff J M z - α z)) (z : ℂ) :
    let V₁ : ℝ := volume.real (ball (0 : ℂ) 1)
    let K_sq : ℝ := 2 * V₁⁻¹ * (V₁ * 128 ^ 2 + 4 * Real.exp (4 + 32 * weightConst) * I_bound)
    let E_sq : ℝ := 2 + 32 * weightConst
    ‖modelCutoff J M z - α z‖ ≤
      Real.sqrt K_sq * Real.exp ((E_sq / 2) * (Real.log (‖z‖ + 1)) ^ 2) := by
  intro V₁ K_sq E_sq
  have hV1_pos : 0 < V₁ := measureReal_ball_pos_complex 0 zero_lt_one
  have hI_nn : 0 ≤ I_bound :=
    (integral_nonneg fun _ ↦ by positivity).trans hle
  have hK_nn : 0 ≤ K_sq := by dsimp only [K_sq]; positivity
  set t : ℝ := Real.log (‖z‖ + 1)
  have ht_nn : 0 ≤ t := Real.log_nonneg (by linarith [norm_nonneg z])
  let f : ℂ → ℂ := fun w ↦ modelCutoff J M w - α w
  have hmv := norm_sq_le_inv_volume_mul_setIntegral_norm_sq (z₀ := z) (r := 1) (R := 2)
    zero_lt_one one_lt_two hf_diff.differentiableOn
  rw [volume_real_ball_complex z zero_le_one, one_pow, one_mul] at hmv
  have hW_ball : ∀ w ∈ closedBall z 1,
      (1 + ‖w‖ ^ 2) ^ 2 ≤ 4 * Real.exp 4 * Real.exp (t ^ 2) := by
    intro w hw
    have hw_norm := norm_le_add_one_of_mem_closedBall_one hw
    have hpoly1 : 1 + ‖w‖ ^ 2 ≤ 2 * (‖z‖ + 1) ^ 2 := by
      have hsq : ‖w‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
      nlinarith [norm_nonneg z]
    have hpoly2 : (1 + ‖w‖ ^ 2) ^ 2 ≤ 4 * (‖z‖ + 1) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hpoly1 2).trans_eq (by ring)
    have hz4 : (‖z‖ + 1) ^ 4 ≤ Real.exp 4 * Real.exp (t ^ 2) := by
      have hz_pos : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
      have hlog : Real.log ((‖z‖ + 1) ^ 4) ≤ 4 + t ^ 2 := by
        rw [Real.log_pow]
        push_cast
        have h4t : 4 * Real.log (‖z‖ + 1) ≤ 4 + t ^ 2 := by
          change 4 * t ≤ 4 + t ^ 2
          nlinarith [sq_nonneg (t - 2)]
        linarith
      calc (‖z‖ + 1) ^ 4 = Real.exp (Real.log ((‖z‖ + 1) ^ 4)) :=
            (Real.exp_log (pow_pos hz_pos 4)).symm
        _ ≤ Real.exp (4 + t ^ 2) := Real.exp_le_exp.2 hlog
        _ = Real.exp 4 * Real.exp (t ^ 2) := Real.exp_add 4 (t ^ 2)
    calc (1 + ‖w‖ ^ 2) ^ 2 ≤ 4 * (‖z‖ + 1) ^ 4 := hpoly2
      _ ≤ 4 * (Real.exp 4 * Real.exp (t ^ 2)) := mul_le_mul_of_nonneg_left hz4 (by norm_num)
      _ = 4 * Real.exp 4 * Real.exp (t ^ 2) := by ring
  have hα_int_ball : (∫ w in ball z 1, ‖α w‖ ^ 2) ≤
      4 * Real.exp 4 * Real.exp (t ^ 2) *
        Real.exp (32 * weightConst * (1 + t ^ 2)) * I_bound :=
    setIntegral_norm_sq_ball_le_of_weighted_l2_bound hu_psh hu_ae
      hα_cont.continuousOn (by positivity) hW_ball
      (fun w hw ↦ puncture_weight_le_on_closedBall_one hu_out hu_le_sph hw) hint hle
  have hint_m : IntegrableOn (fun w : ℂ ↦ ‖modelCutoff J M w‖ ^ 2) (ball z 1) :=
    integrableOn_norm_sq_ball (contDiff_modelCutoff J M).continuous.continuousOn
  have hint_a : IntegrableOn (fun w : ℂ ↦ ‖α w‖ ^ 2) (ball z 1) :=
    integrableOn_norm_sq_ball hα_cont.continuousOn
  have hint_f : IntegrableOn (fun w : ℂ ↦ ‖f w‖ ^ 2) (ball z 1) :=
    integrableOn_norm_sq_ball hf_diff.continuous.continuousOn
  have hmod_ball1 : (∫ w in ball z 1, ‖modelCutoff J M w‖ ^ 2) ≤
      V₁ * (128 * Real.exp (t ^ 2)) ^ 2 := by
    calc (∫ w in ball z 1, ‖modelCutoff J M w‖ ^ 2)
        ≤ ∫ _ in ball z 1, (128 * Real.exp (t ^ 2)) ^ 2 :=
          setIntegral_mono_on hint_m (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun w hw ↦
              pow_le_pow_left₀ (norm_nonneg _) (modelCutoff_norm_le_on_ball_one hM hw) 2
      _ = V₁ * (128 * Real.exp (t ^ 2)) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, volume_real_ball_complex z zero_le_one,
            one_pow, one_mul]
  have hf_int_ball : (∫ w in ball z 1, ‖f w‖ ^ 2) ≤
      2 * ((∫ w in ball z 1, ‖modelCutoff J M w‖ ^ 2) + (∫ w in ball z 1, ‖α w‖ ^ 2)) := by
    calc (∫ w in ball z 1, ‖f w‖ ^ 2)
        ≤ ∫ w in ball z 1, (2 * ‖modelCutoff J M w‖ ^ 2 + 2 * ‖α w‖ ^ 2) := by
          refine setIntegral_mono_on hint_f
            ((hint_m.const_mul 2).add (hint_a.const_mul 2)) measurableSet_ball fun w _ ↦ ?_
          have htri : ‖f w‖ ≤ ‖modelCutoff J M w‖ + ‖α w‖ := norm_sub_le _ _
          have hsq : ‖f w‖ ^ 2 ≤ (‖modelCutoff J M w‖ + ‖α w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖modelCutoff J M w‖ - ‖α w‖)]
      _ = 2 * ((∫ w in ball z 1, ‖modelCutoff J M w‖ ^ 2) + (∫ w in ball z 1, ‖α w‖ ^ 2)) := by
          rw [integral_add (hint_m.const_mul 2) (hint_a.const_mul 2),
            integral_const_mul, integral_const_mul, ← mul_add]
  have hexp_comb :
      V₁ * (128 * Real.exp (t ^ 2)) ^ 2 +
        4 * Real.exp 4 * Real.exp (t ^ 2) *
          Real.exp (32 * weightConst * (1 + t ^ 2)) * I_bound ≤
      (V₁ * 128 ^ 2 + 4 * Real.exp (4 + 32 * weightConst) * I_bound) *
        Real.exp (E_sq * t ^ 2) := by
    have h1 : V₁ * (128 * Real.exp (t ^ 2)) ^ 2 ≤ (V₁ * 128 ^ 2) * Real.exp (E_sq * t ^ 2) := by
      have hexp_sq : (Real.exp (t ^ 2)) ^ 2 = Real.exp (2 * t ^ 2) := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp_mono : Real.exp (2 * t ^ 2) ≤ Real.exp (E_sq * t ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        dsimp only [E_sq, weightConst]
        nlinarith [sq_nonneg t]
      calc V₁ * (128 * Real.exp (t ^ 2)) ^ 2
          = (V₁ * 128 ^ 2) * Real.exp (2 * t ^ 2) := by rw [← hexp_sq]; ring
        _ ≤ (V₁ * 128 ^ 2) * Real.exp (E_sq * t ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_mono (by positivity)
    have h2 : 4 * Real.exp 4 * Real.exp (t ^ 2) *
        Real.exp (32 * weightConst * (1 + t ^ 2)) * I_bound ≤
        (4 * Real.exp (4 + 32 * weightConst) * I_bound) * Real.exp (E_sq * t ^ 2) := by
      have hadd : 4 + (t ^ 2 + 32 * weightConst * (1 + t ^ 2)) ≤
          (4 + 32 * weightConst) + E_sq * t ^ 2 := by
        dsimp only [E_sq, weightConst]
        nlinarith [sq_nonneg t]
      calc 4 * Real.exp 4 * Real.exp (t ^ 2) *
            Real.exp (32 * weightConst * (1 + t ^ 2)) * I_bound
          = 4 * (Real.exp 4 * (Real.exp (t ^ 2) *
              Real.exp (32 * weightConst * (1 + t ^ 2)))) * I_bound := by ring
        _ = 4 * Real.exp (4 + (t ^ 2 + 32 * weightConst * (1 + t ^ 2))) * I_bound := by
              rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ 4 * Real.exp ((4 + 32 * weightConst) + E_sq * t ^ 2) * I_bound := by gcongr
        _ = (4 * Real.exp (4 + 32 * weightConst) * I_bound) * Real.exp (E_sq * t ^ 2) := by
              rw [Real.exp_add]; ring
    linarith
  have hsq_final : ‖f z‖ ^ 2 ≤ K_sq * Real.exp (E_sq * t ^ 2) := by
    calc ‖f z‖ ^ 2 ≤ V₁⁻¹ * (∫ w in ball z 1, ‖f w‖ ^ 2) := hmv
      _ ≤ V₁⁻¹ * (2 * ((∫ w in ball z 1, ‖modelCutoff J M w‖ ^ 2) +
            (∫ w in ball z 1, ‖α w‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hf_int_ball (inv_nonneg.2 hV1_pos.le)
      _ ≤ V₁⁻¹ * (2 * ((V₁ * 128 ^ 2 + 4 * Real.exp (4 + 32 * weightConst) * I_bound) *
            Real.exp (E_sq * t ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((add_le_add hmod_ball1 hα_int_ball).trans hexp_comb)
              zero_le_two) (inv_nonneg.2 hV1_pos.le)
      _ = K_sq * Real.exp (E_sq * t ^ 2) := by dsimp only [K_sq]; ring
  have h1 := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hK_nn, ← Real.exp_half,
    show E_sq * t ^ 2 / 2 = (E_sq / 2) * t ^ 2 by ring] at h1
  exact h1

end AreaMeanValueAndHormander

/-! ### Step 4: Main dispatcher theorems -/

section MainDispatcher

attribute [local instance] Classical.propDecidable

/-- **Dispatcher Existence Lemma.** There exists a uniform constant
`C > 1` such that for every subset `J ⊆ {n : ℕ | 2 ≤ n}` (finite, infinite, or empty) and every
`M : ℂ` with `∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2`, there is an entire function `f : ℂ → ℂ` satisfying
`maxModulus f r ≤ C * Real.exp (C * (Real.log (r + 1)) ^ 2)` for all `r : ℝ` and
`f ((2 : ℂ) ^ n) = if n ∈ J then M else 0` for all `n ≥ 2`. -/
theorem exists_dispatcher_function :
    ∃ C : ℝ, 1 < C ∧
      ∀ (J : Set ℕ), (∀ n ∈ J, 2 ≤ n) →
        ∀ M : ℂ, (∀ n ∈ J, ‖M‖ ≤ (n : ℝ) ^ 2) →
          ∃ f : ℂ → ℂ,
            Differentiable ℂ f ∧
            (∀ r : ℝ, maxModulus f r ≤ C * Real.exp (C * (Real.log (r + 1)) ^ 2)) ∧
            (∀ n : ℕ, 2 ≤ n → f ((2 : ℂ) ^ n) = if n ∈ J then M else 0) := by
  have hu0_c2 : ∀ k : ℕ, ContDiffOn ℝ 2 baseWeight (ball (diskCenter k) (punctureRadius k)) := by
    intro k w hw
    have h3 := three_lt_norm_of_mem_ball_cutoff
      (ball_subset_ball (punctureRadius_lt_cutoffRadius k).le hw)
    exact (laplacian_baseWeight_of_three_lt_norm h3).1.contDiffWithinAt
  obtain ⟨u, hu_psh, hu_out, -, hu_not_bot, hu_le_sph, hu_le_decay⟩ :=
    Complex.exists_isPlurisubharmonicOn_puncture_nat
      continuous_baseWeight isPlurisubharmonicOn_baseWeight
      (c := diskCenter) (r := punctureRadius) (m := laplacianLower)
      (fun k ↦ by dsimp [punctureRadius]; positivity)
      pairwise_disjoint_ball_puncture
      hu0_c2
      (fun k ↦ by dsimp [laplacianLower, weightConst]; positivity)
      (fun _ _ hz ↦ laplacianLower_le_laplacian_baseWeight hz)
  have hu_ae : ∀ᵐ w ∂volume, u w ≠ ⊥ := by
    rw [ae_iff]
    refine measure_mono_null (fun w hw ↦ ?_) ((Set.countable_range diskCenter).measure_zero volume)
    by_contra hnot
    rw [mem_range, not_exists] at hnot
    exact hw (hu_not_bot w fun k hk ↦ hnot k hk.symm)
  obtain ⟨A, hA_pos, hA_grad⟩ := exists_cutoffGradBound
  let V₁ : ℝ := volume.real (ball (0 : ℂ) 1)
  have hV1_pos : 0 < V₁ := measureReal_ball_pos_complex 0 zero_lt_one
  let I_univ : ℝ := ∑' k : ℕ, (A ^ 2 * V₁ / 16) *
    (((k + 2 : ℕ) : ℝ) ^ 4 * Real.exp (-(weightConst * ((k : ℝ) * Real.log 2) ^ 2)))
  let K_sq : ℝ := 2 * V₁⁻¹ * (V₁ * 128 ^ 2 + 4 * Real.exp (4 + 32 * weightConst) * (2⁻¹ * I_univ))
  let E_sq : ℝ := 2 + 32 * weightConst
  let C : ℝ := max (Real.sqrt K_sq) (max (E_sq / 2) 2)
  have hC_gt_one : 1 < C := by
    have h2 : (2 : ℝ) ≤ C := (le_max_right _ 2).trans (le_max_right _ _)
    linarith
  have hC_pos : 0 < C := zero_lt_one.trans hC_gt_one
  refine ⟨C, hC_gt_one, fun J _ M hM ↦ ?_⟩
  obtain ⟨hint_g, hle_g⟩ := integrable_dbarRhs_weighted hu_psh hu_out hA_pos hA_grad hM
  obtain ⟨α, hα_sm, hα_dbar, hα_int, hα_le⟩ :=
    Complex.exists_contDiff_hormander_l2_subharmonic hu_psh ⟨0, hu_not_bot 0 fun k hk ↦ by
      have hnorm0 : ‖(0 : ℂ)‖ = ‖diskCenter k‖ := congrArg norm hk
      rw [norm_zero, norm_diskCenter] at hnorm0
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (k + 2) by positivity]⟩
      (contDiff_dbarRhs J M) hint_g
  have hα_bound : ∫ z : ℂ, ‖α z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤
      2⁻¹ * I_univ :=
    hα_le.trans (mul_le_mul_of_nonneg_left hle_g (by norm_num))
  let f : ℂ → ℂ := fun z ↦ modelCutoff J M z - α z
  have hf_sm : ContDiff ℝ ∞ f := (contDiff_modelCutoff J M).sub hα_sm
  have hf_diff : Differentiable ℂ f := fun z ↦ by
    refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      ((hf_sm.differentiable (by simp)) z)).2 ?_
    change TauCeti.conjWirtingerDeriv (modelCutoff J M - α) z 1 = 0
    rw [TauCeti.conjWirtingerDeriv_sub
      (((contDiff_modelCutoff J M).differentiable (by simp)) z)
      ((hα_sm.differentiable (by simp)) z),
      sub_apply, conjWirtingerDeriv_modelCutoff, hα_dbar, sub_self]
  have hα_center_zero : ∀ k : ℕ, α (diskCenter k) = 0 := fun k ↦
    alpha_eq_zero_at_diskCenter hu_psh hu_ae hu_le_decay hα_int hα_bound k fun w hw ↦ by
      refine ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
        ((hα_sm.differentiable (by simp)) w)).2 ?_).differentiableWithinAt
      have hw_cut : w ∈ closedBall (diskCenter k) (cutoffRadius k) :=
        ball_subset_closedBall (ball_subset_ball (punctureRadius_lt_cutoffRadius k).le hw)
      rw [hα_dbar, dbarRhs_eq_of_mem_closedBall_cutoff hw_cut,
        conjWirtingerDeriv_cutoffFun_eq_zero_of_mem_ball_puncture hw]
      simp
  refine ⟨f, hf_diff, fun r ↦ ?_, fun n hn ↦ ?_⟩
  · rcases lt_or_ge r 0 with hr | hr
    · rw [maxModulus_def, Metric.closedBall_eq_empty.2 hr, Set.image_empty, Real.sSup_empty]
      positivity
    · refine maxModulus_le_of_forall_norm_le (by positivity) fun z hz ↦ ?_
      rw [mem_closedBall_zero_iff] at hz
      have hlog : 0 ≤ Real.log (‖z‖ + 1) ∧ Real.log (‖z‖ + 1) ≤ Real.log (r + 1) :=
        ⟨Real.log_nonneg (by linarith [norm_nonneg z]),
          Real.log_le_log (by linarith [norm_nonneg z]) (by linarith)⟩
      have hpt : ‖f z‖ ≤ C * Real.exp (C * (Real.log (‖z‖ + 1)) ^ 2) :=
        (entire_sub_alpha_norm_le hu_psh hu_ae hu_out hu_le_sph hM hα_sm.continuous
          hα_int hα_bound hf_diff z).trans
          (mul_le_mul (le_max_left (Real.sqrt K_sq) _)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
              ((le_max_left (E_sq / 2) 2).trans (le_max_right (Real.sqrt K_sq) _)) (sq_nonneg _)))
            (Real.exp_pos _).le hC_pos.le)
      exact hpt.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hlog.1 hlog.2 2) hC_pos.le)) hC_pos.le)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    change f (diskCenter k) = if k + 2 ∈ J then M else 0
    dsimp only [f]
    rw [modelCutoff_diskCenter, hα_center_zero, sub_zero]

/-- **Dispatcher Existence Lemma (nonempty `J` with `sInf J` bound).** Specialization of
`Papers.arxiv_2503_20034.exists_dispatcher_function` for nonempty `J ⊆ {n : ℕ | 2 ≤ n}` under the
explicit minimum bound `‖M‖ ≤ ((sInf J : ℕ) : ℝ) ^ 2`. -/
theorem exists_dispatcher_function_nonempty :
    ∃ C : ℝ, 1 < C ∧
      ∀ (J : Set ℕ), J.Nonempty → (∀ n ∈ J, 2 ≤ n) →
        ∀ M : ℂ, ‖M‖ ≤ ((sInf J : ℕ) : ℝ) ^ 2 →
          ∃ f : ℂ → ℂ,
            Differentiable ℂ f ∧
            (∀ r : ℝ, maxModulus f r ≤ C * Real.exp (C * (Real.log (r + 1)) ^ 2)) ∧
            (∀ n : ℕ, 2 ≤ n → f ((2 : ℂ) ^ n) = if n ∈ J then M else 0) := by
  obtain ⟨C, hC, hdisp⟩ := exists_dispatcher_function
  refine ⟨C, hC, fun J _ hJ2 M hM ↦ hdisp J hJ2 M fun n hn ↦ hM.trans ?_⟩
  have hle : ((sInf J : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.sInf_le hn)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2

/-- **Singleton Dispatcher Existence.** Uniform family of entire functions `D_m : ℂ → ℂ` (`2 ≤ m`)
interpolating `D_m (2 ^ m) = m ^ 2` and `D_m (2 ^ n) = 0` for `n ≥ 2`, `n ≠ m`, with uniform
growth constant `C_D > 0` independent of `m`. -/
theorem exists_singleton_dispatcher :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ m : ℕ, 2 ≤ m → ∃ D_m : ℂ → ℂ,
      Differentiable ℂ D_m ∧
      (∀ w : ℂ, ‖D_m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2)) ∧
      (∀ n : ℕ, 2 ≤ n → D_m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0) := by
  obtain ⟨C, hC1, hdisp⟩ := exists_dispatcher_function
  refine ⟨C, zero_lt_one.trans hC1, fun m hm ↦ ?_⟩
  obtain ⟨f, hf_diff, hf_max, hf_val⟩ := hdisp {m} (by simpa using hm) ((m : ℂ) ^ 2) (by simp)
  refine ⟨f, hf_diff, fun w ↦ ?_, fun n hn ↦ by simpa [mem_singleton_iff] using hf_val n hn⟩
  exact (norm_le_maxModulus hf_diff.continuous
    (show w ∈ closedBall (0 : ℂ) ‖w‖ by simp)).trans (hf_max ‖w‖)

end MainDispatcher

end Papers.arxiv_2503_20034

end
