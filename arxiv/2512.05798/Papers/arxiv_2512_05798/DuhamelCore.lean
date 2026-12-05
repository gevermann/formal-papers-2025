module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05798.LittleBlochCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Duhamel Calculus on $\mathbb{D}$, Bloch Submultiplicativity, and $\mathcal{B}_0$

Develops the Duhamel integral primitive `duhamelPrimitive`, the Duhamel product
`duhamelProduct`, the constant-`1` Banach-algebra inequality on `Complex.DiskBlochSpace`
(`blochDuhamelMul`), and the closure of `LittleBlochSpace` under the Duhamel product
(`littleBlochDuhamelMul`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_05798.duhamelPrimitive`,
  `Papers.arxiv_2512_05798.duhamelProduct`,
  `Papers.arxiv_2512_05798.hasDerivAt_duhamelPrimitive`,
  `Papers.arxiv_2512_05798.deriv_duhamelPrimitive_eq`,
  `Papers.arxiv_2512_05798.differentiableOn_duhamelProduct`,
  `Papers.arxiv_2512_05798.duhamelProduct_comm`,
  `Papers.arxiv_2512_05798.duhamelProduct_assoc`,
  `Papers.arxiv_2512_05798.duhamelProduct_comp_mul_left`,
  `Papers.arxiv_2512_05798.deriv_duhamelProduct_eq`,
  `Papers.arxiv_2512_05798.deriv_duhamelProduct_eq_duhamelProduct_deriv_right`,
  `Papers.arxiv_2512_05798.duhamelProduct_pow`,
  `Papers.arxiv_2512_05798.iteratedDeriv_duhamelProduct_zero`:
  analytic Duhamel calculus on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2512_05798.blochDuhamelMul`,
  `Papers.arxiv_2512_05798.norm_blochDuhamelMul_le`,
  `Papers.arxiv_2512_05798.blochDuhamelMul_comm`,
  `Papers.arxiv_2512_05798.blochDuhamelMul_assoc`,
  `Papers.arxiv_2512_05798.blochDuhamelMul_monomial`,
  `Papers.arxiv_2512_05798.blochDuhamelMulCLM`:
  commutative, associative, unital Banach-algebra Duhamel multiplication on
  `Complex.DiskBlochSpace` with sharp constant `1`.
* `Papers.arxiv_2512_05798.satisfiesLittleBloch_duhamelProduct`,
  `Papers.arxiv_2512_05798.littleBlochDuhamelMul`,
  `Papers.arxiv_2512_05798.norm_littleBlochDuhamelMul_le`,
  `Papers.arxiv_2512_05798.littleBlochDuhamelMulCLM`:
  closure of `LittleBlochSpace` ($\mathcal{B}_0$) under `blochDuhamelMul`.

## Source correspondence

* `Multiplicative_operators_5-12-2025.tex`:
  Section 7 Duhamel product and Bloch/little-Bloch Duhamel algebra results
  (lines 928–932, 1035–1124).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_05798

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

/-! ### Duhamel Product Analytic Calculus on $\mathbb{D}$ -/

/-- The Duhamel integral primitive $\int_0^z f(z - t) g(t)\,dt$, parameterized along the radial
segment $t = s z$ ($s \in [0, 1]$). -/
noncomputable def duhamelPrimitive (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, z * f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)

/-- Definitional unfolding of `duhamelPrimitive`. -/
lemma duhamelPrimitive_def (f g : ℂ → ℂ) (z : ℂ) :
    duhamelPrimitive f g z =
      ∫ s in (0 : ℝ)..1, z * f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z) := rfl

/-- Symmetry `duhamelPrimitive f g = duhamelPrimitive g f` via the reflection $s \mapsto 1 - s$. -/
theorem duhamelPrimitive_comm (f g : ℂ → ℂ) (z : ℂ) :
    duhamelPrimitive f g z = duhamelPrimitive g f z := by
  let h : ℝ → ℂ := fun s ↦ z * g (((1 - s : ℝ) : ℂ) * z) * f ((s : ℂ) * z)
  have hcomp := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  rw [sub_self, sub_zero] at hcomp
  simpa only [duhamelPrimitive_def, h, sub_sub_cancel, mul_right_comm] using hcomp

/-- The Duhamel product $(f \circledast g)(z) = \int_0^z f'(z - t) g(t)\,dt + f(0) g(z)$ of two
functions $f, g : \mathbb{C} \to \mathbb{C}$, parameterized along $t = s z$ ($s \in [0, 1]$). -/
noncomputable def duhamelProduct (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∫ s in (0 : ℝ)..1, z * deriv f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)) + f 0 * g z

/-- Definitional unfolding of `duhamelProduct`. -/
lemma duhamelProduct_def (f g : ℂ → ℂ) (z : ℂ) :
    duhamelProduct f g z =
      (∫ s in (0 : ℝ)..1, z * deriv f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)) + f 0 * g z :=
  rfl

/-- Expressing `duhamelProduct f g` via `duhamelPrimitive (deriv f) g`. -/
lemma duhamelProduct_eq_duhamelPrimitive_add (f g : ℂ → ℂ) (z : ℂ) :
    duhamelProduct f g z = duhamelPrimitive (deriv f) g z + f 0 * g z := rfl

private lemma segment_mem_closedBall {R : ℝ} {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) R) {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    ((1 - s : ℝ) : ℂ) * w ∈ closedBall (0 : ℂ) R ∧ (s : ℂ) * w ∈ closedBall (0 : ℂ) R := by
  rw [uIcc_of_le zero_le_one] at hs
  have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  constructor
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg (by linarith [hs.2])]
    exact (mul_le_of_le_one_left (norm_nonneg w) (by linarith [hs.1])).trans hwR
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans hwR

private lemma intervalIntegrable_duhamel_seg {F G : ℂ → ℂ}
    (hF : ContinuousOn F (ball (0 : ℂ) 1)) (hG : ContinuousOn G (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntervalIntegrable (fun s : ℝ ↦ z * F (((1 - s : ℝ) : ℂ) * z) * G ((s : ℂ) * z))
      volume 0 1 := by
  have h1 : ContinuousOn (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * z) (uIcc 0 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
      |>.continuousOn
  have h2 : ContinuousOn (fun s : ℝ ↦ (s : ℂ) * z) (uIcc 0 1) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  exact ((continuousOn_const.mul (hF.comp h1 fun s hs ↦
    closedBall_subset_ball (mem_ball_zero_iff.mp hz)
      (segment_mem_closedBall hzcb hs).1)).mul
    (hG.comp h2 fun s hs ↦
      closedBall_subset_ball (mem_ball_zero_iff.mp hz)
        (segment_mem_closedBall hzcb hs).2)).intervalIntegrable

/-- Complex differentiability of `duhamelPrimitive f g` on `Metric.ball (0 : ℂ) 1` with exact
derivative `duhamelProduct f g z`. -/
theorem hasDerivAt_duhamelPrimitive {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (duhamelPrimitive f g) (duhamelProduct f g z) z := by
  let R : ℝ := (1 + ‖z‖) / 2
  have hzR : ‖z‖ < R := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hR1 : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hz_ballR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hzR
  let F : ℂ → ℝ → ℂ := fun w s ↦ w * f (((1 - s : ℝ) : ℂ) * w) * g ((s : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w s ↦
    f (((1 - s : ℝ) : ℂ) * w) * g ((s : ℂ) * w) +
      w * (((1 - s : ℝ) : ℂ) * deriv f (((1 - s : ℝ) : ℂ) * w)) * g ((s : ℂ) * w) +
      w * f (((1 - s : ℝ) : ℂ) * w) * ((s : ℂ) * deriv g ((s : ℂ) * w))
  have hf_an := hf.analyticOnNhd isOpen_ball
  have hg_an := hg.analyticOnNhd isOpen_ball
  have hF_cont : ∀ w ∈ closedBall (0 : ℂ) R, ContinuousOn (F w) (uIcc (0 : ℝ) 1) := fun w hw ↦ by
    have h1 : ContinuousOn (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * w) (uIcc 0 1) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
        |>.continuousOn
    have h2 : ContinuousOn (fun s : ℝ ↦ (s : ℂ) * w) (uIcc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    exact (continuousOn_const.mul (hf.continuousOn.comp h1 fun s hs ↦
      closedBall_subset_ball hR1 (segment_mem_closedBall hw hs).1)).mul
      (hg.continuousOn.comp h2 fun s hs ↦
        closedBall_subset_ball hR1 (segment_mem_closedBall hw hs).2)
  have hF'_joint : ContinuousOn (Function.uncurry F') (closedBall (0 : ℂ) R ×ˢ uIcc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun p : ℂ × ℝ ↦ ((1 - p.2 : ℝ) : ℂ) * p.1)
        (closedBall (0 : ℂ) R ×ˢ uIcc 0 1) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
        continuous_fst).continuousOn
    have hc2 : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1)
        (closedBall (0 : ℂ) R ×ˢ uIcc 0 1) :=
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
    have hm1 : MapsTo (fun p : ℂ × ℝ ↦ ((1 - p.2 : ℝ) : ℂ) * p.1)
        (closedBall (0 : ℂ) R ×ˢ uIcc 0 1) (ball (0 : ℂ) 1) :=
      fun p hp ↦ closedBall_subset_ball hR1 (segment_mem_closedBall hp.1 hp.2).1
    have hm2 : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1)
        (closedBall (0 : ℂ) R ×ˢ uIcc 0 1) (ball (0 : ℂ) 1) :=
      fun p hp ↦ closedBall_subset_ball hR1 (segment_mem_closedBall hp.1 hp.2).2
    have hcf := hf.continuousOn.comp hc1 hm1
    have hcg := hg.continuousOn.comp hc2 hm2
    have hcdf := hf_an.deriv.continuousOn.comp hc1 hm1
    have hcdg := hg_an.deriv.continuousOn.comp hc2 hm2
    exact ((hcf.mul hcg).add
      ((continuous_fst.continuousOn.mul
        (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).continuousOn).mul
          hcdf)).mul hcg)).add
      ((continuous_fst.continuousOn.mul hcf).mul
        (((Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul hcdg))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R |>.prod isCompact_uIcc).bddAbove_image
    hF'_joint.norm
  have hF'_cont_z : ContinuousOn (F' z) (uIcc (0 : ℝ) 1) :=
    hF'_joint.comp (Continuous.prodMk_right z).continuousOn
      fun s hs ↦ ⟨ball_subset_closedBall hz_ballR, hs⟩
  have h_diff : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt (fun x ↦ F x s) (F' w s) w :=
    Eventually.of_forall fun s hs w hw ↦ by
      have hseg := segment_mem_closedBall (ball_subset_closedBall hw) (uIoc_subset_uIcc hs)
      have hlin1 : HasDerivAt (fun x : ℂ ↦ ((1 - s : ℝ) : ℂ) * x) ((1 - s : ℝ) : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul ((1 - s : ℝ) : ℂ)
      have hlin2 : HasDerivAt (fun x : ℂ ↦ (s : ℂ) * x) (s : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (s : ℂ)
      have hdf : HasDerivAt (fun x : ℂ ↦ f (((1 - s : ℝ) : ℂ) * x))
          (deriv f (((1 - s : ℝ) : ℂ) * w) * ((1 - s : ℝ) : ℂ)) w :=
        (hf.differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball hR1 hseg.1))).hasDerivAt.comp w hlin1
      have hdg : HasDerivAt (fun x : ℂ ↦ g ((s : ℂ) * x))
          (deriv g ((s : ℂ) * w) * (s : ℂ)) w :=
        (hg.differentiableAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball hR1 hseg.2))).hasDerivAt.comp w hlin2
      exact (((hasDerivAt_id w).mul hdf).mul hdg).congr_deriv (by dsimp [F']; ring)
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball (0 : ℂ) R) (a := (0 : ℝ)) (b := (1 : ℝ)) (bound := fun _ ↦ B)
    (isOpen_ball.mem_nhds hz_ballR)
    (by filter_upwards [isOpen_ball.mem_nhds hz_ballR] with w hw
        exact (intervalIntegrable_iff.mp
          (hF_cont w (ball_subset_closedBall hw)).intervalIntegrable).aestronglyMeasurable)
    (hF_cont z (ball_subset_closedBall hz_ballR)).intervalIntegrable
    (intervalIntegrable_iff.mp hF'_cont_z.intervalIntegrable).aestronglyMeasurable
    (Eventually.of_forall fun s hs w hw ↦
      hB ⟨(w, s), ⟨ball_subset_closedBall hw, uIoc_subset_uIcc hs⟩, rfl⟩)
    (intervalIntegrable_const (μ := volume))
    h_diff).2
  let H : ℝ → ℂ := fun s ↦ (s : ℂ) * f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)
  let H' : ℝ → ℂ := fun s ↦
    f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z) -
      (s : ℂ) * z * deriv f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z) +
      (s : ℂ) * z * f (((1 - s : ℝ) : ℂ) * z) * deriv g ((s : ℂ) * z)
  have hH_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt H (H' s) s := fun s hs ↦ by
    have hseg := segment_mem_closedBall (ball_subset_closedBall hz_ballR) hs
    have hs1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 s := by
      simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
    have hs2 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * z) (-z) s := by
      have hsub : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (-1) s := by
        simpa using ((hasDerivAt_id (s : ℂ)).const_sub 1).comp_ofReal
      simpa using hsub.mul_const z
    have hs3 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z s := by
      simpa using hs1.mul_const z
    have hdf : HasDerivAt (fun t : ℝ ↦ f (((1 - t : ℝ) : ℂ) * z))
        (deriv f (((1 - s : ℝ) : ℂ) * z) * (-z)) s :=
      (hf.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball hR1 hseg.1))).hasDerivAt.comp_of_eq (s : ℝ) hs2 rfl
    have hdg : HasDerivAt (fun t : ℝ ↦ g ((t : ℂ) * z))
        (deriv g ((s : ℂ) * z) * z) s :=
      (hg.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball hR1 hseg.2))).hasDerivAt.comp_of_eq (s : ℝ) hs3 rfl
    have hprod := (hs1.mul hdf).mul hdg
    convert hprod using 1
    dsimp [H']; ring
  let G : ℝ → ℂ := fun s ↦ z * deriv f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)
  have hG_cont : ContinuousOn G (uIcc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * z) (uIcc 0 1) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
        |>.continuousOn
    have h2 : ContinuousOn (fun s : ℝ ↦ (s : ℂ) * z) (uIcc 0 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    exact (continuousOn_const.mul (hf_an.deriv.continuousOn.comp h1 fun s hs ↦
      closedBall_subset_ball hR1
        (segment_mem_closedBall (ball_subset_closedBall hz_ballR) hs).1)).mul
      (hg.continuousOn.comp h2 fun s hs ↦
        closedBall_subset_ball hR1
          (segment_mem_closedBall (ball_subset_closedBall hz_ballR) hs).2)
  have hF'_eq : ∀ s : ℝ, F' z s = G s + H' s := fun s ↦ by
    dsimp [F', G, H']; push_cast; ring
  have hH'_cont : ContinuousOn H' (uIcc (0 : ℝ) 1) := by
    have : H' = fun s ↦ F' z s - G s := funext fun s ↦ by rw [hF'_eq]; ring
    rw [this]; exact hF'_cont_z.sub hG_cont
  have hint_eq : ∫ s in (0 : ℝ)..1, F' z s = duhamelProduct f g z := by
    simp_rw [hF'_eq]
    rw [intervalIntegral.integral_add hG_cont.intervalIntegrable hH'_cont.intervalIntegrable,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hH'_cont.intervalIntegrable]
    dsimp [duhamelProduct, G, H]
    simp
  rwa [hint_eq] at hleib

/-- Derivative identity $\frac{d}{dz} \int_0^z f(z - t) g(t)\,dt = (f \circledast g)(z)$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem deriv_duhamelPrimitive_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (duhamelPrimitive f g) z = duhamelProduct f g z :=
  (hasDerivAt_duhamelPrimitive hf hg hz).deriv

/-- Holomorphicity of `duhamelProduct f g` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_duhamelProduct {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (duhamelProduct f g) (ball (0 : ℂ) 1) := by
  have hdf : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hprim : DifferentiableOn ℂ (duhamelPrimitive (deriv f) g) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hasDerivAt_duhamelPrimitive hdf hg hz).differentiableAt.differentiableWithinAt
  exact hprim.add (hg.const_mul (f 0))

/-- Commutativity of the Duhamel product on `Metric.ball (0 : ℂ) 1`. -/
theorem duhamelProduct_comm {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct f g z = duhamelProduct g f z := by
  rw [← deriv_duhamelPrimitive_eq hf hg hz, ← deriv_duhamelPrimitive_eq hg hf hz,
    show duhamelPrimitive f g = duhamelPrimitive g f from funext (duhamelPrimitive_comm f g)]

/-- Evaluation of `duhamelProduct f g` at the origin equals `f 0 * g 0`. -/
@[simp, grind =] lemma duhamelProduct_zero_apply (f g : ℂ → ℂ) :
    duhamelProduct f g 0 = f 0 * g 0 := by simp [duhamelProduct]

/-- Left multiplication by a constant function under `duhamelProduct`. -/
@[simp] lemma duhamelProduct_const_left (c : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    duhamelProduct (fun _ ↦ c) g z = c * g z := by simp [duhamelProduct]

/-- Left unitality `duhamelProduct 1 g z = g z`. -/
@[simp] lemma duhamelProduct_one_left (g : ℂ → ℂ) (z : ℂ) :
    duhamelProduct 1 g z = g z := by
  change duhamelProduct (fun _ ↦ (1 : ℂ)) g z = g z
  rw [duhamelProduct_const_left, one_mul]

/-- Right multiplication by a constant under `duhamelProduct` on `Metric.ball (0 : ℂ) 1`. -/
lemma duhamelProduct_const_right {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct f (fun _ ↦ c) z = f z * c := by
  rw [duhamelProduct_comm hf (differentiableOn_const c) hz, duhamelProduct_const_left, mul_comm]

/-- Right unitality `duhamelProduct f 1 z = f z` on `Metric.ball (0 : ℂ) 1`. -/
lemma duhamelProduct_one_right {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct f 1 z = f z := by
  change duhamelProduct f (fun _ ↦ (1 : ℂ)) z = f z
  rw [duhamelProduct_const_right hf 1 hz, mul_one]

/-- Left zero law for `duhamelProduct`. -/
@[simp] lemma duhamelProduct_zero_left (g : ℂ → ℂ) (z : ℂ) :
    duhamelProduct 0 g z = 0 := by
  change duhamelProduct (fun _ ↦ (0 : ℂ)) g z = 0
  rw [duhamelProduct_const_left, zero_mul]

/-- Right zero law for `duhamelProduct`. -/
@[simp] lemma duhamelProduct_zero_right (f : ℂ → ℂ) (z : ℂ) :
    duhamelProduct f 0 z = 0 := by simp [duhamelProduct]

/-- Left additivity of `duhamelProduct` on `Metric.ball (0 : ℂ) 1`. -/
lemma duhamelProduct_add_left {f₁ f₂ g : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1))
    (hf₂ : DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct (fun w ↦ f₁ w + f₂ w) g z =
      duhamelProduct f₁ g z + duhamelProduct f₂ g z := by
  have heq : EqOn (duhamelPrimitive (fun w ↦ f₁ w + f₂ w) g)
      (fun w ↦ duhamelPrimitive f₁ g w + duhamelPrimitive f₂ g w) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      simp only [duhamelPrimitive_def]
      have hcongr : ∀ s : ℝ,
          w * (f₁ (((1 - s : ℝ) : ℂ) * w) + f₂ (((1 - s : ℝ) : ℂ) * w)) * g ((s : ℂ) * w) =
            w * f₁ (((1 - s : ℝ) : ℂ) * w) * g ((s : ℂ) * w) +
              w * f₂ (((1 - s : ℝ) : ℂ) * w) * g ((s : ℂ) * w) := fun _ ↦ by ring
      simp_rw [hcongr]
      exact intervalIntegral.integral_add
        (intervalIntegrable_duhamel_seg hf₁.continuousOn hg.continuousOn hw)
        (intervalIntegrable_duhamel_seg hf₂.continuousOn hg.continuousOn hw)
  have hsum : HasDerivAt (fun w ↦ duhamelPrimitive f₁ g w + duhamelPrimitive f₂ g w)
      (duhamelProduct f₁ g z + duhamelProduct f₂ g z) z :=
    (hasDerivAt_duhamelPrimitive hf₁ hg hz).add (hasDerivAt_duhamelPrimitive hf₂ hg hz)
  have heq_deriv : deriv (duhamelPrimitive (fun w ↦ f₁ w + f₂ w) g) z =
      deriv (fun w ↦ duhamelPrimitive f₁ g w + duhamelPrimitive f₂ g w) z :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩)
  exact ((deriv_duhamelPrimitive_eq (hf₁.add hf₂) hg hz).symm.trans heq_deriv).trans hsum.deriv

/-- Right additivity of `duhamelProduct` on `Metric.ball (0 : ℂ) 1`. -/
lemma duhamelProduct_add_right {f g₁ g₂ : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct f (fun w ↦ g₁ w + g₂ w) z =
      duhamelProduct f g₁ z + duhamelProduct f g₂ z := by
  have hc0 : duhamelProduct f (fun w ↦ g₁ w + g₂ w) z =
      duhamelProduct (fun w ↦ g₁ w + g₂ w) f z :=
    duhamelProduct_comm hf (hg₁.add hg₂) hz
  rw [hc0, duhamelProduct_add_left hg₁ hg₂ hf hz,
    duhamelProduct_comm hg₁ hf hz, duhamelProduct_comm hg₂ hf hz]

/-- Left `ℂ`-homogeneity of `duhamelProduct` on `Metric.ball (0 : ℂ) 1`. -/
lemma duhamelProduct_smul_left (c : ℂ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct (fun w ↦ c * f w) g z = c * duhamelProduct f g z := by
  have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hcongr : EqOn (fun s : ℝ ↦
      z * deriv (fun w ↦ c * f w) (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z))
      (fun s : ℝ ↦ c * (z * deriv f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)))
      (uIcc 0 1) := fun s hs ↦ by
    dsimp only
    have hmem : ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (mem_ball_zero_iff.mp hz)
        (segment_mem_closedBall hzcb hs).1
    have hd : deriv (fun w ↦ c * f w) (((1 - s : ℝ) : ℂ) * z) =
        c * deriv f (((1 - s : ℝ) : ℂ) * z) :=
      deriv_const_mul c (hf.differentiableAt (isOpen_ball.mem_nhds hmem))
    rw [hd]; ring
  rw [duhamelProduct_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul, duhamelProduct_def]; ring

/-- Right `ℂ`-homogeneity of `duhamelProduct`. -/
lemma duhamelProduct_smul_right (c : ℂ) (f g : ℂ → ℂ) (z : ℂ) :
    duhamelProduct f (fun w ↦ c * g w) z = c * duhamelProduct f g z := by
  have hcongr : (fun s : ℝ ↦ z * deriv f (((1 - s : ℝ) : ℂ) * z) * (c * g ((s : ℂ) * z))) =
      fun s : ℝ ↦ c * (z * deriv f (((1 - s : ℝ) : ℂ) * z) * g ((s : ℂ) * z)) :=
    funext fun _ ↦ by ring
  rw [duhamelProduct_def, hcongr, intervalIntegral.integral_const_mul, duhamelProduct_def]; ring

/-- Compatibility of `duhamelProduct` with linear dilation $w \mapsto a w$ (`‖a‖ ≤ 1`). -/
theorem duhamelProduct_comp_mul_left {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {a : ℂ} (ha : ‖a‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct (fun w ↦ f (a * w)) (fun w ↦ g (a * w)) z =
      duhamelProduct f g (a * z) := by
  have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hcongr : EqOn (fun s : ℝ ↦
      z * deriv (fun w ↦ f (a * w)) (((1 - s : ℝ) : ℂ) * z) * g (a * ((s : ℂ) * z)))
      (fun s : ℝ ↦ (a * z) * deriv f (((1 - s : ℝ) : ℂ) * (a * z)) * g ((s : ℂ) * (a * z)))
      (uIcc 0 1) := fun s hs ↦ by
    dsimp only
    have hseg : ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (mem_ball_zero_iff.mp hz)
        (segment_mem_closedBall hzcb hs).1
    have haseg : a * (((1 - s : ℝ) : ℂ) * z) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (mem_ball_zero_iff.mp hseg)
    have hd : deriv (fun w ↦ f (a * w)) (((1 - s : ℝ) : ℂ) * z) =
        deriv f (a * (((1 - s : ℝ) : ℂ) * z)) * a := by
      have hlin : HasDerivAt (fun w : ℂ ↦ a * w) a (((1 - s : ℝ) : ℂ) * z) := by
        simpa using (hasDerivAt_id (((1 - s : ℝ) : ℂ) * z)).const_mul a
      have hd1 : HasDerivAt (fun w ↦ f (a * w)) (deriv f (a * (((1 - s : ℝ) : ℂ) * z)) * a)
          (((1 - s : ℝ) : ℂ) * z) :=
        (hf.differentiableAt (isOpen_ball.mem_nhds haseg)).hasDerivAt.comp
          (((1 - s : ℝ) : ℂ) * z) hlin
      exact hd1.deriv
    rw [hd, show a * (((1 - s : ℝ) : ℂ) * z) = ((1 - s : ℝ) : ℂ) * (a * z) by ring,
      show a * ((s : ℂ) * z) = (s : ℂ) * (a * z) by ring]; ring
  rw [duhamelProduct_def, intervalIntegral.integral_congr hcongr, mul_zero, duhamelProduct_def]

/-- Exact derivative formula for the Duhamel product on `Metric.ball (0 : ℂ) 1`:
$(f \circledast g)'(z) = \int_0^z g'(z - t) f'(t)\,dt + g(0) f'(z) + f(0) g'(z)$. -/
theorem deriv_duhamelProduct_eq {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (duhamelProduct f g) z =
      (∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)) +
        g 0 * deriv f z + f 0 * deriv g z := by
  have hdf : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have hfun : duhamelProduct f g = fun w ↦ duhamelPrimitive g (deriv f) w + f 0 * g w :=
    funext fun w ↦ by rw [duhamelProduct_eq_duhamelPrimitive_add, duhamelPrimitive_comm]
  rw [hfun]
  have hd1 := hasDerivAt_duhamelPrimitive hg hdf hz
  have hd2 := ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul (f 0)
  have hsum : HasDerivAt (fun w ↦ duhamelPrimitive g (deriv f) w + f 0 * g w)
      (duhamelProduct g (deriv f) z + f 0 * deriv g z) z := hd1.add hd2
  simpa [duhamelProduct_def, add_assoc] using hsum.deriv

/-- Recursive derivative identity $(f \circledast g)'(z) = (f \circledast g')(z) + g(0) f'(z)$
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem deriv_duhamelProduct_eq_duhamelProduct_deriv_right {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (duhamelProduct f g) z = duhamelProduct f (deriv g) z + g 0 * deriv f z := by
  rw [deriv_duhamelProduct_eq hf hg hz]
  have hcomm := duhamelPrimitive_comm (deriv g) (deriv f) z
  dsimp [duhamelPrimitive, duhamelProduct] at hcomm ⊢
  rw [hcomm]; ring

private lemma integral_one_sub_pow_mul_pow (k n : ℕ) :
    ∫ s in (0 : ℝ)..1, (1 - s) ^ k * s ^ n =
      (k.factorial * n.factorial : ℝ) / (k + n + 1).factorial := by
  induction k generalizing n with
  | zero =>
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (n + 1 : ℝ)) ((1 - s) ^ 0 * s ^ n) s := fun s _ ↦ by
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      convert ((hasDerivAt_pow (n + 1) s).div_const (n + 1 : ℝ)) using 1
      simp [mul_div_cancel_left₀ _ hn1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_pow n)).continuousOn.intervalIntegrable)]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero, Nat.zero_add,
      Nat.factorial_zero, Nat.cast_one, one_mul, Nat.factorial_succ, Nat.cast_mul]
    have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hnf, hn1]
  | succ k ih =>
    let U : ℝ → ℝ := fun s ↦ (1 - s) ^ (k + 1) * s ^ (n + 1) / (n + 1 : ℝ)
    let U' : ℝ → ℝ := fun s ↦
      -((k + 1 : ℝ) / (n + 1 : ℝ)) * ((1 - s) ^ k * s ^ (n + 1)) + (1 - s) ^ (k + 1) * s ^ n
    have hU : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt U (U' s) s := fun s _ ↦ by
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (k + 1)) (-((k + 1 : ℝ) * (1 - s) ^ k)) s := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
          simpa using (hasDerivAt_id s).const_sub 1
        have hcomp : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (1 - s) ^ (k + 1 - 1) * (-1)) s :=
          (hasDerivAt_pow (k + 1) (1 - s)).comp s hlin
        simpa [Nat.add_sub_cancel] using hcomp
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) ((n + 1 : ℝ) * s ^ n) s := by
        simpa using hasDerivAt_pow (n + 1) s
      have hdiv := (hd1.mul hd2).div_const (n + 1 : ℝ)
      have hUeq : (-((k + 1 : ℝ) * (1 - s) ^ k) * s ^ (n + 1) +
          (1 - s) ^ (k + 1) * ((n + 1 : ℝ) * s ^ n)) / (n + 1 : ℝ) = U' s := by
        dsimp [U']; field_simp [hn1]
      rwa [hUeq] at hdiv
    have hc1 : ContinuousOn (fun s : ℝ ↦
        -((k + 1 : ℝ) / (n + 1 : ℝ)) * ((1 - s) ^ k * s ^ (n + 1))) (uIcc 0 1) :=
      continuousOn_const.mul (((continuous_const.sub continuous_id).pow k).mul
        (continuous_pow (n + 1))).continuousOn
    have hc2 : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (k + 1) * s ^ n) (uIcc 0 1) :=
      (((continuous_const.sub continuous_id).pow (k + 1)).mul (continuous_pow n)).continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hU (hc1.add hc2).intervalIntegrable
    have hU01 : U 1 - U 0 = 0 := by simp [U]
    rw [hU01, intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul, ih (n + 1)] at hftc
    have heq : ∫ s in (0 : ℝ)..1, (1 - s) ^ (k + 1) * s ^ n =
        ((k + 1 : ℝ) / (n + 1 : ℝ)) *
          ((k.factorial * (n + 1).factorial : ℝ) / (k + (n + 1) + 1).factorial) := by linarith
    rw [heq, show k + (n + 1) + 1 = k + 1 + n + 1 by omega]
    simp only [Nat.factorial_succ]; push_cast
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1]

/-- Exact Beta-factorial monomial formula for `duhamelProduct`:
$(z^m \circledast z^n)(z) = \frac{m!\,n!}{(m + n)!}\,z^{m + n}$. -/
theorem duhamelProduct_pow (m n : ℕ) (z : ℂ) :
    duhamelProduct (· ^ m) (· ^ n) z =
      ((m.factorial * n.factorial : ℂ) / (m + n).factorial) * z ^ (m + n) := by
  rcases m with _ | k
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_add]
    have h1 : (fun _ : ℂ ↦ (1 : ℂ)) = (1 : ℂ → ℂ) := rfl
    rw [h1, duhamelProduct_one_left,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  · rw [duhamelProduct_def, zero_pow (Nat.succ_ne_zero k), zero_mul, add_zero]
    have hcongr : (fun s : ℝ ↦ z * deriv (fun w : ℂ ↦ w ^ (k + 1)) (((1 - s : ℝ) : ℂ) * z) *
        ((s : ℂ) * z) ^ n) =
        fun s : ℝ ↦ ((k + 1 : ℂ) * z ^ (k + 1 + n)) * (((1 - s) ^ k * s ^ n : ℝ) : ℂ) := by
      ext s
      rw [(hasDerivAt_pow (k + 1) (((1 - s : ℝ) : ℂ) * z)).deriv, Nat.add_sub_cancel,
        mul_pow, mul_pow]
      push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_one_sub_pow_mul_pow k n, show k + n + 1 = k + 1 + n by omega]
    push_cast; rw [Nat.factorial_succ k]; push_cast
    have hden : ((k + 1 + n).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hden]

/-- Cauchy convolution formula for the iterated derivatives of `duhamelProduct f g` at `0`:
$(f \circledast g)^{(n)}(0) = \sum_{j = 0}^n f^{(j)}(0)\, g^{(n - j)}(0)$. -/
theorem iteratedDeriv_duhamelProduct_zero (n : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    iteratedDeriv n (duhamelProduct f g) 0 =
      ∑ j ∈ Finset.range (n + 1), iteratedDeriv j f 0 * iteratedDeriv (n - j) g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
      (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hdf : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
      (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have heq : deriv (duhamelProduct f g) =ᶠ[𝓝 0]
        fun z ↦ duhamelProduct f (deriv g) z + g 0 * deriv f z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
        isOpen_ball.mem_nhds (mem_ball_self one_pos),
        fun z hz ↦ deriv_duhamelProduct_eq_duhamelProduct_deriv_right hf hg hz⟩
    have hc1 : ContDiffAt ℂ n (duhamelProduct f (deriv g)) 0 :=
      ((differentiableOn_duhamelProduct hf hdg).contDiffOn
        (n := (⊤ : ℕ∞)) isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos)) |>.of_le (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℂ n (fun z ↦ g 0 * deriv f z) 0 :=
      ((hdf.const_mul (g 0)).contDiffOn (n := (⊤ : ℕ∞)) isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos)) |>.of_le (by exact_mod_cast le_top)
    have hc_derivf : ContDiffAt ℂ n (deriv f) 0 :=
      (hdf.contDiffOn (n := (⊤ : ℕ∞)) isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos)) |>.of_le (by exact_mod_cast le_top)
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq n, iteratedDeriv_fun_add hc1 hc2, ih hdg]
    have hconst : iteratedDeriv n (fun z ↦ g 0 * deriv f z) 0 =
        g 0 * iteratedDeriv (n + 1) f 0 := by
      rw [iteratedDeriv_const_mul (g 0) hc_derivf, ← iteratedDeriv_succ']
    rw [hconst]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show n + 1 - j = (n - j) + 1 by omega, iteratedDeriv_succ']
    · simp [mul_comm]

/-- Associativity of `duhamelProduct` on `Metric.ball (0 : ℂ) 1`. -/
theorem duhamelProduct_assoc {f g h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    duhamelProduct (duhamelProduct f g) h z = duhamelProduct f (duhamelProduct g h) z := by
  have hfg := differentiableOn_duhamelProduct hf hg
  have hgh := differentiableOn_duhamelProduct hg hh
  have hL := differentiableOn_duhamelProduct hfg hh
  have hR := differentiableOn_duhamelProduct hf hgh
  have hit_eq : ∀ n : ℕ,
      iteratedDeriv n (duhamelProduct (duhamelProduct f g) h) 0 =
        iteratedDeriv n (duhamelProduct f (duhamelProduct g h)) 0 := fun n ↦ by
    rw [iteratedDeriv_duhamelProduct_zero n hfg hh,
      iteratedDeriv_duhamelProduct_zero n hf hgh]
    simp_rw [iteratedDeriv_duhamelProduct_zero _ hf hg,
      iteratedDeriv_duhamelProduct_zero _ hg hh, Finset.sum_mul, Finset.mul_sum]
    have hL_eq : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        iteratedDeriv j f 0 * iteratedDeriv (i - j) g 0 * iteratedDeriv (n - i) h 0 =
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Ico j (n + 1),
          iteratedDeriv j f 0 * iteratedDeriv (i - j) g 0 * iteratedDeriv (n - i) h 0 := by
      calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
            iteratedDeriv j f 0 * iteratedDeriv (i - j) g 0 * iteratedDeriv (n - i) h 0
          = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              if j ≤ i then iteratedDeriv j f 0 * iteratedDeriv (i - j) g 0 *
                iteratedDeriv (n - i) h 0 else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp; omega) fun j _ ↦ rfl
        _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
              if j ≤ i then iteratedDeriv j f 0 * iteratedDeriv (i - j) g 0 *
                iteratedDeriv (n - i) h 0 else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.Ico j (n + 1),
              iteratedDeriv j f 0 * iteratedDeriv (i - j) g 0 * iteratedDeriv (n - i) h 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp; omega) fun i _ ↦ rfl
    rw [hL_eq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.sum_nbij' (fun i ↦ i - j) (fun k ↦ j + k)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega))
      (fun k hk ↦ by rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; omega)
      (fun k _ ↦ by omega)
      (fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        rw [show n - j - (i - j) = n - i by omega, mul_assoc])
  rw [← Complex.taylorSeries_eq_on_ball' hz hL, ← Complex.taylorSeries_eq_on_ball' hz hR]
  congr 1; funext n; rw [hit_eq n]

/-! ### Sharp Constant-`1` Bloch Duhamel Inequality and $\mathcal{B}_0$ Subalgebra -/

private lemma integral_duhamel_bloch_kernel {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in (0 : ℝ)..1, r / ((1 - r + s * r) * (1 - s * r)) =
      (2 / (2 - r)) * Real.log (1 / (1 - r)) := by
  let G : ℝ → ℝ := fun s ↦ (1 / (2 - r)) * (Real.log (1 - r + s * r) - Real.log (1 - s * r))
  have h2mr : 2 - r ≠ 0 := by linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G (r / ((1 - r + s * r) * (1 - s * r))) s := fun s hs ↦ by
    rw [uIcc_of_le zero_le_one] at hs
    have hd1_pos : 0 < 1 - r + s * r := by nlinarith [hs.1]
    have hd2_pos : 0 < 1 - s * r := by nlinarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - r + t * r) r s := by
      simpa using ((hasDerivAt_id s).mul_const r).const_add (1 - r)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t * r) (-r) s := by
      simpa using ((hasDerivAt_id s).mul_const r).const_sub 1
    have hd_sub := (hd1.log hd1_pos.ne').sub (hd2.log hd2_pos.ne')
    have hval : (1 / (2 - r)) * (r / (1 - r + s * r) - (-r) / (1 - s * r)) =
        r / ((1 - r + s * r) * (1 - s * r)) := by
      have ha : r / (1 - r + s * r) - (-r) / (1 - s * r) =
          (r * (2 - r)) / ((1 - r + s * r) * (1 - s * r)) := by
        rw [div_sub_div _ _ hd1_pos.ne' hd2_pos.ne']; ring
      rw [ha, one_div_mul_eq_div, div_div, mul_div_mul_right _ _ h2mr]
    rw [← hval]
    exact hd_sub.const_mul (1 / (2 - r))
  have hcont : ContinuousOn (fun s : ℝ ↦ r / ((1 - r + s * r) * (1 - s * r))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div
      (((continuous_const.add (continuous_id.mul continuous_const)).mul
        (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn)
      fun s hs ↦ mul_ne_zero (by dsimp; nlinarith [hs.1]) (by dsimp; nlinarith [hs.2])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [G]
  have hr_eq1 : 1 - r + 1 * r = 1 := by ring
  have hr_eq2 : 1 - 1 * r = 1 - r := by ring
  have hr_eq3 : 1 - r + 0 * r = 1 - r := by ring
  have hr_eq4 : 1 - (0 : ℝ) * r = 1 := by ring
  rw [hr_eq1, hr_eq2, hr_eq3, hr_eq4, Real.log_one, zero_sub, sub_zero]
  rw [show 1 / (1 - r) = (1 - r)⁻¹ from one_div _, Real.log_inv]; ring

private lemma sharp_duhamel_bloch_log_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (2 * (2 - u) / (1 + u)) * u * Real.log (1 / u) ≤ 1 := by
  let h : ℝ → ℝ := fun x ↦ 1 / (4 * x) + 3 / (4 * (2 - x)) + Real.log x
  let h' : ℝ → ℝ := fun x ↦ (4 * x ^ 3 - 14 * x ^ 2 + 20 * x - 4) / (4 * x ^ 2 * (2 - x) ^ 2)
  have hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt h (h' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have h2mx : 2 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / (4 * t)) (-4 / (4 * x) ^ 2) x := by
      have hmul : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      have hinv := hmul.inv (by positivity : 4 * x ≠ 0)
      convert hinv using 1
      ext t; simp [one_div]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 3 / (4 * (2 - t))) (12 / (4 * (2 - x)) ^ 2) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 4 * (2 - t)) (-4) x := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 2
        convert hsub.const_mul 4 using 1; ring
      have hinv := (hlin.inv (by positivity : 4 * (2 - x) ≠ 0)).const_mul 3
      convert hinv using 1
      · ext t; simp [div_eq_mul_inv, mul_comm]
      · ring
    have hd3 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0
    have hval : -4 / (4 * x) ^ 2 + 12 / (4 * (2 - x)) ^ 2 + x⁻¹ = h' x := by
      have hmul : (-4 / (4 * x) ^ 2 + 12 / (4 * (2 - x)) ^ 2 + x⁻¹) *
          (4 * x ^ 2 * (2 - x) ^ 2) = 4 * x ^ 3 - 14 * x ^ 2 + 20 * x - 4 := by
        have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        have h2mx2 : (2 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h2mx
        have h1 : (-4 / (4 * x) ^ 2) * (4 * x ^ 2 * (2 - x) ^ 2) = -((2 - x) ^ 2) := by
          rw [show (4 * x) ^ 2 = 4 * (4 * x ^ 2) by ring,
            show 4 * x ^ 2 * (2 - x) ^ 2 = (2 - x) ^ 2 * (4 * x ^ 2) by ring]
          field_simp [hx2]
        have h2 : (12 / (4 * (2 - x)) ^ 2) * (4 * x ^ 2 * (2 - x) ^ 2) = 3 * x ^ 2 := by
          rw [show (4 * (2 - x)) ^ 2 = 4 * (4 * (2 - x) ^ 2) by ring]
          field_simp [h2mx2]; norm_num
        have h3 : x⁻¹ * (4 * x ^ 2 * (2 - x) ^ 2) = 4 * x * (2 - x) ^ 2 := by
          field_simp [hx0]
        rw [add_mul, add_mul, h1, h2, h3]; ring
      have hden : 4 * x ^ 2 * (2 - x) ^ 2 ≠ 0 := by positivity
      calc -4 / (4 * x) ^ 2 + 12 / (4 * (2 - x)) ^ 2 + x⁻¹
          = ((-4 / (4 * x) ^ 2 + 12 / (4 * (2 - x)) ^ 2 + x⁻¹) * (4 * x ^ 2 * (2 - x) ^ 2)) /
              (4 * x ^ 2 * (2 - x) ^ 2) := (mul_div_cancel_right₀ _ hden).symm
        _ = h' x := by rw [hmul]
    rw [← hval]
    exact (hd1.add hd2).add hd3
  have hlog2 : Real.log 2 < 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hlog_inv_bound : ∀ a b : ℝ, 0 < a → a ≤ b →
      Real.log (b / a) ≤ 2 * (69315 / 100000) + (b / (4 * a) - 1) := by
    intro a b ha hab
    have h4a : 0 < 4 * a := by positivity
    have hpos : 0 < b / (4 * a) := div_pos (ha.trans_le hab) h4a
    have hmul : b / a = (2 : ℝ) ^ 2 * (b / (4 * a)) := by field_simp [ha.ne']; ring
    rw [hmul, Real.log_mul (by positivity) hpos.ne', Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hp_inc : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      2 * a ^ 3 - 7 * a ^ 2 + 10 * a - 2 ≤ 2 * b ^ 3 - 7 * b ^ 2 + 10 * b - 2 := fun a b _ hab ↦ by
    have hdiff : (2 * b ^ 3 - 7 * b ^ 2 + 10 * b - 2) - (2 * a ^ 3 - 7 * a ^ 2 + 10 * a - 2) =
        (b - a) * (2 * (b ^ 2 + a * b + a ^ 2) - 7 * (b + a) + 10) := by ring
    have hquad : 0 ≤ 2 * (b ^ 2 + a * b + a ^ 2) - 7 * (b + a) + 10 := by
      nlinarith [sq_nonneg (b - a), sq_nonneg (a + b - 7 / 2)]
    linarith [mul_nonneg (sub_nonneg.mpr hab) hquad]
  have hhu_nonneg : 0 ≤ h u := by
    by_cases h1 : u ≤ 23 / 100
    · have hcont : ContinuousOn h (Icc u (23 / 100)) := fun x hx ↦
        (hh_deriv x ⟨hu0.trans_le hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
      have hd_in : DifferentiableOn ℝ h (interior (Icc u (23 / 100))) := fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hh_deriv x ⟨hu0.trans hx.1, by linarith [hx.2]⟩).differentiableAt
          |>.differentiableWithinAt
      have hd_nonpos : ∀ x ∈ interior (Icc u (23 / 100)), deriv h x ≤ 0 := fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hh_deriv x ⟨hu0.trans hx.1, by linarith [hx.2]⟩).deriv]
        have hpoly : 4 * x ^ 3 - 14 * x ^ 2 + 20 * x - 4 ≤ 0 := by
          have := hp_inc x (23 / 100) (hu0.trans hx.1).le hx.2.le
          norm_num at this; linarith
        have hden : 0 < 4 * x ^ 2 * (2 - x) ^ 2 := by
          have : 0 < x := hu0.trans hx.1
          have : x < 2 := by linarith [hx.2]
          positivity
        exact div_nonpos_of_nonpos_of_nonneg hpoly hden.le
      have hge := antitoneOn_of_deriv_nonpos (convex_Icc u (23 / 100)) hcont hd_in hd_nonpos
        ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
      have hval : 0 ≤ h (23 / 100) := by
        dsimp [h]
        have hl := hlog_inv_bound 23 100 (by norm_num) (by norm_num)
        rw [show (100 : ℝ) / 23 = (23 / 100)⁻¹ by norm_num, Real.log_inv] at hl
        linarith
      exact hval.trans hge
    · have h1' : 23 / 100 ≤ u := le_of_not_ge h1
      by_cases h2 : u ≤ 235 / 1000
      · dsimp [h]
        have hl := hlog_inv_bound 23 100 (by norm_num) (by norm_num)
        rw [show (100 : ℝ) / 23 = (23 / 100 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
        have hlog_mono : Real.log (23 / 100) ≤ Real.log u := Real.log_le_log (by norm_num) h1'
        have hinv1 : 1 / (4 * (235 / 1000)) ≤ 1 / (4 * u) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hinv2 : 3 / (4 * (2 - 23 / 100)) ≤ 3 / (4 * (2 - u)) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
        linarith
      · have h2' : 235 / 1000 ≤ u := le_of_not_ge h2
        by_cases h3 : u ≤ 24 / 100
        · dsimp [h]
          have hl := hlog_inv_bound 235 1000 (by norm_num) (by norm_num)
          rw [show (1000 : ℝ) / 235 = (235 / 1000 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
          have hlog_mono : Real.log (235 / 1000) ≤ Real.log u := Real.log_le_log (by norm_num) h2'
          have hinv1 : 1 / (4 * (24 / 100)) ≤ 1 / (4 * u) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hinv2 : 3 / (4 * (2 - 235 / 1000)) ≤ 3 / (4 * (2 - u)) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
          linarith
        · have h3' : 24 / 100 ≤ u := le_of_not_ge h3
          have hcont : ContinuousOn h (Icc (24 / 100) u) := fun x hx ↦
            (hh_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
          have hd_in : DifferentiableOn ℝ h (interior (Icc (24 / 100) u)) := fun x hx ↦ by
            rw [interior_Icc] at hx
            exact (hh_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt
              |>.differentiableWithinAt
          have hd_nonneg : ∀ x ∈ interior (Icc (24 / 100) u), 0 ≤ deriv h x := fun x hx ↦ by
            rw [interior_Icc] at hx
            rw [(hh_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
            have hpoly : 0 ≤ 4 * x ^ 3 - 14 * x ^ 2 + 20 * x - 4 := by
              have := hp_inc (24 / 100) x (by norm_num) hx.1.le
              norm_num at this; linarith
            have hden : 0 < 4 * x ^ 2 * (2 - x) ^ 2 := by
              have : 0 < x := by linarith [hx.1]
              have : x < 2 := by linarith [hx.2]
              positivity
            exact div_nonneg hpoly hden.le
          have hge := monotoneOn_of_deriv_nonneg (convex_Icc (24 / 100) u) hcont hd_in hd_nonneg
            ⟨le_rfl, h3'⟩ ⟨h3', le_rfl⟩ h3'
          have hval : 0 ≤ h (24 / 100) := by
            dsimp [h]
            have hl := hlog_inv_bound 24 100 (by norm_num) (by norm_num)
            rw [show (100 : ℝ) / 24 = (24 / 100 : ℝ)⁻¹ by norm_num, Real.log_inv] at hl
            linarith
          exact hval.trans hge
  have hhu_comb : 0 ≤ (1 + u) / (2 * u * (2 - u)) + Real.log u := by
    have hcomb : 1 / (4 * u) + 3 / (4 * (2 - u)) = (1 + u) / (2 * u * (2 - u)) := by
      field_simp [hu0.ne', show 2 - u ≠ 0 by linarith]; ring
    dsimp [h] at hhu_nonneg
    rwa [hcomb] at hhu_nonneg
  have hden_pos : 0 < 1 + u := by linarith
  rw [one_div, Real.log_inv, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hden_pos]
  have h2u_pos : 0 < 2 * u * (2 - u) := by nlinarith
  have hclear := mul_le_mul_of_nonneg_left hhu_comb h2u_pos.le
  rw [mul_zero, mul_add, mul_div_cancel₀ _ h2u_pos.ne'] at hclear
  nlinarith

private lemma duhamel_deriv_integral_bound (f g : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) *
      ‖∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)‖ ≤
      f.seminorm * g.seminorm *
        ((2 * (1 + ‖z‖) / (2 - ‖z‖)) * (1 - ‖z‖) * Real.log (1 / (1 - ‖z‖))) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · set r : ℝ := ‖z‖
    have hr0 : 0 < r := norm_pos_iff.mpr hz0
    have hr1 : r < 1 := mem_ball_zero_iff.mp hz
    have hdf := f.analyticOnNhd.deriv
    have hdg := g.analyticOnNhd.deriv
    have hint_norm : IntervalIntegrable
        (fun s : ℝ ↦ ‖z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)‖)
        volume 0 1 :=
      (intervalIntegrable_iff.mp
        (intervalIntegrable_duhamel_seg hdg.continuousOn hdf.continuousOn hz)).norm
        |> intervalIntegrable_iff.mpr
    have hint_ker : IntervalIntegrable
        (fun s : ℝ ↦ f.seminorm * g.seminorm * (r / ((1 - r + s * r) * (1 - s * r))))
        volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact (continuousOn_const.mul (continuousOn_const.div
        (((continuous_const.add (continuous_id.mul continuous_const)).mul
          (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn)
        fun s hs ↦ mul_ne_zero (by dsimp; nlinarith [hs.1])
          (by dsimp; nlinarith [hs.2]))).integrableOn_Icc
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)‖ ≤
          f.seminorm * g.seminorm * (r / ((1 - r + s * r) * (1 - s * r))) := fun s hs ↦ by
      have hzcb : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr le_rfl
      have hseg := segment_mem_closedBall hzcb (by rwa [uIcc_of_le zero_le_one])
      have hm1 : ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hseg.1
      have hm2 : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hseg.2
      have hn1 : ‖((1 - s : ℝ) : ℂ) * z‖ = (1 - s) * r := by
        rw [norm_mul, Complex.norm_of_nonneg (by linarith [hs.2])]
      have hn2 : ‖(s : ℂ) * z‖ = s * r := by
        rw [norm_mul, Complex.norm_of_nonneg hs.1]
      have hd1_pos : 0 < 1 - r + s * r := by nlinarith [hs.1]
      have hd2_pos : 0 < 1 - s * r := by nlinarith [hs.2]
      have hbg : ‖deriv g (((1 - s : ℝ) : ℂ) * z)‖ ≤ g.seminorm / (1 - r + s * r) := by
        rw [le_div_iff₀' hd1_pos]
        have hle := g.one_sub_sq_mul_norm_deriv_le_seminorm hm1
        rw [hn1] at hle
        have h1 : 1 - r + s * r ≤ 1 - ((1 - s) * r) ^ 2 := by
          have : ((1 - s) * r) ^ 2 ≤ (1 - s) * r := by
            nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2]) hr0.le,
              mul_le_of_le_one_left hr0.le (show 1 - s ≤ 1 by linarith [hs.1])]
          linarith
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans hle
      have hbf : ‖deriv f ((s : ℂ) * z)‖ ≤ f.seminorm / (1 - s * r) := by
        rw [le_div_iff₀' hd2_pos]
        have hle := f.one_sub_sq_mul_norm_deriv_le_seminorm hm2
        rw [hn2] at hle
        have h1 : 1 - s * r ≤ 1 - (s * r) ^ 2 := by
          have : (s * r) ^ 2 ≤ s * r := by
            nlinarith [mul_nonneg hs.1 hr0.le, mul_le_of_le_one_left hr0.le hs.2]
          linarith
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans hle
      rw [norm_mul, norm_mul]
      calc ‖z‖ * ‖deriv g (((1 - s : ℝ) : ℂ) * z)‖ * ‖deriv f ((s : ℂ) * z)‖
          ≤ r * (g.seminorm / (1 - r + s * r)) * (f.seminorm / (1 - s * r)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbg hr0.le) hbf (norm_nonneg _)
              (mul_nonneg hr0.le (div_nonneg g.seminorm_nonneg hd1_pos.le))
        _ = f.seminorm * g.seminorm * (r / ((1 - r + s * r) * (1 - s * r))) := by
            field_simp [hd1_pos.ne', hd2_pos.ne']
    have hint_le : ‖∫ s in (0 : ℝ)..1,
        z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)‖ ≤
        f.seminorm * g.seminorm * ((2 / (2 - r)) * Real.log (1 / (1 - r))) :=
      (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
        (intervalIntegral.integral_mono_on zero_le_one hint_norm hint_ker hpt).trans_eq <| by
          rw [intervalIntegral.integral_const_mul, integral_duhamel_bloch_kernel hr0 hr1]
    exact (mul_le_mul_of_nonneg_left hint_le (one_sub_sq_pos_of_mem hz).le).trans_eq (by ring)

private lemma duhamel_weight_le_seminorms (f g : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (duhamelProduct f g) z‖ ≤
      f.seminorm * g.seminorm + ‖g 0‖ * f.seminorm + ‖f 0‖ * g.seminorm := by
  rw [deriv_duhamelProduct_eq f.differentiableOn g.differentiableOn hz]
  have htri : ‖(∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)) +
        g 0 * deriv f z + f 0 * deriv g z‖ ≤
      ‖∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)‖ +
        ‖g 0‖ * ‖deriv f z‖ + ‖f 0‖ * ‖deriv g z‖ := by
    have h1 := norm_add_le
      ((∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)) +
        g 0 * deriv f z) (f 0 * deriv g z)
    have h2 := norm_add_le
      (∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z))
      (g 0 * deriv f z)
    rw [norm_mul] at h1 h2; linarith
  have h1 : (1 - ‖z‖ ^ 2) *
      ‖∫ s in (0 : ℝ)..1, z * deriv g (((1 - s : ℝ) : ℂ) * z) * deriv f ((s : ℂ) * z)‖ ≤
      f.seminorm * g.seminorm := by
    refine (duhamel_deriv_integral_bound f g hz).trans ?_
    have hu0 : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
    have hu1 : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
    have hsharp := sharp_duhamel_bloch_log_le_one hu0 hu1
    rw [show 1 + ‖z‖ = 2 - (1 - ‖z‖) by ring, show 2 - ‖z‖ = 1 + (1 - ‖z‖) by ring]
    exact (mul_le_mul_of_nonneg_left hsharp
      (mul_nonneg f.seminorm_nonneg g.seminorm_nonneg)).trans_eq (mul_one _)
  nlinarith [one_sub_sq_pos_of_mem hz, f.one_sub_sq_mul_norm_deriv_le_seminorm hz,
    g.one_sub_sq_mul_norm_deriv_le_seminorm hz, norm_nonneg (g 0), norm_nonneg (f 0)]

lemma satisfiesBlochBound_duhamelProduct (f g : DiskBlochSpace) :
    SatisfiesBlochBound (duhamelProduct f g) :=
  ⟨f.seminorm * g.seminorm + ‖g 0‖ * f.seminorm + ‖f 0‖ * g.seminorm,
    fun _ hz ↦ duhamel_weight_le_seminorms f g hz⟩

/-- Duhamel product of two elements of `Complex.DiskBlochSpace`. -/
noncomputable def blochDuhamelMul (f g : DiskBlochSpace) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (duhamelProduct f g)
    (differentiableOn_duhamelProduct f.differentiableOn g.differentiableOn)
    (satisfiesBlochBound_duhamelProduct f g)

/-- Definitional unfolding of `blochDuhamelMul`. -/
lemma blochDuhamelMul_def (f g : DiskBlochSpace) :
    blochDuhamelMul f g = DiskBlochSpace.mkOfDifferentiableOn (duhamelProduct f g)
      (differentiableOn_duhamelProduct f.differentiableOn g.differentiableOn)
      (satisfiesBlochBound_duhamelProduct f g) := rfl

/-- Pointwise evaluation of `blochDuhamelMul f g` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma blochDuhamelMul_apply_of_mem (f g : DiskBlochSpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    blochDuhamelMul f g z = duhamelProduct f g z :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Sharp constant-`1` Banach-algebra submultiplicativity
`‖blochDuhamelMul f g‖ ≤ ‖f‖ * ‖g‖` on `Complex.DiskBlochSpace`. -/
theorem norm_blochDuhamelMul_le (f g : DiskBlochSpace) :
    ‖blochDuhamelMul f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [DiskBlochSpace.norm_le_iff]
  intro z hz
  rw [blochDuhamelMul, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz,
    DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ (mem_ball_self one_pos),
    duhamelProduct_zero_apply, norm_mul,
    DiskBlochSpace.norm_eq_norm_zero_add_seminorm f,
    DiskBlochSpace.norm_eq_norm_zero_add_seminorm g]
  linarith [duhamel_weight_le_seminorms f g hz]

/-- Commutativity of `blochDuhamelMul`. -/
theorem blochDuhamelMul_comm (f g : DiskBlochSpace) :
    blochDuhamelMul f g = blochDuhamelMul g f :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by
    simp [hz, duhamelProduct_comm f.differentiableOn g.differentiableOn hz]

/-- Associativity of `blochDuhamelMul`. -/
theorem blochDuhamelMul_assoc (f g h : DiskBlochSpace) :
    blochDuhamelMul (blochDuhamelMul f g) h = blochDuhamelMul f (blochDuhamelMul g h) := by
  refine DiskBlochSpace.ext_on_ball fun z hz ↦ ?_
  have heqL : duhamelProduct (blochDuhamelMul f g) h z =
      duhamelProduct (duhamelProduct f g) h z := by
    have heq : EqOn (blochDuhamelMul f g : ℂ → ℂ) (duhamelProduct f g) (ball (0 : ℂ) 1) :=
      fun w hw ↦ blochDuhamelMul_apply_of_mem f g hw
    rw [duhamelProduct_def, duhamelProduct_def, heq (mem_ball_self one_pos)]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
    have hm : ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (mem_ball_zero_iff.mp hz)
        (segment_mem_closedBall hzcb hs).1
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hm, heq⟩)]
  have heqR : duhamelProduct f (blochDuhamelMul g h) z =
      duhamelProduct f (duhamelProduct g h) z := by
    rw [duhamelProduct_def, duhamelProduct_def, blochDuhamelMul_apply_of_mem g h hz]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
    have hm : (s : ℂ) * z ∈ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (mem_ball_zero_iff.mp hz)
        (segment_mem_closedBall hzcb hs).2
    rw [blochDuhamelMul_apply_of_mem g h hm]
  rw [blochDuhamelMul_apply_of_mem _ _ hz, blochDuhamelMul_apply_of_mem _ _ hz, heqL, heqR,
    duhamelProduct_assoc f.differentiableOn g.differentiableOn h.differentiableOn hz]

/-- Left unitality of `DiskBlochSpace.monomial 0` for `blochDuhamelMul`. -/
@[simp] lemma blochDuhamelMul_monomial_zero_left (f : DiskBlochSpace) :
    blochDuhamelMul (DiskBlochSpace.monomial 0) f = f :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by
    rw [blochDuhamelMul_apply_of_mem _ _ hz]
    have heq : EqOn (DiskBlochSpace.monomial 0 : ℂ → ℂ) 1 (ball (0 : ℂ) 1) := fun w hw ↦ by
      simp [DiskBlochSpace.monomial_apply_of_mem 0 hw]
    rw [duhamelProduct_def, heq (mem_ball_self one_pos), Pi.one_apply, one_mul]
    have h0 : ∫ s in (0 : ℝ)..1,
        z * deriv (DiskBlochSpace.monomial 0) (((1 - s : ℝ) : ℂ) * z) * f ((s : ℂ) * z) = 0 := by
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
      have hm : ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (mem_ball_zero_iff.mp hz)
          (segment_mem_closedBall hzcb hs).1
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hm, heq⟩)]
      simp
    rw [h0, zero_add]

/-- Right unitality of `DiskBlochSpace.monomial 0` for `blochDuhamelMul`. -/
@[simp] lemma blochDuhamelMul_monomial_zero_right (f : DiskBlochSpace) :
    blochDuhamelMul f (DiskBlochSpace.monomial 0) = f := by
  rw [blochDuhamelMul_comm, blochDuhamelMul_monomial_zero_left]

/-- Left additivity of `blochDuhamelMul`. -/
lemma blochDuhamelMul_add_left (f₁ f₂ g : DiskBlochSpace) :
    blochDuhamelMul (f₁ + f₂) g = blochDuhamelMul f₁ g + blochDuhamelMul f₂ g :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by
    simp only [blochDuhamelMul_apply_of_mem _ _ hz, DiskBlochSpace.add_apply]
    exact duhamelProduct_add_left f₁.differentiableOn f₂.differentiableOn g.differentiableOn hz

/-- Right additivity of `blochDuhamelMul`. -/
lemma blochDuhamelMul_add_right (f g₁ g₂ : DiskBlochSpace) :
    blochDuhamelMul f (g₁ + g₂) = blochDuhamelMul f g₁ + blochDuhamelMul f g₂ :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by
    simp only [blochDuhamelMul_apply_of_mem _ _ hz, DiskBlochSpace.add_apply]
    exact duhamelProduct_add_right f.differentiableOn g₁.differentiableOn g₂.differentiableOn hz

/-- Left `ℂ`-linearity of `blochDuhamelMul`. -/
lemma blochDuhamelMul_smul_left (c : ℂ) (f g : DiskBlochSpace) :
    blochDuhamelMul (c • f) g = c • blochDuhamelMul f g :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by
    simp only [blochDuhamelMul_apply_of_mem _ _ hz, DiskBlochSpace.smul_apply]
    exact duhamelProduct_smul_left c f.differentiableOn hz

/-- Right `ℂ`-linearity of `blochDuhamelMul`. -/
lemma blochDuhamelMul_smul_right (c : ℂ) (f g : DiskBlochSpace) :
    blochDuhamelMul f (c • g) = c • blochDuhamelMul f g :=
  DiskBlochSpace.ext_on_ball fun z hz ↦ by
    simp only [blochDuhamelMul_apply_of_mem _ _ hz, DiskBlochSpace.smul_apply]
    exact duhamelProduct_smul_right c f g z

/-- Monomial multiplication formula for `blochDuhamelMul`. -/
theorem blochDuhamelMul_monomial (m n : ℕ) :
    blochDuhamelMul (DiskBlochSpace.monomial m) (DiskBlochSpace.monomial n) =
      ((m.factorial * n.factorial : ℂ) / (m + n).factorial) •
        DiskBlochSpace.monomial (m + n) := by
  refine DiskBlochSpace.ext_on_ball fun z hz ↦ ?_
  rw [blochDuhamelMul_apply_of_mem _ _ hz, DiskBlochSpace.smul_apply,
    DiskBlochSpace.monomial_apply_of_mem _ hz, ← duhamelProduct_pow m n z,
    duhamelProduct_def, duhamelProduct_def,
    DiskBlochSpace.monomial_apply_of_mem m (mem_ball_self one_pos),
    DiskBlochSpace.monomial_apply_of_mem n hz]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hzcb : z ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hm1 : ((1 - s : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (mem_ball_zero_iff.mp hz)
      (segment_mem_closedBall hzcb hs).1
  have hm2 : (s : ℂ) * z ∈ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (mem_ball_zero_iff.mp hz)
      (segment_mem_closedBall hzcb hs).2
  have heqm : EqOn (DiskBlochSpace.monomial m : ℂ → ℂ) (· ^ m) (ball (0 : ℂ) 1) :=
    fun w hw ↦ DiskBlochSpace.monomial_apply_of_mem m hw
  rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hm1, heqm⟩),
    DiskBlochSpace.monomial_apply_of_mem n hm2]

/-- Continuous `ℂ`-bilinear Duhamel multiplication operator on `Complex.DiskBlochSpace`. -/
noncomputable def blochDuhamelMulCLM :
    DiskBlochSpace →L[ℂ] DiskBlochSpace →L[ℂ] DiskBlochSpace :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ blochDuhamelMul f g
          map_add' := fun g₁ g₂ ↦ blochDuhamelMul_add_right f g₁ g₂
          map_smul' := fun c g ↦ blochDuhamelMul_smul_right c f g }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ blochDuhamelMul_add_left f₁ f₂ g
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ blochDuhamelMul_smul_left c f g }
    1 fun f g ↦ by simpa using norm_blochDuhamelMul_le f g

@[simp, grind =] lemma blochDuhamelMulCLM_apply (f g : DiskBlochSpace) :
    blochDuhamelMulCLM f g = blochDuhamelMul f g := rfl

/-- Closure of `LittleBlochSpace` under the Duhamel product: for `f, g : LittleBlochSpace`,
`blochDuhamelMul f.toBloch g.toBloch` satisfies `SatisfiesLittleBloch`. -/
theorem satisfiesLittleBloch_duhamelProduct (f g : LittleBlochSpace) :
    SatisfiesLittleBloch (blochDuhamelMul f.toBloch g.toBloch) := by
  intro ε hε
  let M : ℝ := 8 * f.toBloch.seminorm * g.toBloch.seminorm + 1
  have hM : 0 < M := by
    have := mul_nonneg f.toBloch.seminorm_nonneg g.toBloch.seminorm_nonneg
    dsimp [M]; linarith
  let K_g : ℝ := ‖g 0‖ + 1
  let K_f : ℝ := ‖f 0‖ + 1
  have hKg : 0 < K_g := by dsimp [K_g]; positivity
  have hKf : 0 < K_f := by dsimp [K_f]; positivity
  obtain ⟨r₁, hr₁1, hr₁⟩ := f.satisfiesLittleBloch (ε / (3 * K_g)) (div_pos hε (by positivity))
  obtain ⟨r₂, hr₂1, hr₂⟩ := g.satisfiesLittleBloch (ε / (3 * K_f)) (div_pos hε (by positivity))
  let δ : ℝ := (ε / (6 * M)) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by positivity))
  refine ⟨max (1 - δ) (max r₁ r₂), max_lt (by linarith) (max_lt hr₁1 hr₂1), fun z hz hrz ↦ ?_⟩
  rw [blochDuhamelMul, DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz,
    deriv_duhamelProduct_eq f.toBloch.differentiableOn g.toBloch.differentiableOn hz]
  have htri : ‖(∫ s in (0 : ℝ)..1,
        z * deriv g.toBloch (((1 - s : ℝ) : ℂ) * z) * deriv f.toBloch ((s : ℂ) * z)) +
        g.toBloch 0 * deriv f.toBloch z + f.toBloch 0 * deriv g.toBloch z‖ ≤
      ‖∫ s in (0 : ℝ)..1,
        z * deriv g.toBloch (((1 - s : ℝ) : ℂ) * z) * deriv f.toBloch ((s : ℂ) * z)‖ +
        ‖g 0‖ * ‖deriv f.toBloch z‖ + ‖f 0‖ * ‖deriv g.toBloch z‖ := by
    have h1 := norm_add_le
      ((∫ s in (0 : ℝ)..1,
        z * deriv g.toBloch (((1 - s : ℝ) : ℂ) * z) * deriv f.toBloch ((s : ℂ) * z)) +
        g.toBloch 0 * deriv f.toBloch z) (f.toBloch 0 * deriv g.toBloch z)
    have h2 := norm_add_le
      (∫ s in (0 : ℝ)..1,
        z * deriv g.toBloch (((1 - s : ℝ) : ℂ) * z) * deriv f.toBloch ((s : ℂ) * z))
      (g.toBloch 0 * deriv f.toBloch z)
    have hm1 : ‖f.toBloch 0 * deriv g.toBloch z‖ = ‖f 0‖ * ‖deriv g.toBloch z‖ := norm_mul _ _
    have hm2 : ‖g.toBloch 0 * deriv f.toBloch z‖ = ‖g 0‖ * ‖deriv f.toBloch z‖ := norm_mul _ _
    linarith [h1, h2, hm1, hm2]
  have hu0 : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hu_le : 1 - ‖z‖ ≤ δ := by
    have : 1 - δ ≤ ‖z‖ := (le_max_left _ _).trans hrz
    linarith
  have hsqrt_le : Real.sqrt (1 - ‖z‖) ≤ ε / (6 * M) :=
    (Real.sqrt_le_sqrt hu_le).trans_eq (Real.sqrt_sq (by positivity))
  have hint_lt : (1 - ‖z‖ ^ 2) * ‖∫ s in (0 : ℝ)..1,
      z * deriv g.toBloch (((1 - s : ℝ) : ℂ) * z) * deriv f.toBloch ((s : ℂ) * z)‖ < ε / 3 := by
    have hbd := duhamel_deriv_integral_bound f.toBloch g.toBloch hz
    have hfac : 2 * (1 + ‖z‖) / (2 - ‖z‖) ≤ 4 := by
      rw [div_le_iff₀ (by linarith [mem_ball_zero_iff.mp hz])]
      linarith [mem_ball_zero_iff.mp hz]
    have hlog_bd := mul_log_inv_le_two_sqrt hu0
    have hlog_nonneg : 0 ≤ (1 - ‖z‖) * Real.log (1 / (1 - ‖z‖)) :=
      mul_nonneg hu0.le (Real.log_nonneg (one_le_one_div hu0 (by linarith [norm_nonneg z])))
    have hprod_le : (2 * (1 + ‖z‖) / (2 - ‖z‖)) * (1 - ‖z‖) * Real.log (1 / (1 - ‖z‖)) ≤
        8 * Real.sqrt (1 - ‖z‖) := by
      have h1 : (2 * (1 + ‖z‖) / (2 - ‖z‖)) * ((1 - ‖z‖) * Real.log (1 / (1 - ‖z‖))) ≤
          4 * (2 * Real.sqrt (1 - ‖z‖)) :=
        mul_le_mul hfac hlog_bd hlog_nonneg (by positivity)
      linarith
    have hsem_nn : 0 ≤ f.toBloch.seminorm * g.toBloch.seminorm :=
      mul_nonneg f.toBloch.seminorm_nonneg g.toBloch.seminorm_nonneg
    have hleM : 8 * f.toBloch.seminorm * g.toBloch.seminorm ≤ M := by dsimp [M]; linarith
    calc (1 - ‖z‖ ^ 2) * ‖∫ s in (0 : ℝ)..1,
          z * deriv g.toBloch (((1 - s : ℝ) : ℂ) * z) * deriv f.toBloch ((s : ℂ) * z)‖
        ≤ f.toBloch.seminorm * g.toBloch.seminorm * (8 * Real.sqrt (1 - ‖z‖)) :=
          hbd.trans (mul_le_mul_of_nonneg_left hprod_le hsem_nn)
      _ = (8 * f.toBloch.seminorm * g.toBloch.seminorm) * Real.sqrt (1 - ‖z‖) := by ring
      _ ≤ M * (ε / (6 * M)) := mul_le_mul hleM hsqrt_le (Real.sqrt_nonneg _) hM.le
      _ = ε / 6 := by field_simp [hM.ne']
      _ < ε / 3 := by linarith
  have ht1 : ‖g 0‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f.toBloch z‖) < ε / 3 := by
    have hr_le : r₁ ≤ ‖z‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hrz
    have hlt := mul_lt_mul_of_pos_left (hr₁ z hz hr_le) hKg
    have hle : ‖g 0‖ ≤ K_g := by dsimp [K_g]; linarith
    calc ‖g 0‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f.toBloch z‖)
        ≤ K_g * ((1 - ‖z‖ ^ 2) * ‖deriv f.toBloch z‖) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (one_sub_sq_pos_of_mem hz).le (norm_nonneg _))
      _ < K_g * (ε / (3 * K_g)) := hlt
      _ = ε / 3 := by field_simp [hKg.ne']
  have ht2 : ‖f 0‖ * ((1 - ‖z‖ ^ 2) * ‖deriv g.toBloch z‖) < ε / 3 := by
    have hr_le : r₂ ≤ ‖z‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hrz
    have hlt := mul_lt_mul_of_pos_left (hr₂ z hz hr_le) hKf
    have hle : ‖f 0‖ ≤ K_f := by dsimp [K_f]; linarith
    calc ‖f 0‖ * ((1 - ‖z‖ ^ 2) * ‖deriv g.toBloch z‖)
        ≤ K_f * ((1 - ‖z‖ ^ 2) * ‖deriv g.toBloch z‖) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (one_sub_sq_pos_of_mem hz).le (norm_nonneg _))
      _ < K_f * (ε / (3 * K_f)) := hlt
      _ = ε / 3 := by field_simp [hKf.ne']
  nlinarith [one_sub_sq_pos_of_mem hz]

/-- Duhamel product of two elements of `LittleBlochSpace`. -/
noncomputable def littleBlochDuhamelMul (f g : LittleBlochSpace) : LittleBlochSpace :=
  ⟨blochDuhamelMul f.toBloch g.toBloch, satisfiesLittleBloch_duhamelProduct f g⟩

/-- Definitional unfolding of `littleBlochDuhamelMul`. -/
lemma littleBlochDuhamelMul_def (f g : LittleBlochSpace) :
    (littleBlochDuhamelMul f g).toBloch = blochDuhamelMul f.toBloch g.toBloch := rfl

@[simp, grind =] lemma toBloch_littleBlochDuhamelMul (f g : LittleBlochSpace) :
    (littleBlochDuhamelMul f g).toBloch = blochDuhamelMul f.toBloch g.toBloch := rfl

/-- Pointwise evaluation of `littleBlochDuhamelMul f g` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] lemma littleBlochDuhamelMul_apply_of_mem (f g : LittleBlochSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    littleBlochDuhamelMul f g z = duhamelProduct f g z :=
  blochDuhamelMul_apply_of_mem f.toBloch g.toBloch hz

/-- Submultiplicativity `‖littleBlochDuhamelMul f g‖ ≤ ‖f‖ * ‖g‖` on `LittleBlochSpace`. -/
theorem norm_littleBlochDuhamelMul_le (f g : LittleBlochSpace) :
    ‖littleBlochDuhamelMul f g‖ ≤ ‖f‖ * ‖g‖ := by
  change ‖(littleBlochDuhamelMul f g).toBloch‖ ≤ ‖f.toBloch‖ * ‖g.toBloch‖
  rw [toBloch_littleBlochDuhamelMul]
  exact norm_blochDuhamelMul_le f.toBloch g.toBloch

/-- Commutativity of `littleBlochDuhamelMul`. -/
theorem littleBlochDuhamelMul_comm (f g : LittleBlochSpace) :
    littleBlochDuhamelMul f g = littleBlochDuhamelMul g f :=
  LittleBlochSpace.ext_toBloch (blochDuhamelMul_comm f.toBloch g.toBloch)

/-- Associativity of `littleBlochDuhamelMul`. -/
theorem littleBlochDuhamelMul_assoc (f g h : LittleBlochSpace) :
    littleBlochDuhamelMul (littleBlochDuhamelMul f g) h =
      littleBlochDuhamelMul f (littleBlochDuhamelMul g h) :=
  LittleBlochSpace.ext_toBloch (blochDuhamelMul_assoc f.toBloch g.toBloch h.toBloch)

/-- Left unitality of `LittleBlochSpace.monomial 0` for `littleBlochDuhamelMul`. -/
@[simp] lemma littleBlochDuhamelMul_monomial_zero_left (f : LittleBlochSpace) :
    littleBlochDuhamelMul (LittleBlochSpace.monomial 0) f = f :=
  LittleBlochSpace.ext_toBloch (by simp)

/-- Right unitality of `LittleBlochSpace.monomial 0` for `littleBlochDuhamelMul`. -/
@[simp] lemma littleBlochDuhamelMul_monomial_zero_right (f : LittleBlochSpace) :
    littleBlochDuhamelMul f (LittleBlochSpace.monomial 0) = f :=
  LittleBlochSpace.ext_toBloch (by simp)

/-- Monomial multiplication formula for `littleBlochDuhamelMul`. -/
theorem littleBlochDuhamelMul_monomial (m n : ℕ) :
    littleBlochDuhamelMul (LittleBlochSpace.monomial m) (LittleBlochSpace.monomial n) =
      ((m.factorial * n.factorial : ℂ) / (m + n).factorial) •
        LittleBlochSpace.monomial (m + n) :=
  LittleBlochSpace.ext_toBloch (by simp [blochDuhamelMul_monomial])

/-- Continuous `ℂ`-bilinear Duhamel multiplication operator on `LittleBlochSpace`. -/
noncomputable def littleBlochDuhamelMulCLM :
    LittleBlochSpace →L[ℂ] LittleBlochSpace →L[ℂ] LittleBlochSpace :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ littleBlochDuhamelMul f g
          map_add' := fun g₁ g₂ ↦ LittleBlochSpace.ext_toBloch (by
            simp [blochDuhamelMul_add_right])
          map_smul' := fun c g ↦ LittleBlochSpace.ext_toBloch (by
            simp [blochDuhamelMul_smul_right]) }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ LittleBlochSpace.ext_toBloch (by
        simp [blochDuhamelMul_add_left])
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ LittleBlochSpace.ext_toBloch (by
        simp [blochDuhamelMul_smul_left]) }
    1 fun f g ↦ by simpa using norm_littleBlochDuhamelMul_le f g

@[simp, grind =] lemma littleBlochDuhamelMulCLM_apply (f g : LittleBlochSpace) :
    littleBlochDuhamelMulCLM f g = littleBlochDuhamelMul f g := rfl

end Papers.arxiv_2512_05798
