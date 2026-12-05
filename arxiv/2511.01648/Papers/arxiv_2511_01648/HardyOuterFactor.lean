module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Kumar Keshari, Shubhankar Mandal,
   Avijit Pal, "Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and
   $G_{E(3;2;1,2)}$", arXiv:2511.01648, https://arxiv.org/abs/2511.01648. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.01648/README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import «Papers».arxiv_2511_01648.«SchurLFT»

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Hardy Inner–Outer Factorization, Outer Square Roots, and Boundary Schur Criterion

This module develops the single-variable $H^\infty(\mathbb{D})$ outer-factorization and radial
boundary-limit machinery needed in Section 5 of Keshari, Mandal, and Pal,
*Few maps in the rich structure for the domains $G_{E(3;3;1,1,1)}$ and $G_{E(3;2;1,2)}$*
(`arXiv:2511.01648`):

1. **Bounded holomorphic embedding into $H^\infty(\mathbb{D})$**: `toHInftyOfBounded` and
   boundary limit transfer (`hasRadialBoundaryLimitAt_toHInftyOfBounded`).
2. **Herglotz exponential representation & outer uniqueness**: `outer_eq_smul_exp_herglotz`,
   `outer_eq_of_ae_norm_eq` (two outer functions with equal boundary modulus a.e. on
   $\mathbb{T}$ and nonnegative real value at $0$ coincide), and `exists_outer_sqrt`
   (positive-at-zero outer square root $v_{1/2}$ with $v_{1/2}^2 = v$).
3. **Symmetric inner–outer factorization of a product**: `exists_balanced_factorization` factors
   any nonzero $d \in H^\infty(\mathbb{D})$ as $d = f_{12} f_{21}$ with $f_{21}$ outer,
   $f_{21}(0) > 0$, $\|f_{12}^*\| = \|f_{21}^*\|$ a.e. on $\mathbb{T}$, and
   $\|f_{12}^*\|^2 = \|f_{21}^*\|^2 = \|d^*\|$ a.e. on $\mathbb{T}$.
4. **Boundary $2 \times 2$ Schur criterion**: `matricialSchur2_of_ae_boundary_psd` deduces
   $F \in \mathcal{S}_1(\mathbb{C}^2, \mathbb{C}^2)$ from entrywise boundedness in $H^\infty$ and
   almost-everywhere boundary positivity of $I_2 - F^*(e^{2\pi i t}) F(e^{2\pi i t})$.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2511_01648

/-! ### 1. Embedding Bounded Holomorphic Functions into `HInftyBanachAlg` -/

/-- Embed a bounded holomorphic function on `unitDisc` into `Complex.HInftyBanachAlg unitDisc`. -/
def toHInftyOfBounded {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {M : ℝ}
    (hM : ∀ z ∈ unitDisc, ‖f z‖ ≤ M) : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
  Complex.toHInftyBanachAlg
    (Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨hf, max M 0, le_max_right _ _, fun z hz ↦ (hM z hz).trans (le_max_left _ _)⟩)

@[simp, grind =]
theorem toHInftyOfBounded_apply {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {M : ℝ}
    (hM : ∀ z ∈ unitDisc, ‖f z‖ ≤ M) (z : ball (0 : ℂ) 1) :
    (toHInftyOfBounded hf hM).1 z = f z.1 :=
  Complex.coe_toHInftyBanachAlg_apply _ z

theorem radialBoundaryValue_toHInftyOfBounded_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) {M : ℝ} (hM : ∀ z ∈ unitDisc, ‖f z‖ ≤ M)
    (t : UnitAddCircle) :
    ‖Complex.radialBoundaryValue (toHInftyOfBounded hf hM) t‖ ≤ max M 0 := by
  refine (Complex.norm_radialBoundaryValue_le_norm (toHInftyOfBounded hf hM) t).trans ?_
  exact (BoundedContinuousFunction.norm_le (le_max_right M 0)).mpr fun z ↦ by
    change ‖(toHInftyOfBounded hf hM).1 z‖ ≤ max M 0
    rw [toHInftyOfBounded_apply]
    exact (hM z.1 z.2).trans (le_max_left _ _)

/-! ### 2. Herglotz Representation, Outer Uniqueness, and Outer Square Roots -/

private lemma volume_eq_haarAddCircle' :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma continuous_integrable' {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mul_toCircle_mem_ball' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]; exact hr1

private noncomputable def poissonIntegralUnit' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : UnitAddCircle → E) (r : ℝ) (t : UnitAddCircle) : E :=
  ∫ s : UnitAddCircle,
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) • g s

private lemma integral_poissonKernel_unit' {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) = 1 := by
  rw [volume_eq_haarAddCircle']
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma poissonKernel_unit_nonneg' {w : ℂ} (hw : ‖w‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
  TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hw)

private lemma continuous_poissonKernel_unit' {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
    (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
      rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma integrable_poissonKernel_smul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : UnitAddCircle → E} (hg : Integrable g volume) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦
      poissonKernel 0 w (AddCircle.toCircle s : ℂ) • g s) volume := by
  have hK := continuous_poissonKernel_unit' hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma poissonKernel_unit_le' {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) ≤
      2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr1; have hr_pos : 0 < r := by linarith
  have hnum : ‖(AddCircle.toCircle s : ℂ) - 0‖ ^ 2 -
      ‖(r : ℂ) * (AddCircle.toCircle t : ℂ) - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]; dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t); set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]; change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖(AddCircle.toCircle s : ℂ) - 0 -
      ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show (AddCircle.toCircle s : ℂ) - (r : ℂ) * (AddCircle.toCircle t : ℂ) =
        (AddCircle.toCircle t : ℂ) * ((AddCircle.toCircle (s - t) : ℂ) - (r : ℂ)) by
      rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)], norm_mul, Circle.norm_coe, one_mul, ← hv_coe,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma setIntegral_closedBall_dyadic_decomp' {φ : UnitAddCircle → ℝ}
    (hφ : Integrable φ volume) (t : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), φ s =
      (∫ s in closedBall t h, φ s) +
        ∑ k ∈ Finset.range (N + 1),
          ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]

private lemma tendsto_poissonIntegralUnit_of_lebesgue' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : UnitAddCircle → E} (hg : Integrable g volume)
    {t : UnitAddCircle}
    (hleb : Tendsto (fun δ : ℝ ↦ ⨍ s in closedBall t δ, ‖g s - g t‖ ∂volume) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ poissonIntegralUnit' g r t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  let φ : UnitAddCircle → ℝ := fun s ↦ ‖g s - g t‖
  have hφ_int : Integrable φ volume := (hg.sub (integrable_const (g t))).norm
  have hφ_nn : ∀ s, 0 ≤ φ s := fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀; set ε : ℝ := ε₀ / 22; have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3); have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ∫ s in closedBall t δ, φ s ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have havg : ⨍ s in closedBall t δ, φ s ∂volume < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity)] at havg; linarith
  set Iφ : ℝ := ∫ s, φ s; have hIφ_nn : 0 ≤ Iφ := integral_nonneg hφ_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Iφ + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Iφ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Iφ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Iφ ≤ Iφ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  let w : ℂ := (r : ℂ) * (AddCircle.toCircle t : ℂ)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mul_toCircle_mem_ball' (by linarith) hr_hi t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)
  have hK_nn : ∀ s, 0 ≤ K s := poissonKernel_unit_nonneg' (mem_ball_zero_iff.mp hw_ball).le
  have hK_le : ∀ s, K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) := poissonKernel_unit_le' hr_half hr_hi t
  have hKφ_int : Integrable (fun s ↦ K s * φ s) volume :=
    integrable_poissonKernel_smul' hφ_int hw_ball
  have hpart_le : ∀ (S : Set UnitAddCircle) (c : ℝ), MeasurableSet S → (∀ s ∈ S, K s ≤ c) →
      ∫ s in S, K s * φ s ≤ c * ∫ s in S, φ s := fun S c hS hKc ↦ by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hKφ_int.integrableOn (hφ_int.const_mul _).integrableOn hS
      fun s hs ↦ mul_le_mul_of_nonneg_right (hKc s hs) (hφ_nn s)
  have hdist_le : dist (poissonIntegralUnit' g r t) (g t) ≤ ∫ s, K s * φ s := by
    rw [dist_eq_norm, poissonIntegralUnit']
    have hgt_eq : g t = ∫ s, K s • g t := by
      rw [integral_smul_const, integral_poissonKernel_unit' hw_ball, one_smul]
    conv_lhs => rw [hgt_eq, ← integral_sub (integrable_poissonKernel_smul' hg hw_ball)
      (integrable_poissonKernel_smul' (integrable_const (g t)) hw_ball)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro s; change ‖K s • g s - K s • g t‖ = K s * φ s
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hK_nn s)]
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat; have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  have hB0 : ∫ s in closedBall t h, K s * φ s ≤ 4 * ε :=
    (hpart_le _ (2 / h) measurableSet_closedBall fun s _ ↦ (hK_le s).trans (by
      rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)])).trans <|
      (mul_le_mul_of_nonneg_left (hball_le hh_pos (by linarith)) (by positivity)).trans_eq
        (by field_simp [hh_pos.ne']; ring)
  have hAk : ∀ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
        8 * (1 / 2 : ℝ) ^ k * ε := fun k hk ↦ by
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h1 := hpart_le (closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
      (2 * h / ((2 : ℝ) ^ k * h) ^ 2) (measurableSet_closedBall.diff measurableSet_closedBall)
      fun s hs ↦ (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa using hs.2)
        have : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
        nlinarith [sq_nonneg h]))
    have h2 : ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), φ s ≤
        2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
      (setIntegral_mono_set hφ_int.integrableOn (Eventually.of_forall hφ_nn)
        sdiff_subset.eventuallySubset).trans (hball_le (by positivity) (by nlinarith))
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [pow_succ', mul_pow, one_div, inv_pow]
    field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h), K s * φ s ≤
      16 * ε := by
    refine (Finset.sum_le_sum hAk).trans ?_
    rw [show ∑ k ∈ Finset.range (N + 1), 8 * (1 / 2 : ℝ) ^ k * ε =
      (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    nlinarith
  have hTail : ∫ s in (closedBall t ((2 : ℝ) ^ (N + 1) * h))ᶜ, K s * φ s ≤ ε :=
    (hpart_le _ (2 * h / η ^ 2) measurableSet_closedBall.compl fun s hs ↦
      (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa using hs))
        nlinarith [sq_nonneg h]))).trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
        (by positivity)).trans hh_tail
  rw [← integral_add_compl measurableSet_closedBall hKφ_int,
    setIntegral_closedBall_dyadic_decomp' hKφ_int t hh_pos.le N] at hdist_le
  dsimp [ε] at hB0 hsum_le hTail hdist_le; linarith

private theorem ae_tendsto_poissonIntegralUnit' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : UnitAddCircle → E} (hg : Integrable g volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ poissonIntegralUnit' g r t) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure UnitAddCircle)) hg.locallyIntegrable 1] with t ht
  exact tendsto_poissonIntegralUnit_of_lebesgue' hg
    (ht (fun _ : ℝ ↦ t) id tendsto_id (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
      mem_closedBall_self (by simp only [id_eq, one_mul]; exact le_of_lt hδ)))

/-- The Herglotz integral of an integrable real boundary function $u$ on $\mathbb{T}$. -/
def herglotzUnit (u : UnitAddCircle → ℝ) (w : ℂ) : ℂ :=
  ∫ s : UnitAddCircle,
    (((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ)

private lemma toCircle_sub_ne_zero' {w : ℂ} (hw : w ∈ unitDisc) (s : UnitAddCircle) :
    (AddCircle.toCircle s : ℂ) - w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hw

private lemma integrable_herglotzUnitIntegrand {u : UnitAddCircle → ℝ}
    (hu : Integrable u volume) {w : ℂ} (hw : w ∈ unitDisc) :
    Integrable (fun s : UnitAddCircle ↦
      (((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ))
      volume := by
  have hcont : Continuous fun s : UnitAddCircle ↦
      ((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w) :=
    ((continuous_subtype_val.comp AddCircle.continuous_toCircle).add continuous_const).div
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const)
      (toCircle_sub_ne_zero' hw)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact (hu.norm.const_mul M).mono'
    (hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM s (mem_univ s)) (norm_nonneg _))

private lemma herglotzUnit_zero (u : UnitAddCircle → ℝ) :
    herglotzUnit u 0 = ((∫ s : UnitAddCircle, u s : ℝ) : ℂ) := by
  dsimp only [herglotzUnit]
  simp_rw [add_zero, sub_zero, show ∀ s : UnitAddCircle,
    (AddCircle.toCircle s : ℂ) / (AddCircle.toCircle s : ℂ) = 1 from fun s ↦
      div_self fun h0 ↦ by have := congrArg Norm.norm h0; simp at this, one_mul]
  exact integral_ofReal

private lemma herglotzUnit_neg (u : UnitAddCircle → ℝ) (w : ℂ) :
    herglotzUnit (-u) w = -herglotzUnit u w := by
  dsimp only [herglotzUnit]
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Pi.neg_apply])

private lemma re_herglotzUnit {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {w : ℂ} (hw : w ∈ unitDisc) :
    (herglotzUnit u w).re =
      ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) * u s := by
  dsimp only [herglotzUnit]
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_herglotzUnitIntegrand hu hw)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change ((((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ)).re = _
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm, poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

private lemma differentiableOn_herglotzUnit {u : UnitAddCircle → ℝ} (hu : Integrable u volume) :
    DifferentiableOn ℂ (herglotzUnit u) unitDisc := by
  intro w₀ hw₀
  set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith [mem_unitDisc_iff.mp hw₀]
  have hball : ball w₀ ε ⊆ unitDisc := fun w hw ↦ by
    rw [mem_unitDisc_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_def]
  let F : ℂ → UnitAddCircle → ℂ := fun w s ↦
    (((AddCircle.toCircle s : ℂ) + w) / ((AddCircle.toCircle s : ℂ) - w)) * (u s : ℂ)
  let F' : ℂ → UnitAddCircle → ℂ := fun w s ↦
    (2 * (AddCircle.toCircle s : ℂ) / ((AddCircle.toCircle s : ℂ) - w) ^ 2) * (u s : ℂ)
  have hF' : AEStronglyMeasurable (F' w₀) volume :=
    (((continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)).div
      (((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub continuous_const).pow 2)
      fun s ↦ pow_ne_zero 2 (toCircle_sub_ne_zero' hw₀ s)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun s ↦ (2 / ε ^ 2) * ‖u s‖) (ball_mem_nhds w₀ hε)
    (by filter_upwards [ball_mem_nhds w₀ hε] with w hw
        exact (integrable_herglotzUnitIntegrand hu (hball hw)).aestronglyMeasurable)
    (integrable_herglotzUnitIntegrand hu hw₀) hF'
    (Eventually.of_forall fun s w hw ↦ by
      dsimp only [F']
      rw [norm_mul, norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one,
        Complex.norm_real]
      gcongr
      have h1 := mem_ball_iff_norm.mp hw
      have h2 := norm_sub_norm_le (AddCircle.toCircle s : ℂ) w
      have h3 := norm_le_norm_add_norm_sub' w w₀
      rw [Circle.norm_coe] at h2
      linarith [hε_def])
    (hu.norm.const_mul (2 / ε ^ 2))
    (Eventually.of_forall fun s w hw ↦
      ((((hasDerivAt_id' w).const_add (AddCircle.toCircle s : ℂ)).div
        ((hasDerivAt_id' w).const_sub (AddCircle.toCircle s : ℂ))
        (toCircle_sub_ne_zero' (hball hw) s)).mul_const (u s : ℂ)).congr_deriv (by ring))
    ).2.differentiableAt.differentiableWithinAt

private lemma ae_tendsto_re_herglotzUnit {u : UnitAddCircle → ℝ} (hu : Integrable u volume) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun r : ℝ ↦ (herglotzUnit u ((r : ℂ) * (AddCircle.toCircle t : ℂ))).re)
        (𝓝[<] (1 : ℝ)) (𝓝 (u t)) := by
  filter_upwards [ae_tendsto_poissonIntegralUnit' hu] with t ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hw : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ unitDisc := by
    rw [mem_unitDisc_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    exact hr1
  rw [re_herglotzUnit hu hw, poissonIntegralUnit']
  simp_rw [smul_eq_mul]

private lemma re_herglotzUnit_le {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) {w : ℂ} (hw : w ∈ unitDisc) :
    (herglotzUnit u w).re ≤ M := by
  rw [re_herglotzUnit hu hw]
  refine (integral_mono_ae (integrable_poissonKernel_smul' hu hw)
    ((continuous_integrable' (continuous_poissonKernel_unit' hw)).mul_const M)
    (hM.mono fun s hs ↦ mul_le_mul_of_nonneg_left hs
      (poissonKernel_unit_nonneg' (mem_unitDisc_iff.mp hw).le s))).trans_eq ?_
  rw [integral_mul_const, integral_poissonKernel_unit' hw, one_mul]

private lemma build_expHerglotz {u : UnitAddCircle → ℝ} (hu : Integrable u volume)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂volume, u s ≤ M) :
    ∃ v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      (∀ z : ball (0 : ℂ) 1, v.1 z = Complex.exp (herglotzUnit u z.1)) ∧
      ‖v‖ ≤ Real.exp M ∧
      (∀ᵐ t : UnitAddCircle ∂volume, ‖Complex.radialBoundaryValue v t‖ = Real.exp (u t)) ∧
      Complex.IsOuterElement v := by
  have hbound : ∀ w ∈ unitDisc, ‖Complex.exp (herglotzUnit u w)‖ ≤ Real.exp M :=
    fun w hw ↦ by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (re_herglotzUnit_le hu hM hw)
  let v := toHInftyOfBounded (differentiableOn_herglotzUnit hu).cexp hbound
  have hv_eval : ∀ z : ball (0 : ℂ) 1, v.1 z = Complex.exp (herglotzUnit u z.1) :=
    fun z ↦ toHInftyOfBounded_apply _ _ z
  have hv_bd : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue v t‖ = Real.exp (u t) := by
    filter_upwards [Complex.fatouRadialLimitProperty v, ae_tendsto_re_herglotzUnit hu]
      with t ⟨_, hL⟩ hH
    have hlim1 : Tendsto (fun r : ℝ ↦
        ‖Complex.bcfZeroExtend v.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖Complex.radialBoundaryValue v t‖) := by
      rw [hL.radialBoundaryValue_eq]
      exact tendsto_norm.comp (Complex.hasRadialBoundaryLimitAt_iff.mp hL)
    refine tendsto_nhds_unique hlim1
      ((Real.continuous_exp.continuousAt.tendsto.comp hH).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hw : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ unitDisc := by
      rw [mem_unitDisc_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact hr1
    simp only [Function.comp_def, Complex.bcfZeroExtend_of_mem v.1 hw, hv_eval ⟨_, hw⟩,
      Complex.norm_exp]
  have hlog_ae :
      (fun t : UnitAddCircle ↦ Real.log ‖Complex.radialBoundaryValue v t‖) =ᵐ[volume] u :=
    hv_bd.mono fun t ht ↦ by dsimp only; rw [ht, Real.log_exp]
  refine ⟨v, hv_eval, (BoundedContinuousFunction.norm_le (Real.exp_pos M).le).mpr fun z ↦ by
      change ‖v.1 z‖ ≤ Real.exp M; rw [hv_eval z]; exact hbound z.1 z.2, hv_bd, ?_⟩
  rw [Complex.isOuterElement_iff]
  refine ⟨fun z ↦ by rw [hv_eval z]; exact Complex.exp_ne_zero _,
    Complex.fatouRadialLimitProperty v,
    hv_bd.mono fun t ht ↦ norm_pos_iff.mp (by rw [ht]; exact Real.exp_pos _),
    hu.congr hlog_ae.symm, ?_⟩
  rw [hv_eval ⟨0, zero_mem_unitDisc⟩, Complex.norm_exp, Real.log_exp, herglotzUnit_zero,
    Complex.ofReal_re, integral_congr_ae hlog_ae]

private lemma norm_le_exp_re_herglotzUnit_of_outer
    {v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hv : Complex.IsOuterElement v)
    {w : ℂ} (hw : w ∈ unitDisc) :
    ‖v.1 ⟨w, hw⟩‖ ≤
      Real.exp (herglotzUnit (fun t ↦ Real.log ‖Complex.radialBoundaryValue v t‖) w).re := by
  obtain ⟨_, _, _, hu_int, _⟩ := Complex.isOuterElement_iff.mp hv
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖Complex.radialBoundaryValue v t‖
  set M : ℝ := max 1 ‖v‖
  have hM1 : 1 ≤ M := le_max_left _ _
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let un : ℕ → UnitAddCircle → ℝ :=
    fun n t ↦ Real.log (max ‖Complex.radialBoundaryValue v t‖ (ε n))
  have hun_int : ∀ n, Integrable (un n) volume := fun n ↦ by
    have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
    refine (integrable_const (max |Real.log (ε n)| |Real.log M|)).mono'
      ((Real.measurable_log.comp_aemeasurable
        ((Complex.integrable_radialBoundaryValue_hInfty
            v).aestronglyMeasurable.norm.aemeasurable.max
          aemeasurable_const)).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    have hhi : max ‖Complex.radialBoundaryValue v t‖ (ε n) ≤ M := max_le
      ((Complex.norm_radialBoundaryValue_le_norm v t).trans (le_max_right _ _))
      ((inv_le_one_of_one_le₀ (by linarith)).trans hM1)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans
        ((neg_abs_le _).trans (Real.log_le_log hε0 (le_max_right _ _))),
      (Real.log_le_log (hε0.trans_le (le_max_right _ _)) hhi).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hstep : ∀ n, ‖v.1 ⟨w, hw⟩‖ ≤ Real.exp (herglotzUnit (un n) w).re := fun n ↦ by
    have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
    obtain ⟨Fn, hFn_eval, _, hFn_bd, _⟩ := build_expHerglotz (hun_int n).neg
      (M := -Real.log (ε n)) (Eventually.of_forall fun _ ↦
        neg_le_neg (Real.log_le_log hε0 (le_max_right _ _)))
    have hprod_le1 : ‖v * Fn‖ ≤ 1 :=
      Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le zero_le_one <| by
        filter_upwards [Complex.fatouRadialLimitProperty v, Complex.fatouRadialLimitProperty Fn,
          hFn_bd] with t ⟨_, hLv⟩ ⟨_, hLF⟩ hF_eq
        rw [(hLv.mul hLF).radialBoundaryValue_eq, norm_mul, ← hLv.radialBoundaryValue_eq,
          ← hLF.radialBoundaryValue_eq, hF_eq, Pi.neg_apply, Real.exp_neg,
          Real.exp_log (hε0.trans_le (le_max_right _ _))]
        exact (mul_inv_le_iff₀ (hε0.trans_le (le_max_right _ _))).mpr
          (by rw [one_mul]; exact le_max_left _ _)
    have hval := (BoundedContinuousFunction.norm_coe_le_norm (v * Fn).1 ⟨w, hw⟩).trans hprod_le1
    change ‖v.1 ⟨w, hw⟩ * Fn.1 ⟨w, hw⟩‖ ≤ 1 at hval
    rw [norm_mul, hFn_eval ⟨w, hw⟩, herglotzUnit_neg, Complex.norm_exp, Complex.neg_re,
      Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at hval
    exact hval
  have hkernel_bound : ∃ C : ℝ, ∀ s : UnitAddCircle,
      ‖poissonKernel 0 w (AddCircle.toCircle s : ℂ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_poissonKernel_unit' hw).continuousOn)
    exact ⟨C, fun s ↦ hC s (mem_univ s)⟩
  obtain ⟨CK, hCK⟩ := hkernel_bound
  have htend : Tendsto (fun n ↦ (herglotzUnit (un n) w).re) atTop
      (𝓝 (herglotzUnit u w).re) := by
    have hrew : (fun n ↦ (herglotzUnit (un n) w).re) =
        fun n ↦ ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) * un n s :=
      funext fun n ↦ re_herglotzUnit (hun_int n) hw
    rw [hrew, re_herglotzUnit hu_int hw]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun s ↦ CK * max |Real.log M| |u s|)
      (fun n ↦ (integrable_poissonKernel_smul' (hun_int n) hw).aestronglyMeasurable)
      (((integrable_const |Real.log M|).sup hu_int.abs).const_mul CK)
      (fun n ↦ ?_) ?_
    · filter_upwards [(Complex.isOuterElement_iff.mp hv).2.2.1] with s hs0
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hCK s) ?_ (abs_nonneg _)
        ((abs_nonneg _).trans (hCK s))
      have hε0 : 0 < ε n := inv_pos.mpr (by positivity)
      have hhi : un n s ≤ Real.log M :=
        Real.log_le_log (hε0.trans_le (le_max_right _ _))
          (max_le ((Complex.norm_radialBoundaryValue_le_norm v s).trans (le_max_right _ _))
            ((inv_le_one_of_one_le₀ (by linarith)).trans hM1))
      have hlo : u s ≤ un n s :=
        Real.log_le_log (norm_pos_iff.mpr hs0) (le_max_left _ _)
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans hlo),
        hhi.trans ((le_abs_self _).trans (le_max_left _ _))⟩
    · filter_upwards [(Complex.isOuterElement_iff.mp hv).2.2.1] with s hs0
      have hpos : 0 < ‖Complex.radialBoundaryValue v s‖ := norm_pos_iff.mpr hs0
      refine Tendsto.const_mul _ ((Real.continuousAt_log hpos.ne').tendsto.comp ?_)
      have h0 : Tendsto ε atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : ∀ᶠ n in atTop, max ‖Complex.radialBoundaryValue v s‖ (ε n) =
          ‖Complex.radialBoundaryValue v s‖ := by
        filter_upwards [h0.eventually (gt_mem_nhds hpos)] with n hn
        exact max_eq_left hn.le
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact ge_of_tendsto (Real.continuous_exp.continuousAt.tendsto.comp htend)
    (Eventually.of_forall hstep)

/-- Every outer element $v \in H^\infty(\mathbb{D})$ has the Herglotz exponential representation
$v(z) = \eta \exp(H_{\log \|v^*\|}(z))$ for a unimodular constant $\eta \in \mathbb{T}$. -/
theorem outer_eq_smul_exp_herglotz {v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv : Complex.IsOuterElement v) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ z : ball (0 : ℂ) 1,
      v.1 z = η * Complex.exp
        (herglotzUnit (fun t ↦ Real.log ‖Complex.radialBoundaryValue v t‖) z.1) := by
  obtain ⟨hv_ne, _, _, hu_int, hv0_eq⟩ := Complex.isOuterElement_iff.mp hv
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖Complex.radialBoundaryValue v t‖
  let CMap : ℂ → ℂ := fun w ↦
    Complex.bcfZeroExtend v.1 w / Complex.exp (herglotzUnit u w)
  have hC0 : ‖CMap 0‖ = 1 := by
    dsimp only [CMap]
    rw [norm_div, Complex.bcfZeroExtend_of_mem v.1 zero_mem_unitDisc, herglotzUnit_zero,
      Complex.norm_exp, Complex.ofReal_re, ← hv0_eq,
      Real.exp_log (norm_pos_iff.mpr (hv_ne ⟨0, zero_mem_unitDisc⟩)),
      div_self (norm_pos_iff.mpr (hv_ne ⟨0, zero_mem_unitDisc⟩)).ne']
  have hC_diff : DifferentiableOn ℂ CMap unitDisc :=
    v.2.div (differentiableOn_herglotzUnit hu_int).cexp fun _ _ ↦ Complex.exp_ne_zero _
  have hC_max : IsMaxOn (norm ∘ CMap) unitDisc 0 := fun w hw ↦ by
    change ‖CMap w‖ ≤ ‖CMap 0‖
    rw [hC0]
    dsimp only [CMap]
    rw [norm_div, Complex.norm_exp, div_le_one (Real.exp_pos _)]
    have h1 := norm_le_exp_re_herglotzUnit_of_outer hv hw
    rwa [Complex.bcfZeroExtend_of_mem v.1 hw]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hC_diff zero_mem_unitDisc hC_max
  refine ⟨CMap 0, hC0, fun z ↦ ?_⟩
  have hz := hconst z.2
  dsimp only [Function.const_apply, CMap] at hz
  rw [Complex.bcfZeroExtend_of_mem v.1 z.2] at hz
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp hz

/-- **Uniqueness of normalized outer functions**: if $v_1, v_2 \in H^\infty(\mathbb{D})$ are outer
with $\|v_1^*\| = \|v_2^*\|$ almost everywhere on $\mathbb{T}$ and $v_1(0), v_2(0) \ge 0$, then
$v_1 = v_2$. -/
theorem outer_eq_of_ae_norm_eq {v₁ v₂ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv₁ : Complex.IsOuterElement v₁) (hv₂ : Complex.IsOuterElement v₂)
    (hbd : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue v₁ t‖ = ‖Complex.radialBoundaryValue v₂ t‖)
    (h0₁ : 0 ≤ (v₁.1 ⟨0, zero_mem_unitDisc⟩).re ∧ (v₁.1 ⟨0, zero_mem_unitDisc⟩).im = 0)
    (h0₂ : 0 ≤ (v₂.1 ⟨0, zero_mem_unitDisc⟩).re ∧ (v₂.1 ⟨0, zero_mem_unitDisc⟩).im = 0) :
    v₁ = v₂ := by
  obtain ⟨η₁, hη₁, hrep₁⟩ := outer_eq_smul_exp_herglotz hv₁
  obtain ⟨η₂, hη₂, hrep₂⟩ := outer_eq_smul_exp_herglotz hv₂
  have hu_ae : (fun t ↦ Real.log ‖Complex.radialBoundaryValue v₁ t‖) =ᵐ[volume]
      (fun t ↦ Real.log ‖Complex.radialBoundaryValue v₂ t‖) :=
    hbd.mono fun t ht ↦ by dsimp only; rw [ht]
  have hH_eq : ∀ w : ℂ,
      herglotzUnit (fun t ↦ Real.log ‖Complex.radialBoundaryValue v₁ t‖) w =
        herglotzUnit (fun t ↦ Real.log ‖Complex.radialBoundaryValue v₂ t‖) w := fun w ↦ by
    dsimp only [herglotzUnit]
    refine integral_congr_ae (hu_ae.mono fun t ht ↦ ?_)
    dsimp only at ht ⊢
    rw [ht]
  have hpos_real (v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
      (h0 : 0 ≤ (v.1 ⟨0, zero_mem_unitDisc⟩).re ∧ (v.1 ⟨0, zero_mem_unitDisc⟩).im = 0) :
      v.1 ⟨0, zero_mem_unitDisc⟩ = ‖v.1 ⟨0, zero_mem_unitDisc⟩‖ := by
    have hnorm_eq : ‖v.1 ⟨0, zero_mem_unitDisc⟩‖ = (v.1 ⟨0, zero_mem_unitDisc⟩).re := by
      rw [Complex.norm_def, Complex.normSq_apply, h0.2, mul_zero, add_zero,
        Real.sqrt_mul_self h0.1]
    rw [hnorm_eq]
    exact Complex.ext rfl h0.2
  have hη_eq : η₁ = η₂ := by
    have h1 := hrep₁ ⟨0, zero_mem_unitDisc⟩
    have h2 := hrep₂ ⟨0, zero_mem_unitDisc⟩
    rw [hH_eq 0] at h1
    have hpos1 := hpos_real v₁ h0₁
    have hpos2 := hpos_real v₂ h0₂
    have hnorm_e : ‖Complex.exp
        (herglotzUnit (fun t ↦ Real.log ‖Complex.radialBoundaryValue v₂ t‖) 0)‖ =
        ‖v₁.1 ⟨0, zero_mem_unitDisc⟩‖ := by
      have := congrArg Norm.norm h1
      rw [norm_mul, hη₁, one_mul] at this
      exact this.symm
    have hnorm_e2 : ‖Complex.exp
        (herglotzUnit (fun t ↦ Real.log ‖Complex.radialBoundaryValue v₂ t‖) 0)‖ =
        ‖v₂.1 ⟨0, zero_mem_unitDisc⟩‖ := by
      have := congrArg Norm.norm h2
      rw [norm_mul, hη₂, one_mul] at this
      exact this.symm
    have hv12_0 : v₁.1 ⟨0, zero_mem_unitDisc⟩ = v₂.1 ⟨0, zero_mem_unitDisc⟩ := by
      rw [hpos1, hpos2, ← hnorm_e, hnorm_e2]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (by rw [← h1, ← h2, hv12_0])
  apply Subtype.ext
  ext z
  rw [hrep₁ z, hrep₂ z, hη_eq, hH_eq z.1]

/-- Every outer element $v \in H^\infty(\mathbb{D})$ with $v(0) \ge 0$ admits an outer square root
$w \in H^\infty(\mathbb{D})$ with $w(0) \ge 0$, $w^2 = v$, and $\|w^*\|^2 = \|v^*\|$ a.e. on
$\mathbb{T}$. -/
theorem exists_outer_sqrt {v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hv : Complex.IsOuterElement v)
    (h0 : 0 ≤ (v.1 ⟨0, zero_mem_unitDisc⟩).re ∧ (v.1 ⟨0, zero_mem_unitDisc⟩).im = 0) :
    ∃ w : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Complex.IsOuterElement w ∧
      (0 ≤ (w.1 ⟨0, zero_mem_unitDisc⟩).re ∧ (w.1 ⟨0, zero_mem_unitDisc⟩).im = 0) ∧
      w * w = v ∧
      (∀ᵐ t : UnitAddCircle ∂volume,
        ‖Complex.radialBoundaryValue w t‖ ^ 2 = ‖Complex.radialBoundaryValue v t‖) := by
  obtain ⟨η, hη, hrep⟩ := outer_eq_smul_exp_herglotz hv
  obtain ⟨_, _, hv_bd_nz, hu_int, _⟩ := Complex.isOuterElement_iff.mp hv
  let u : UnitAddCircle → ℝ := fun t ↦ Real.log ‖Complex.radialBoundaryValue v t‖
  have hη1 : η = 1 := by
    have hv0 := hrep ⟨0, zero_mem_unitDisc⟩
    rw [herglotzUnit_zero, ← Complex.ofReal_exp] at hv0
    have hnorm0 : ‖v.1 ⟨0, zero_mem_unitDisc⟩‖ = Real.exp (∫ s : UnitAddCircle, u s) := by
      have := congrArg Norm.norm hv0
      rwa [norm_mul, hη, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at this
    have hv0_eq : v.1 ⟨0, zero_mem_unitDisc⟩ = Real.exp (∫ s : UnitAddCircle, u s) := by
      rw [← hnorm0]
      have hre : ‖v.1 ⟨0, zero_mem_unitDisc⟩‖ = (v.1 ⟨0, zero_mem_unitDisc⟩).re := by
        rw [Complex.norm_def, Complex.normSq_apply, h0.2, mul_zero, add_zero,
          Real.sqrt_mul_self h0.1]
      rw [hre]
      exact Complex.ext rfl h0.2
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (by rw [← hv0, hv0_eq, one_mul])
  let u2 : UnitAddCircle → ℝ := fun t ↦ u t / 2
  have hu2_int : Integrable u2 volume := hu_int.div_const 2
  have hu2_hi : ∀ᵐ s : UnitAddCircle ∂volume, u2 s ≤ Real.log (max 1 ‖v‖) / 2 := by
    filter_upwards [hv_bd_nz] with s hs0
    dsimp only [u2, u]
    have hlog : Real.log ‖Complex.radialBoundaryValue v s‖ ≤ Real.log (max 1 ‖v‖) :=
      Real.log_le_log (norm_pos_iff.mpr hs0)
        ((Complex.norm_radialBoundaryValue_le_norm v s).trans (le_max_right _ _))
    linarith
  obtain ⟨w, hw_eval, _, hw_bd, hw_outer⟩ := build_expHerglotz hu2_int hu2_hi
  have hH_div2 : ∀ z : ℂ, herglotzUnit u2 z = herglotzUnit u z / 2 := fun z ↦ by
    dsimp only [herglotzUnit, u2]
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    push_cast
    ring
  refine ⟨w, hw_outer, ?_, ?_, ?_⟩
  · rw [hw_eval ⟨0, zero_mem_unitDisc⟩, herglotzUnit_zero, Complex.exp_ofReal_re,
      Complex.exp_ofReal_im]
    exact ⟨(Real.exp_pos _).le, rfl⟩
  · apply Subtype.ext
    ext z
    change w.1 z * w.1 z = v.1 z
    rw [hw_eval z, hrep z, hη1, one_mul, hH_div2 z.1, ← Complex.exp_add, add_halves]
  · filter_upwards [hw_bd, hv_bd_nz] with t hwt hvt
    rw [hwt]
    dsimp only [u2, u]
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (norm_pos_iff.mpr hvt)]

/-- **Symmetric inner–outer factorization of a nonzero $H^\infty(\mathbb{D})$ function**:
every nonzero $d \in H^\infty(\mathbb{D})$ factors as $d = f_{12} f_{21}$ with $f_{21}$ outer,
$f_{21}(0) > 0$, $\|f_{12}^*\| = \|f_{21}^*\|$ a.e. on $\mathbb{T}$, and
$\|f_{12}^*\|^2 = \|f_{21}^*\|^2 = \|d^*\|$ a.e. on $\mathbb{T}$. -/
theorem exists_balanced_factorization {d : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hd : d ≠ 0) :
    ∃ f₁₂ f₂₁ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Complex.IsOuterElement f₂₁ ∧
      (0 ≤ (f₂₁.1 ⟨0, zero_mem_unitDisc⟩).re ∧ (f₂₁.1 ⟨0, zero_mem_unitDisc⟩).im = 0) ∧
      f₁₂ * f₂₁ = d ∧
      (∀ᵐ t : UnitAddCircle ∂volume,
        ‖Complex.radialBoundaryValue f₁₂ t‖ = ‖Complex.radialBoundaryValue f₂₁ t‖) ∧
      (∀ᵐ t : UnitAddCircle ∂volume,
        ‖Complex.radialBoundaryValue f₁₂ t‖ ^ 2 = ‖Complex.radialBoundaryValue d t‖ ∧
          ‖Complex.radialBoundaryValue f₂₁ t‖ ^ 2 = ‖Complex.radialBoundaryValue d t‖) := by
  obtain ⟨C, v₀, hC_in, hv₀_out, hd_fac⟩ := Complex.exists_inner_outer_mul_eq hd
  let z₀ : ball (0 : ℂ) 1 := ⟨0, zero_mem_unitDisc⟩
  have hv₀_ne : v₀.1 z₀ ≠ 0 := hv₀_out.apply_ne_zero z₀
  have hv₀_pos : 0 < ‖v₀.1 z₀‖ := norm_pos_iff.mpr hv₀_ne
  let ζ : ℂ := starRingEnd ℂ (v₀.1 z₀) / (‖v₀.1 z₀‖ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hv₀_pos.le,
      div_self hv₀_pos.ne']
  let ζ_inv : ℂ := (v₀.1 z₀) / (‖v₀.1 z₀‖ : ℂ)
  have hζ_inv_norm : ‖ζ_inv‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv₀_pos.le, div_self hv₀_pos.ne']
  have hζ_mul : ζ_inv * ζ = 1 := by
    dsimp only [ζ_inv, ζ]
    rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← sq]
    push_cast
    exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv₀_pos.ne'))
  let v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := ζ • v₀
  let φ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := ζ_inv • C
  have hv_out : Complex.IsOuterElement v := by
    rw [Complex.isOuterElement_iff] at hv₀_out ⊢
    obtain ⟨hne, hrad, hae_nz, hint, h0eq⟩ := hv₀_out
    have hv_bd : ∀ᵐ t : UnitAddCircle ∂volume,
        Complex.radialBoundaryValue v t = ζ * Complex.radialBoundaryValue v₀ t := by
      filter_upwards [hrad] with t ⟨L, hL⟩
      have hL' : Complex.HasRadialBoundaryLimitAt v t (ζ * L) := hL.smul ζ
      rw [hL'.radialBoundaryValue_eq, hL.radialBoundaryValue_eq]
    refine ⟨fun z ↦ mul_ne_zero (norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)) (hne z),
      hrad.mono fun t ⟨L, hL⟩ ↦ ⟨ζ * L, hL.smul ζ⟩,
      ?_, ?_, ?_⟩
    · filter_upwards [hv_bd, hae_nz] with t ht hnz
      rw [ht]
      exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)) hnz
    · refine hint.congr (hv_bd.mono fun t ht ↦ ?_)
      dsimp only
      rw [ht, norm_mul, hζ_norm, one_mul]
    · have hvz : v.1 z₀ = ζ * v₀.1 z₀ := rfl
      change Real.log ‖v.1 z₀‖ = _
      rw [hvz, norm_mul, hζ_norm, one_mul, h0eq]
      refine integral_congr_ae (hv_bd.mono fun t ht ↦ ?_)
      dsimp only
      rw [ht, norm_mul, hζ_norm, one_mul]
  have hv0_pos_re : 0 ≤ (v.1 z₀).re ∧ (v.1 z₀).im = 0 := by
    have hvz : v.1 z₀ = ‖v₀.1 z₀‖ := by
      have hvz0 : v.1 z₀ = ζ * v₀.1 z₀ := rfl
      rw [hvz0, mul_comm]
      dsimp only [ζ]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      have hne : (‖v₀.1 z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀_pos.ne'
      field_simp [hne]
    rw [hvz]
    simp [hv₀_pos.le]
  have hφ_in : Complex.IsInnerElement φ := by
    have hsmul : φ = algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) ζ_inv * C := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsmul]
    exact (Complex.isInnerElement_algebraMap hζ_inv_norm).mul hC_in
  obtain ⟨f₂₁, hf₂₁_out, hf₂₁_0, hf₂₁_sq, hf₂₁_bd⟩ := exists_outer_sqrt hv_out hv0_pos_re
  let f₁₂ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := φ * f₂₁
  have hfac_d : f₁₂ * f₂₁ = d := by
    dsimp only [f₁₂, φ, v]
    calc (ζ_inv • C) * f₂₁ * f₂₁
        = (ζ_inv • C) * (f₂₁ * f₂₁) := by rw [mul_assoc]
      _ = (ζ_inv • C) * (ζ • v₀) := by rw [hf₂₁_sq]
      _ = (ζ_inv * ζ) • (C * v₀) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = d := by rw [hζ_mul, one_smul, ← hd_fac]
  have hφ_bd_one : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue φ t‖ = 1 := by
    filter_upwards [Complex.isInnerElement_iff.mp hφ_in |>.2] with t ⟨L, hL, hL1⟩
    rw [hL.radialBoundaryValue_eq, hL1]
  have hf12_bd_norm : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue f₁₂ t‖ = ‖Complex.radialBoundaryValue f₂₁ t‖ := by
    filter_upwards [Complex.fatouRadialLimitProperty φ, Complex.fatouRadialLimitProperty f₂₁,
      hφ_bd_one] with t ⟨_, hLφ⟩ ⟨_, hLf⟩ hφ1
    dsimp only [f₁₂]
    rw [(hLφ.mul hLf).radialBoundaryValue_eq, norm_mul, ← hLφ.radialBoundaryValue_eq, hφ1,
      one_mul, ← hLf.radialBoundaryValue_eq]
  have hf_bd_sq : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.radialBoundaryValue f₁₂ t‖ ^ 2 = ‖Complex.radialBoundaryValue d t‖ ∧
        ‖Complex.radialBoundaryValue f₂₁ t‖ ^ 2 = ‖Complex.radialBoundaryValue d t‖ := by
    filter_upwards [hf12_bd_norm, hf₂₁_bd, Complex.fatouRadialLimitProperty φ,
      Complex.fatouRadialLimitProperty v, hφ_bd_one] with t h12 h21 ⟨_, hLφ⟩ ⟨_, hLv⟩ hφ1
    have hd_eq_φv : d = φ * v := by
      rw [← hfac_d, ← hf₂₁_sq]
      dsimp only [f₁₂]
      ring
    have hvd : ‖Complex.radialBoundaryValue d t‖ = ‖Complex.radialBoundaryValue v t‖ := by
      rw [hd_eq_φv, (hLφ.mul hLv).radialBoundaryValue_eq, norm_mul, ← hLφ.radialBoundaryValue_eq,
        hφ1, one_mul, ← hLv.radialBoundaryValue_eq]
    rw [h12, h21, hvd]
    exact ⟨rfl, rfl⟩
  exact ⟨f₁₂, f₂₁, hf₂₁_out, hf₂₁_0, hfac_d, hf12_bd_norm, hf_bd_sq⟩

/-! ### 3. Boundary Positivity Criterion for $2 \times 2$ Matricial Schur Functions -/

/-- If $F : \mathbb{D} \to M_2(\mathbb{C})$ has bounded holomorphic entries
$F_{ij} \in H^\infty(\mathbb{D})$ and satisfies the $2 \times 2$ defect inequalities
$1 - \|F_{00}^*(t)\|^2 - \|F_{01}^*(t)\|^2 \ge 0$,
$1 - \|F_{10}^*(t)\|^2 - \|F_{11}^*(t)\|^2 \ge 0$, and
$(1 - \|F_{00}^*(t)\|^2 - \|F_{10}^*(t)\|^2)(1 - \|F_{01}^*(t)\|^2 - \|F_{11}^*(t)\|^2) -
\|\overline{F_{00}^*(t)} F_{01}^*(t) + \overline{F_{10}^*(t)} F_{11}^*(t)\|^2 \ge 0$
for almost every $t \in \mathbb{T}$, then $\|F(\lambda)\| \le 1$ for all
$\lambda \in \mathbb{D}$. -/
theorem norm_le_one_of_ae_boundary_defect2 {F : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hhol : ∀ i j : Fin 2, DifferentiableOn ℂ (fun w ↦ F w i j) unitDisc)
    {M : ℝ} (hM : ∀ i j : Fin 2, ∀ w ∈ unitDisc, ‖F w i j‖ ≤ M)
    (hae : ∀ᵐ t : UnitAddCircle ∂volume,
      let b00 := Complex.radialBoundaryValue (toHInftyOfBounded (hhol 0 0) (hM 0 0)) t
      let b01 := Complex.radialBoundaryValue (toHInftyOfBounded (hhol 0 1) (hM 0 1)) t
      let b10 := Complex.radialBoundaryValue (toHInftyOfBounded (hhol 1 0) (hM 1 0)) t
      let b11 := Complex.radialBoundaryValue (toHInftyOfBounded (hhol 1 1) (hM 1 1)) t
      0 ≤ 1 - ‖b00‖ ^ 2 - ‖b10‖ ^ 2 ∧
      0 ≤ 1 - ‖b01‖ ^ 2 - ‖b11‖ ^ 2 ∧
      0 ≤ (1 - ‖b00‖ ^ 2 - ‖b10‖ ^ 2) * (1 - ‖b01‖ ^ 2 - ‖b11‖ ^ 2) -
        ‖starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11‖ ^ 2) :
    ∀ w ∈ unitDisc, ‖F w‖ ≤ 1 := by
  intro w hw
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let u0 : ℂ := v.ofLp 0
  let u1 : ℂ := v.ofLp 1
  let y0 : ℂ → ℂ := fun z ↦ F z 0 0 * u0 + F z 0 1 * u1
  let y1 : ℂ → ℂ := fun z ↦ F z 1 0 * u0 + F z 1 1 * u1
  have hy0_hol : DifferentiableOn ℂ y0 unitDisc :=
    ((hhol 0 0).mul (differentiableOn_const _)).add ((hhol 0 1).mul (differentiableOn_const _))
  have hy1_hol : DifferentiableOn ℂ y1 unitDisc :=
    ((hhol 1 0).mul (differentiableOn_const _)).add ((hhol 1 1).mul (differentiableOn_const _))
  set B : ℝ := (max M 0) * (‖u0‖ + ‖u1‖)
  have hy0_bd : ∀ z ∈ unitDisc, ‖y0 z‖ ≤ B := fun z hz ↦ by
    dsimp only [y0, B]
    calc ‖F z 0 0 * u0 + F z 0 1 * u1‖
        ≤ ‖F z 0 0 * u0‖ + ‖F z 0 1 * u1‖ := norm_add_le _ _
      _ = ‖F z 0 0‖ * ‖u0‖ + ‖F z 0 1‖ * ‖u1‖ := by rw [norm_mul, norm_mul]
      _ ≤ (max M 0) * ‖u0‖ + (max M 0) * ‖u1‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right ((hM 0 0 z hz).trans (le_max_left _ _)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right ((hM 0 1 z hz).trans (le_max_left _ _)) (norm_nonneg _))
      _ = (max M 0) * (‖u0‖ + ‖u1‖) := by ring
  have hy1_bd : ∀ z ∈ unitDisc, ‖y1 z‖ ≤ B := fun z hz ↦ by
    dsimp only [y1, B]
    calc ‖F z 1 0 * u0 + F z 1 1 * u1‖
        ≤ ‖F z 1 0 * u0‖ + ‖F z 1 1 * u1‖ := norm_add_le _ _
      _ = ‖F z 1 0‖ * ‖u0‖ + ‖F z 1 1‖ * ‖u1‖ := by rw [norm_mul, norm_mul]
      _ ≤ (max M 0) * ‖u0‖ + (max M 0) * ‖u1‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right ((hM 1 0 z hz).trans (le_max_left _ _)) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right ((hM 1 1 z hz).trans (le_max_left _ _)) (norm_nonneg _))
      _ = (max M 0) * (‖u0‖ + ‖u1‖) := by ring
  let Y0 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyOfBounded hy0_hol hy0_bd
  let Y1 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyOfBounded hy1_hol hy1_bd
  let F00 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyOfBounded (hhol 0 0) (hM 0 0)
  let F01 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyOfBounded (hhol 0 1) (hM 0 1)
  let F10 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyOfBounded (hhol 1 0) (hM 1 0)
  let F11 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyOfBounded (hhol 1 1) (hM 1 1)
  have hY0_eq : Y0 = u0 • F00 + u1 • F01 := Subtype.ext <| by
    ext z
    change y0 z.1 = u0 * F z.1 0 0 + u1 * F z.1 0 1
    dsimp only [y0]
    ring
  have hY1_eq : Y1 = u0 • F10 + u1 • F11 := Subtype.ext <| by
    ext z
    change y1 z.1 = u0 * F z.1 1 0 + u1 * F z.1 1 1
    dsimp only [y1]
    ring
  have hcomb : ∀ c0 c1 : ℂ, ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤ 1 →
      ‖c0 • Y0 + c1 • Y1‖ ≤ ‖v‖ := fun c0 c1 hc ↦ by
    refine Complex.norm_hInfty_le_of_ae_norm_radialBoundaryValue_le (norm_nonneg v) ?_
    filter_upwards [hae,
      Complex.fatouRadialLimitProperty F00, Complex.fatouRadialLimitProperty F01,
      Complex.fatouRadialLimitProperty F10, Complex.fatouRadialLimitProperty F11,
      Complex.fatouRadialLimitProperty Y0, Complex.fatouRadialLimitProperty Y1]
      with t ⟨hd0, hd1, hdet⟩ ⟨_, hL00⟩ ⟨_, hL01⟩ ⟨_, hL10⟩ ⟨_, hL11⟩ ⟨_, hLY0⟩ ⟨_, hLY1⟩
    have hY0_bd_val : Complex.radialBoundaryValue Y0 t =
        u0 * Complex.radialBoundaryValue F00 t + u1 * Complex.radialBoundaryValue F01 t := by
      have hlim := (hL00.smul u0).add (hL01.smul u1)
      rw [← hY0_eq] at hlim
      rw [hlim.radialBoundaryValue_eq, hL00.radialBoundaryValue_eq, hL01.radialBoundaryValue_eq]
    have hY1_bd_val : Complex.radialBoundaryValue Y1 t =
        u0 * Complex.radialBoundaryValue F10 t + u1 * Complex.radialBoundaryValue F11 t := by
      have hlim := (hL10.smul u0).add (hL11.smul u1)
      rw [← hY1_eq] at hlim
      rw [hlim.radialBoundaryValue_eq, hL10.radialBoundaryValue_eq, hL11.radialBoundaryValue_eq]
    have hcomb_bd : Complex.radialBoundaryValue (c0 • Y0 + c1 • Y1) t =
        c0 * Complex.radialBoundaryValue Y0 t + c1 * Complex.radialBoundaryValue Y1 t := by
      have hlim := (hLY0.smul c0).add (hLY1.smul c1)
      rw [hlim.radialBoundaryValue_eq, hLY0.radialBoundaryValue_eq, hLY1.radialBoundaryValue_eq]
    rw [hcomb_bd]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp ?_
    set w0 : ℂ := Complex.radialBoundaryValue Y0 t
    set w1 : ℂ := Complex.radialBoundaryValue Y1 t
    have hcs : ‖c0 * w0 + c1 * w1‖ ^ 2 ≤
        (‖c0‖ ^ 2 + ‖c1‖ ^ 2) * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) := by
      have hid : (‖c0‖ ^ 2 + ‖c1‖ ^ 2) * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) -
          ‖c0 * w0 + c1 * w1‖ ^ 2 =
          ‖c0 * starRingEnd ℂ w1 - c1 * starRingEnd ℂ w0‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im]
        ring
      linarith [sq_nonneg ‖c0 * starRingEnd ℂ w1 - c1 * starRingEnd ℂ w0‖]
    set b00 := Complex.radialBoundaryValue F00 t
    set b01 := Complex.radialBoundaryValue F01 t
    set b10 := Complex.radialBoundaryValue F10 t
    set b11 := Complex.radialBoundaryValue F11 t
    have hquad_nonneg : 0 ≤ (‖u0‖ ^ 2 + ‖u1‖ ^ 2) -
        (‖u0 * b00 + u1 * b01‖ ^ 2 + ‖u0 * b10 + u1 * b11‖ ^ 2) := by
      have hexp : (‖u0‖ ^ 2 + ‖u1‖ ^ 2) -
          (‖u0 * b00 + u1 * b01‖ ^ 2 + ‖u0 * b10 + u1 * b11‖ ^ 2) =
          (1 - ‖b00‖ ^ 2 - ‖b10‖ ^ 2) * ‖u0‖ ^ 2 +
            (1 - ‖b01‖ ^ 2 - ‖b11‖ ^ 2) * ‖u1‖ ^ 2 -
            2 * (starRingEnd ℂ u0 * u1 *
              (starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11)).re := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hre_le : (starRingEnd ℂ u0 * u1 *
          (starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11)).re ≤
          ‖u0‖ * ‖u1‖ * ‖starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11‖ := by
        calc (starRingEnd ℂ u0 * u1 *
              (starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11)).re
            ≤ ‖starRingEnd ℂ u0 * u1 *
                (starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11)‖ := Complex.re_le_norm _
          _ = ‖u0‖ * ‖u1‖ * ‖starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11‖ := by
              rw [norm_mul, norm_mul, Complex.norm_conj]
      set p0 : ℝ := 1 - ‖b00‖ ^ 2 - ‖b10‖ ^ 2
      set p1 : ℝ := 1 - ‖b01‖ ^ 2 - ‖b11‖ ^ 2
      set q : ℝ := ‖starRingEnd ℂ b00 * b01 + starRingEnd ℂ b10 * b11‖
      have hp0 : 0 ≤ p0 := hd0
      have hp1 : 0 ≤ p1 := hd1
      have hq2 : q ^ 2 ≤ p0 * p1 := by linarith
      have hdet_ineq : 2 * (‖u0‖ * ‖u1‖ * q) ≤ p0 * ‖u0‖ ^ 2 + p1 * ‖u1‖ ^ 2 := by
        by_cases hp0_zero : p0 = 0
        · have hq0 : q = 0 := sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg q))
          rw [hp0_zero, hq0]
          nlinarith [sq_nonneg ‖u1‖]
        · have hp0_pos : 0 < p0 := lt_of_le_of_ne hp0 (Ne.symm hp0_zero)
          have hsq : 0 ≤ (p0 * ‖u0‖ - q * ‖u1‖) ^ 2 + (p0 * p1 - q ^ 2) * ‖u1‖ ^ 2 :=
            add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
          nlinarith
      linarith
    have hv_sq : ‖v‖ ^ 2 = ‖u0‖ ^ 2 + ‖u1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hw_sq_le : ‖w0‖ ^ 2 + ‖w1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hY0_bd_val, hY1_bd_val, hv_sq]
      linarith
    calc ‖c0 * w0 + c1 * w1‖ ^ 2
        ≤ (‖c0‖ ^ 2 + ‖c1‖ ^ 2) * (‖w0‖ ^ 2 + ‖w1‖ ^ 2) := hcs
      _ ≤ 1 * ‖v‖ ^ 2 :=
          mul_le_mul hc hw_sq_le (by positivity) zero_le_one
      _ = ‖v‖ ^ 2 := one_mul _
  have hnorm_Fv : ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (F w)) v‖ ^ 2 =
      ‖y0 w‖ ^ 2 + ‖y1 w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y0, y1, u0,
      u1]
  rw [hnorm_Fv]
  by_cases hR0 : ‖y0 w‖ ^ 2 + ‖y1 w‖ ^ 2 = 0
  · rw [hR0]
    exact sq_nonneg ‖v‖
  · set R : ℝ := Real.sqrt (‖y0 w‖ ^ 2 + ‖y1 w‖ ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hR0))
    have hR_sq : R ^ 2 = ‖y0 w‖ ^ 2 + ‖y1 w‖ ^ 2 := Real.sq_sqrt (by positivity)
    let c0 : ℂ := starRingEnd ℂ (y0 w) / (R : ℂ)
    let c1 : ℂ := starRingEnd ℂ (y1 w) / (R : ℂ)
    have hc_sum : ‖c0‖ ^ 2 + ‖c1‖ ^ 2 ≤ 1 := by
      dsimp only [c0, c1]
      rw [norm_div, norm_div, Complex.norm_conj, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le]
      have hne : R ≠ 0 := hR_pos.ne'
      calc (‖y0 w‖ / R) ^ 2 + (‖y1 w‖ / R) ^ 2
          = (‖y0 w‖ ^ 2 + ‖y1 w‖ ^ 2) / R ^ 2 := by ring
        _ = R ^ 2 / R ^ 2 := by rw [hR_sq]
        _ ≤ 1 := (div_self (pow_ne_zero 2 hne)).le
    have hval := (BoundedContinuousFunction.norm_coe_le_norm (c0 • Y0 + c1 • Y1).1 ⟨w, hw⟩).trans
      (hcomb c0 c1 hc_sum)
    have heval : (c0 • Y0 + c1 • Y1).1 ⟨w, hw⟩ = (R : ℂ) := by
      change c0 * y0 w + c1 * y1 w = (R : ℂ)
      dsimp only [c0, c1]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, Complex.conj_mul', Complex.conj_mul']
      norm_cast
      rw [← hR_sq]
      field_simp [hR_pos.ne']
    rw [heval, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hval
    rw [← hR_sq]
    exact pow_le_pow_left₀ hR_pos.le hval 2

end Papers.arxiv_2511_01648
