module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enzo Ferreira Tomaz Silva, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Multivariable Extremum Seeking
   Unit-Vector Control Design", arXiv:2504.07251 (v1), https://arxiv.org/abs/2504.07251. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07251.AveragingAndOptimization
public import Papers.arxiv_2504_07251.LMIControllerDesign
public import Papers.arxiv_2504_07251.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Closed-Loop Sliding-Window Extremum Seeking Convergence

Practical finite-time and exponential convergence for multivariable extremum seeking unit-vector
control (`arXiv:2504.07251v1`) using a causal sliding-window period-averaged gradient estimator
`gradEstWindowAvg`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sliding-window gradient estimator**: `gradEstWindowAvg`, `gradEstWindowAvg_def`,
  `gradEstWindowAvg_apply`, `norm_demodM_le`, `abs_quadMap_sub_le_general`,
  `continuous_gradEst_along`, `continuous_gradEstWindowAvg`, `gradEstWindowAvg_const`,
  `norm_gradEstWindowAvg_sub_le`.
- **Unit-vector perturbation estimate**: `norm_unitVectorPhi_sub_le`.
- **Practical convergence**: `thm_1_practical_convergence`.

## Source correspondence

`root.tex`:
- Section 3.2 (`\label{thm:1}` repaired, `\label{eq:theta_desigualdades}`,
  `\label{eq:y_desigualdades}`): `gradEstWindowAvg`, `norm_gradEstWindowAvg_sub_le`,
  `thm_1_practical_convergence`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2504_07251

/-! ### 1. Sliding-Window Period-Averaged Gradient Estimator -/

section WindowAveragedEstimator

/-- Causal sliding-window period average of the demodulated gradient estimate over
$[t - 2\pi / \omega, t]$, clamping pre-initialization times $s < 0$ to $\hat{\theta}(0)$. -/
def gradEstWindowAvg {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : ℝ → EuclideanSpace ℝ (Fin n))
    (a : Fin n → ℝ) (k : Fin n → ℕ) (ω t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (ω / (2 * Real.pi)) • ∫ s in (t - 2 * Real.pi / ω)..t,
    gradEst qStar thetaStar H (thetaHat (max s 0)) a (fun r ↦ (k r : ℝ) * ω) s

theorem gradEstWindowAvg_def {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : ℝ → EuclideanSpace ℝ (Fin n))
    (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ) :
    gradEstWindowAvg qStar thetaStar H thetaHat a k ω = fun t ↦ (ω / (2 * Real.pi)) •
      ∫ s in (t - 2 * Real.pi / ω)..t,
        gradEst qStar thetaStar H (thetaHat (max s 0)) a (fun r ↦ (k r : ℝ) * ω) s := rfl

@[simp, grind =]
theorem gradEstWindowAvg_apply {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (thetaHat : ℝ → EuclideanSpace ℝ (Fin n))
    (a : Fin n → ℝ) (k : Fin n → ℕ) (ω t : ℝ) :
    gradEstWindowAvg qStar thetaStar H thetaHat a k ω t = (ω / (2 * Real.pi)) •
      ∫ s in (t - 2 * Real.pi / ω)..t,
        gradEst qStar thetaStar H (thetaHat (max s 0)) a (fun r ↦ (k r : ℝ) * ω) s := rfl

/-- Euclidean norm bound on the demodulation vector $M(t)$. -/
theorem norm_demodM_le {n : ℕ} (a omegaVec : Fin n → ℝ) (t : ℝ) :
    ‖demodM a omegaVec t‖ ≤ Real.sqrt (∑ i, (2 / a i) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [demodM_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)

/-- Difference bound for the quadratic static map `quadMap` without symmetry assumptions on `H`. -/
theorem abs_quadMap_sub_le_general {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    |quadMap qStar thetaStar H θ₁ - quadMap qStar thetaStar H θ₂| ≤
      (1 / 2 : ℝ) * ‖θ₁ - θ₂‖ * ‖H.toEuclideanLin.toContinuousLinearMap‖ *
        (‖θ₁ - thetaStar‖ + ‖θ₂ - thetaStar‖) := by
  set u₁ := θ₁ - thetaStar
  set u₂ := θ₂ - thetaStar
  have hsub : u₁ - u₂ = θ₁ - θ₂ := by simp only [u₁, u₂]; abel
  have hid : ⟪u₁, H.toEuclideanLin u₁⟫_ℝ - ⟪u₂, H.toEuclideanLin u₂⟫_ℝ =
      ⟪u₁ - u₂, H.toEuclideanLin u₁⟫_ℝ + ⟪u₂, H.toEuclideanLin (u₁ - u₂)⟫_ℝ := by
    have h1 : ⟪u₁ - u₂, H.toEuclideanLin u₁⟫_ℝ =
        ⟪u₁, H.toEuclideanLin u₁⟫_ℝ - ⟪u₂, H.toEuclideanLin u₁⟫_ℝ := inner_sub_left _ _ _
    have h2 : ⟪u₂, H.toEuclideanLin (u₁ - u₂)⟫_ℝ =
        ⟪u₂, H.toEuclideanLin u₁⟫_ℝ - ⟪u₂, H.toEuclideanLin u₂⟫_ℝ :=
      (congrArg (⟪u₂, ·⟫_ℝ) (map_sub H.toEuclideanLin u₁ u₂)).trans (inner_sub_right _ _ _)
    linarith
  have hq : quadMap qStar thetaStar H θ₁ - quadMap qStar thetaStar H θ₂ =
      (1 / 2 : ℝ) * (⟪θ₁ - θ₂, H.toEuclideanLin u₁⟫_ℝ + ⟪u₂, H.toEuclideanLin (θ₁ - θ₂)⟫_ℝ) := by
    rw [quadMap_apply, quadMap_apply, ← hsub]
    have hdiff : (qStar + (1 / 2 : ℝ) * ⟪u₁, H.toEuclideanLin u₁⟫_ℝ) -
        (qStar + (1 / 2 : ℝ) * ⟪u₂, H.toEuclideanLin u₂⟫_ℝ) =
        (1 / 2 : ℝ) * (⟪u₁, H.toEuclideanLin u₁⟫_ℝ - ⟪u₂, H.toEuclideanLin u₂⟫_ℝ) := by ring
    rw [hdiff, hid, hsub]
  set hL := H.toEuclideanLin.toContinuousLinearMap
  have hb1 : |⟪θ₁ - θ₂, H.toEuclideanLin u₁⟫_ℝ| ≤ ‖θ₁ - θ₂‖ * (‖hL‖ * ‖u₁‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hL.le_opNorm u₁) (norm_nonneg _)
  have hb2 : |⟪u₂, H.toEuclideanLin (θ₁ - θ₂)⟫_ℝ| ≤ ‖u₂‖ * (‖hL‖ * ‖θ₁ - θ₂‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hL.le_opNorm (θ₁ - θ₂)) (norm_nonneg _)
  rw [hq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |⟪θ₁ - θ₂, H.toEuclideanLin u₁⟫_ℝ + ⟪u₂, H.toEuclideanLin (θ₁ - θ₂)⟫_ℝ|
      ≤ (1 / 2 : ℝ) *
          (|⟪θ₁ - θ₂, H.toEuclideanLin u₁⟫_ℝ| + |⟪u₂, H.toEuclideanLin (θ₁ - θ₂)⟫_ℝ|) := by
        gcongr; exact abs_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (‖θ₁ - θ₂‖ * (‖hL‖ * ‖u₁‖) + ‖u₂‖ * (‖hL‖ * ‖θ₁ - θ₂‖)) := by
        gcongr
    _ = (1 / 2 : ℝ) * ‖θ₁ - θ₂‖ * ‖hL‖ * (‖u₁‖ + ‖u₂‖) := by ring

/-- Global continuity of the clamped demodulated gradient integrand whenever `thetaHat` is
continuous on $[0, \infty)$. -/
theorem continuous_gradEst_along {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) {thetaHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (htheta : ContinuousOn thetaHat (Ici 0)) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ) :
    Continuous (fun s ↦ gradEst qStar thetaStar H (thetaHat (max s 0)) a
      (fun r ↦ (k r : ℝ) * ω) s) := by
  have hc_clamp : Continuous (fun s : ℝ ↦ thetaHat (max s 0)) :=
    htheta.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hc_arg : Continuous (fun s : ℝ ↦ thetaHat (max s 0) + ditherS a (fun r ↦ (k r : ℝ) * ω) s) :=
    hc_clamp.add (continuous_ditherS a _)
  have hc_map : Continuous (fun s : ℝ ↦
      quadMap qStar thetaStar H (thetaHat (max s 0) + ditherS a (fun r ↦ (k r : ℝ) * ω) s)) := by
    simp_rw [quadMap_apply]
    refine continuous_const.add (continuous_const.mul ?_)
    exact (hc_arg.sub continuous_const).inner
      (H.toEuclideanLin.toContinuousLinearMap.continuous.comp (hc_arg.sub continuous_const))
  simp_rw [gradEst_apply]
  exact hc_map.smul (continuous_demodM a _)

/-- Continuity of `gradEstWindowAvg` in time $t$ whenever `thetaHat` is continuous on $[0, \infty)$.
-/
theorem continuous_gradEstWindowAvg {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) {thetaHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (htheta : ContinuousOn thetaHat (Ici 0)) (a : Fin n → ℝ) (k : Fin n → ℕ) (ω : ℝ) :
    Continuous (gradEstWindowAvg qStar thetaStar H thetaHat a k ω) := by
  set f : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ gradEst qStar thetaStar H (thetaHat (max s 0)) a (fun r ↦ (k r : ℝ) * ω) s
  have hf : Continuous f := continuous_gradEst_along qStar thetaStar H htheta a k ω
  have hint : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦ hf.intervalIntegrable a b
  have hprim : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, f s) :=
    intervalIntegral.continuous_primitive hint 0
  have hsplit : ∀ t : ℝ, (∫ s in (t - 2 * Real.pi / ω)..t, f s) =
      (∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..(t - 2 * Real.pi / ω), f s := fun t ↦
    (intervalIntegral.integral_interval_sub_left (hint 0 t) (hint 0 (t - 2 * Real.pi / ω))).symm
  rw [gradEstWindowAvg_def]
  change Continuous fun t ↦ (ω / (2 * Real.pi)) • ∫ s in (t - 2 * Real.pi / ω)..t, f s
  simp_rw [hsplit]
  exact (hprim.sub (hprim.comp (continuous_id.sub continuous_const))).const_smul
    (ω / (2 * Real.pi))

/-- At any constant parameter estimate $\theta_0$, `gradEstWindowAvg` recovers the exact true
gradient $H(\theta_0 - \theta^*)$ for every $t \in \mathbb{R}$. -/
theorem gradEstWindowAvg_const {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (θ₀ : EuclideanSpace ℝ (Fin n))
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    gradEstWindowAvg qStar thetaStar H (fun _ ↦ θ₀) a k ω t =
      H.toEuclideanLin (θ₀ - thetaStar) := by
  set T : ℝ := 2 * Real.pi / ω
  set omegaVec : Fin n → ℝ := fun r ↦ (k r : ℝ) * ω
  set f : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ gradEst qStar thetaStar H θ₀ a omegaVec s
  have hper : Function.Periodic f T := periodic_gradEst qStar thetaStar H θ₀ a k hω.ne'
  have hint_eq : ∫ s in (t - T)..t, f s = ∫ s in (0 : ℝ)..T, f s := by
    simpa only [sub_add_cancel, zero_add] using hper.intervalIntegral_add_eq (t - T) 0
  have hf_cont : Continuous f :=
    continuous_gradEst_along qStar thetaStar H continuousOn_const a k ω
  ext i
  rw [gradEstWindowAvg_apply]
  change ((ω / (2 * Real.pi)) • ∫ s in (t - T)..t, f s) i = _
  rw [hint_eq, PiLp.smul_apply, smul_eq_mul]
  have hproj : (∫ s in (0 : ℝ)..T, f s) i = ∫ s in (0 : ℝ)..T, f s i :=
    ((EuclideanSpace.proj i (𝕜 := ℝ)).intervalIntegral_comp_comm
      (hf_cont.intervalIntegrable (μ := volume) 0 T)).symm
  rw [hproj, show ω / (2 * Real.pi) = T⁻¹ by simp only [T]; field_simp [hω.ne']]
  exact periodAverage_gradEst hω rfl hk hH qStar thetaStar θ₀ ha i

private lemma continuousOn_of_lipschitzOn_Icc {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {L t : ℝ} (hL : 0 ≤ L) (hlip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ‖f b - f a‖ ≤ L * (b - a)) :
    ContinuousOn f (Icc 0 t) := by
  let Lnn : NNReal := ⟨L, hL⟩
  have hLnn : ENNReal.ofReal L = (Lnn : ENNReal) := ENNReal.ofReal_coe_nnreal (p := Lnn)
  refine LipschitzOnWith.continuousOn (K := Lnn) fun a ha b hb ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm (f a)]
  have hbd : ‖f a - f b‖ ≤ L * dist a b := by
    rcases le_total a b with hab | hba
    · rw [norm_sub_rev, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hlip a b ha.1 hab hb.2
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hlip b a hb.1 hba ha.2
  exact (ENNReal.ofReal_le_ofReal hbd).trans_eq (by rw [ENNReal.ofReal_mul hL, hLnn])

private lemma continuousOn_of_lipschitzOn_Ici {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ a b, 0 ≤ a → a ≤ b → ‖f b - f a‖ ≤ L * (b - a)) :
    ContinuousOn f (Ici 0) := by
  let Lnn : NNReal := ⟨L, hL⟩
  have hLnn : ENNReal.ofReal L = (Lnn : ENNReal) := ENNReal.ofReal_coe_nnreal (p := Lnn)
  refine LipschitzOnWith.continuousOn (K := Lnn) fun x hx y hy ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm (f x)]
  have hbd : ‖f x - f y‖ ≤ L * dist x y := by
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hlip x y hx hxy
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hlip y x hy hyx
  exact (ENNReal.ofReal_le_ofReal hbd).trans_eq (by rw [ENNReal.ofReal_mul hL, hLnn])

/-- Quantitative $O(1/\omega)$ window-averaging error estimate: if $\hat{\theta}$ is
$L$-Lipschitz on $[0, t]$ and satisfies $\|\hat{\theta}(r) - \theta^*\| \le R$ for all
$r \in [0, t]$, then
$\|\mathrm{gradEstWindowAvg}(\hat{\theta})(t) - H(\hat{\theta}(t) - \theta^*)\| \le
\frac{2\pi M_{\mathrm{norm}} \|H\|_{\mathrm{op}} L (R + \|a\|)}{\omega}$. -/
theorem norm_gradEstWindowAvg_sub_le {n : ℕ} (qStar : ℝ) (thetaStar : EuclideanSpace ℝ (Fin n))
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (thetaHat : ℝ → EuclideanSpace ℝ (Fin n))
    {a : Fin n → ℝ} (ha : ∀ i, a i ≠ 0) {k : Fin n → ℕ} (hk : IsNonResonantFreqs k)
    {ω L R t : ℝ} (hω : 0 < ω) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (htheta_lip : ∀ a' b', 0 ≤ a' → a' ≤ b' → b' ≤ t → ‖thetaHat b' - thetaHat a'‖ ≤ L * (b' - a'))
    (htheta_bdd : ∀ r ∈ Icc 0 t, ‖thetaHat r - thetaStar‖ ≤ R) :
    ‖gradEstWindowAvg qStar thetaStar H thetaHat a k ω t -
        H.toEuclideanLin (thetaHat t - thetaStar)‖ ≤
      (2 * Real.pi * Real.sqrt (∑ i, (2 / a i) ^ 2) *
          ‖H.toEuclideanLin.toContinuousLinearMap‖ * L * (R + Real.sqrt (∑ i, a i ^ 2))) / ω := by
  set T : ℝ := 2 * Real.pi / ω
  have hT : 0 < T := div_pos Real.two_pi_pos hω
  set omegaVec : Fin n → ℝ := fun r ↦ (k r : ℝ) * ω
  set M_norm : ℝ := Real.sqrt (∑ i, (2 / a i) ^ 2)
  set aNorm : ℝ := Real.sqrt (∑ i, a i ^ 2)
  set hH_op : ℝ := ‖H.toEuclideanLin.toContinuousLinearMap‖
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans (htheta_bdd t ⟨ht, le_rfl⟩)
  rw [← gradEstWindowAvg_const qStar thetaStar hH (thetaHat t) ha hk hω t]
  set f₁ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ gradEst qStar thetaStar H (thetaHat (max s 0)) a omegaVec s
  set f₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ gradEst qStar thetaStar H (thetaHat t) a omegaVec s
  have hc_Icc : ContinuousOn thetaHat (Icc 0 t) := continuousOn_of_lipschitzOn_Icc hL htheta_lip
  have hc_f1 : ContinuousOn f₁ (Icc (t - T) t) := by
    have hcomp : ContinuousOn (fun s ↦ thetaHat (max s 0)) (Icc (t - T) t) :=
      hc_Icc.comp (continuous_id.max continuous_const).continuousOn fun s hs ↦
        ⟨le_max_right s 0, max_le hs.2 ht⟩
    have harg : ContinuousOn (fun s ↦ thetaHat (max s 0) + ditherS a omegaVec s) (Icc (t - T) t) :=
      hcomp.add (continuous_ditherS a omegaVec).continuousOn
    have hmap : ContinuousOn (fun s ↦
        quadMap qStar thetaStar H (thetaHat (max s 0) + ditherS a omegaVec s)) (Icc (t - T) t) := by
      simp_rw [quadMap_apply]
      refine continuousOn_const.add (continuousOn_const.mul ?_)
      exact (harg.sub continuousOn_const).inner
        (H.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn
          (harg.sub continuousOn_const))
    exact hmap.smul (continuous_demodM a omegaVec).continuousOn
  have hc_f2 : Continuous f₂ :=
    continuous_gradEst_along qStar thetaStar H continuousOn_const a k ω
  have hi1 : IntervalIntegrable f₁ volume (t - T) t :=
    hc_f1.intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable f₂ volume (t - T) t := hc_f2.intervalIntegrable (t - T) t
  have hsub_int : gradEstWindowAvg qStar thetaStar H thetaHat a k ω t -
      gradEstWindowAvg qStar thetaStar H (fun _ ↦ thetaHat t) a k ω t =
      (ω / (2 * Real.pi)) • ∫ s in (t - T)..t, (f₁ s - f₂ s) := by
    simp only [gradEstWindowAvg_apply]
    rw [← smul_sub, ← intervalIntegral.integral_sub hi1 hi2]
  rw [hsub_int, norm_smul, Real.norm_of_nonneg (div_pos hω Real.two_pi_pos).le]
  have hpt : ∀ s ∈ uIoc (t - T) t, ‖f₁ s - f₂ s‖ ≤ M_norm * hH_op * L * (R + aNorm) * T := by
    intro s hs
    rw [uIoc_of_le (by linarith)] at hs
    have hs_mem : max s 0 ∈ Icc 0 t := ⟨le_max_right s 0, max_le hs.2 ht⟩
    have hstep : ‖thetaHat (max s 0) - thetaHat t‖ ≤ L * T := by
      rw [norm_sub_rev]
      refine (htheta_lip (max s 0) t hs_mem.1 hs_mem.2 le_rfl).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hL
      have hs1 : t - T < s := hs.1
      have hs2 : s ≤ max s 0 := le_max_left s 0
      linarith
    have hb1 : ‖thetaHat (max s 0) + ditherS a omegaVec s - thetaStar‖ ≤ R + aNorm := by
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add (htheta_bdd (max s 0) hs_mem)
        (norm_ditherS_le a omegaVec s))
    have hb2 : ‖thetaHat t + ditherS a omegaVec s - thetaStar‖ ≤ R + aNorm := by
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add (htheta_bdd t ⟨ht, le_rfl⟩)
        (norm_ditherS_le a omegaVec s))
    have hq_sub := abs_quadMap_sub_le_general qStar thetaStar H
      (thetaHat (max s 0) + ditherS a omegaVec s) (thetaHat t + ditherS a omegaVec s)
    have hq_bd : |quadMap qStar thetaStar H (thetaHat (max s 0) + ditherS a omegaVec s) -
        quadMap qStar thetaStar H (thetaHat t + ditherS a omegaVec s)| ≤
        hH_op * L * (R + aNorm) * T := by
      have hdiff_eq : (thetaHat (max s 0) + ditherS a omegaVec s) -
          (thetaHat t + ditherS a omegaVec s) = thetaHat (max s 0) - thetaHat t := by abel
      rw [hdiff_eq] at hq_sub
      calc _ ≤ (1 / 2 : ℝ) * (L * T) * hH_op * ((R + aNorm) + (R + aNorm)) := by
            refine hq_sub.trans ?_
            gcongr
        _ = hH_op * L * (R + aNorm) * T := by ring
    calc ‖f₁ s - f₂ s‖
        = ‖(quadMap qStar thetaStar H (thetaHat (max s 0) + ditherS a omegaVec s) -
            quadMap qStar thetaStar H (thetaHat t + ditherS a omegaVec s)) •
            demodM a omegaVec s‖ := by simp only [f₁, f₂, gradEst_apply, sub_smul]
      _ = |quadMap qStar thetaStar H (thetaHat (max s 0) + ditherS a omegaVec s) -
            quadMap qStar thetaStar H (thetaHat t + ditherS a omegaVec s)| *
            ‖demodM a omegaVec s‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (hH_op * L * (R + aNorm) * T) * M_norm :=
          mul_le_mul hq_bd (norm_demodM_le a omegaVec s) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hL)
              (add_nonneg hR_nn (Real.sqrt_nonneg _))) hT.le)
      _ = M_norm * hH_op * L * (R + aNorm) * T := by ring
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show |t - (t - T)| = T by rw [sub_sub_cancel, abs_of_pos hT]] at hint_bd
  calc (ω / (2 * Real.pi)) * ‖∫ s in (t - T)..t, (f₁ s - f₂ s)‖
      ≤ (ω / (2 * Real.pi)) * (M_norm * hH_op * L * (R + aNorm) * T * T) :=
        mul_le_mul_of_nonneg_left hint_bd (div_pos hω Real.two_pi_pos).le
    _ = (2 * Real.pi * M_norm * hH_op * L * (R + aNorm)) / ω := by
        simp only [T]; field_simp [hω.ne']

end WindowAveragedEstimator

/-! ### 2. Unit-Vector Perturbation Bound and Perturbed Lyapunov Decay -/

section PerturbedLyapunovStep

/-- Lipschitz-type bound for `unitVectorPhi` away from the origin: for nonzero $u, v$,
$\|\phi(u) - \phi(v)\| \le 2 \|u - v\| / \|v\|$. -/
theorem norm_unitVectorPhi_sub_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hv : v ≠ 0) : ‖unitVectorPhi u - unitVectorPhi v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsplit : unitVectorPhi u - unitVectorPhi v =
      ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
    simp only [unitVectorPhi_apply, smul_sub, sub_smul]
    abel
  have h1 : ‖‖v‖⁻¹ • (u - v)‖ = ‖u - v‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), div_eq_inv_mul]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ ≤ ‖u - v‖ / ‖v‖ := by
    have heq : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by
        field_simp [hnu.ne', hnv.ne'], abs_div, abs_mul, abs_of_pos hnu, abs_of_pos hnv]
      field_simp [hnu.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (by simpa only [abs_sub_comm] using abs_norm_sub_norm_le u v)
      hnv.le
  rw [hsplit]
  calc ‖‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u‖
      ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ / ‖v‖ + ‖u - v‖ / ‖v‖ := by linarith
    _ = 2 * ‖u - v‖ / ‖v‖ := by ring

private lemma lyapV_closedLoop_deriv_half {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) {qStar ω t ε : ℝ} {thetaStar : EuclideanSpace ℝ (Fin n)}
    {thetaHat : ℝ → EuclideanSpace ℝ (Fin n)} {a : Fin n → ℝ} {k : Fin n → ℕ}
    (ht : 0 < t) (hε : 0 < ε)
    (htheta_ode : ∀ r > 0,
      gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω r ≠ 0 →
        HasDerivAt thetaHat ((L * X⁻¹).toEuclideanLin (unitVectorPhi
          (gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω r))) r)
    (hwin : ‖gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t -
      (polytopicHessian H α).toEuclideanLin (thetaHat t - thetaStar)‖ ≤ ε)
    (hlarge : max 2 (12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
      ‖((polytopicHessian H α) * (L * X⁻¹)).toEuclideanLin.toContinuousLinearMap‖ /
      lambdaMin (uvcQ_posDef hLMI).isHermitian) * ε ≤
      ‖(polytopicHessian H α).toEuclideanLin (thetaHat t - thetaStar)‖) :
    let g := fun s ↦ (polytopicHessian H α).toEuclideanLin (thetaHat s - thetaStar)
    ∃ d : ℝ, HasDerivAt (fun s ↦ lyapV X⁻¹ (zCoord (g s))) d t ∧
      d ≤ -(1 / 2 : ℝ) * lambdaMin (uvcQ_posDef hLMI).isHermitian := by
  dsimp only
  set Hα := polytopicHessian H α
  set K := L * X⁻¹
  set g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ Hα.toEuclideanLin (thetaHat s - thetaStar)
  set w := gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω t
  have hQ_min : 0 < lambdaMin (uvcQ_posDef hLMI).isHermitian :=
    lambdaMin_pos (uvcQ_posDef hLMI)
  have h2ε : 2 * ε ≤ ‖g t‖ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le).trans hlarge
  have hg_ne : g t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw_ne : w ≠ 0 := by
    refine norm_pos_iff.mp ?_
    have hadd : ‖g t‖ ≤ ‖w‖ + ‖w - g t‖ := by
      calc ‖g t‖ = ‖w + (g t - w)‖ := by rw [add_sub_cancel]
        _ ≤ ‖w‖ + ‖g t - w‖ := norm_add_le _ _
        _ = ‖w‖ + ‖w - g t‖ := by rw [norm_sub_rev]
    linarith
  have htheta_deriv := htheta_ode t ht hw_ne
  set delta : EuclideanSpace ℝ (Fin n) :=
    (Hα * K).toEuclideanLin (unitVectorPhi w - unitVectorPhi (g t))
  have hg_deriv : HasDerivAt g
      ((1 : ℝ) • ((∑ i, α i • H i) * K).toEuclideanLin (‖g t‖⁻¹ • g t) + delta) t := by
    have hsub := htheta_deriv.sub_const thetaStar
    have hcomp := Hα.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hsub
    refine hcomp.congr_deriv ?_
    change Hα.toEuclideanLin (K.toEuclideanLin (unitVectorPhi w)) = _
    have hmul : ∀ v, Hα.toEuclideanLin (K.toEuclideanLin v) = (Hα * K).toEuclideanLin v :=
      fun v ↦ by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, ← polytopicHessian_apply H α]
    change (Hα * K).toEuclideanLin (unitVectorPhi w) =
      (1 : ℝ) • (Hα * K).toEuclideanLin (‖g t‖⁻¹ • g t) + delta
    rw [one_smul, ← unitVectorPhi_apply]
    dsimp only [delta]
    rw [← map_add, add_sub_cancel]
  obtain ⟨d, hd, hd_le⟩ :=
    lyapV_zCoord_hasDerivAt_add_le hLMI hα_nonneg hα_sum zero_lt_one hg_ne hg_deriv
  have hphi_sub : ‖unitVectorPhi w - unitVectorPhi (g t)‖ ≤ 2 * ε / ‖g t‖ := by
    refine (norm_unitVectorPhi_sub_le hw_ne hg_ne).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwin (by norm_num)) (norm_nonneg _)
  have hdelta_le : ‖delta‖ ≤ ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ * (2 * ε / ‖g t‖) :=
    ((Hα * K).toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hphi_sub (norm_nonneg _))
  have hratio : 12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
      ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ /
      lambdaMin (uvcQ_posDef hLMI).isHermitian * ε ≤ ‖g t‖ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le).trans hlarge
  have hg_pos : 0 < ‖g t‖ := norm_pos_iff.mpr hg_ne
  have hpert_le : 3 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖delta‖ ≤
      (1 / 2 : ℝ) * lambdaMin (uvcQ_posDef hLMI).isHermitian := by
    have h1 : 3 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖delta‖ ≤
        (6 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ * ε) / ‖g t‖ := by
      have hmul := mul_le_mul_of_nonneg_left hdelta_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
          (norm_nonneg (X⁻¹.toEuclideanLin.toContinuousLinearMap)))
      exact hmul.trans_eq (by ring)
    have h2 : 12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ * ε ≤
        lambdaMin (uvcQ_posDef hLMI).isHermitian * ‖g t‖ := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ hQ_min, mul_comm ‖g t‖] at hratio
    refine h1.trans ?_
    rw [div_le_iff₀ hg_pos]
    linarith
  refine ⟨d, hd, ?_⟩
  linarith [hd_le, hpert_le]

end PerturbedLyapunovStep

/-! ### 3. Practical Convergence, Global Existence, and End-to-End Theorems -/

section ClosedLoopConvergence

private lemma lyapV_rayleigh_bounds {n : ℕ} [NeZero n] {P Hα : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hHα : Hα.PosDef) (ϑ : EuclideanSpace ℝ (Fin n)) :
    (lambdaMin hP.isHermitian * lambdaMin hHα.isHermitian) * ‖ϑ‖ ≤
        lyapV P (zCoord (Hα.toEuclideanLin ϑ)) ∧
      lyapV P (zCoord (Hα.toEuclideanLin ϑ)) ≤
        lambdaMax hP.isHermitian * ‖Hα.toEuclideanLin ϑ‖ := by
  set g := Hα.toEuclideanLin ϑ
  have hP_lo : lambdaMin hP.isHermitian * ‖g‖ ≤ lyapV P (zCoord g) := by
    rw [← norm_zCoord_sq g, lyapV_def, lambdaMin_def]
    exact hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (zCoord g)
  have hP_hi : lyapV P (zCoord g) ≤ lambdaMax hP.isHermitian * ‖g‖ := by
    rw [← norm_zCoord_sq g, lyapV_def, lambdaMax_def]
    exact hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (zCoord g)
  have hH_lo : lambdaMin hHα.isHermitian * ‖ϑ‖ ≤ ‖g‖ := by
    rw [lambdaMin_def]
    exact hHα.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin ϑ
  refine ⟨?_, hP_hi⟩
  calc (lambdaMin hP.isHermitian * lambdaMin hHα.isHermitian) * ‖ϑ‖
      = lambdaMin hP.isHermitian * (lambdaMin hHα.isHermitian * ‖ϑ‖) := by ring
    _ ≤ lambdaMin hP.isHermitian * ‖g‖ :=
        mul_le_mul_of_nonneg_left hH_lo (lambdaMin_pos hP).le
    _ ≤ lyapV P (zCoord g) := hP_lo

private lemma continuousOn_lyapV_closedLoop {n : ℕ} {P Hα : Matrix (Fin n) (Fin n) ℝ}
    {thetaStar : EuclideanSpace ℝ (Fin n)} {thetaHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (htheta_cont : ContinuousOn thetaHat (Ici 0)) :
    ContinuousOn (fun t ↦ lyapV P (zCoord (Hα.toEuclideanLin (thetaHat t - thetaStar))))
      (Ici 0) :=
  ((continuous_lyapV P).comp continuous_zCoord).comp_continuousOn
    (Hα.toEuclideanLin.toContinuousLinearMap.continuous.comp_continuousOn
      (htheta_cont.sub continuousOn_const))

private lemma bootstrap_bound_lyapV {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (hHα : (polytopicHessian H α).PosDef) (qStar : ℝ)
    (thetaStar theta0 : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (k : Fin n → ℕ) (hk : IsNonResonantFreqs k) {ω : ℝ} (hω : 0 < ω)
    {thetaHat : ℝ → EuclideanSpace ℝ (Fin n)} (htheta0 : thetaHat 0 = theta0)
    (htheta_lip : ∀ s t, 0 ≤ s → s ≤ t →
      ‖thetaHat t - thetaHat s‖ ≤ ‖(L * X⁻¹).toEuclideanLin.toContinuousLinearMap‖ * (t - s))
    (htheta_ode : ∀ t > 0,
      gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t ≠ 0 →
        HasDerivAt thetaHat ((L * X⁻¹).toEuclideanLin (unitVectorPhi
          (gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t))) t)
    (hω_cap :
      lambdaMax (uvcP_posDef hLMI).isHermitian *
        max 2 (12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ‖((polytopicHessian H α) * (L * X⁻¹)).toEuclideanLin.toContinuousLinearMap‖ /
          lambdaMin (uvcQ_posDef hLMI).isHermitian) *
        ((2 * Real.pi * Real.sqrt (∑ i, (2 / a i) ^ 2) *
          ‖(polytopicHessian H α).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(L * X⁻¹).toEuclideanLin.toContinuousLinearMap‖ *
          ((lyapV X⁻¹ (zCoord ((polytopicHessian H α).toEuclideanLin (theta0 - thetaStar))) + 1) /
            (lambdaMin (uvcP_posDef hLMI).isHermitian * lambdaMin hHα.isHermitian) + 1 +
            Real.sqrt (∑ i, a i ^ 2)) + 1) / ω) ≤ 1 / 2) :
    ∀ t ≥ 0,
      lyapV X⁻¹ (zCoord ((polytopicHessian H α).toEuclideanLin (thetaHat t - thetaStar))) ≤
        lyapV X⁻¹ (zCoord ((polytopicHessian H α).toEuclideanLin (theta0 - thetaStar))) + 1 := by
  rw [mem_unitSimplex_iff] at hα
  set Hα := polytopicHessian H α
  set K := L * X⁻¹
  set P := X⁻¹
  have hP : P.PosDef := uvcP_posDef hLMI
  set P_min := lambdaMin hP.isHermitian
  set P_max := lambdaMax hP.isHermitian
  set H_min := lambdaMin hHα.isHermitian
  set Q_min := lambdaMin (uvcQ_posDef hLMI).isHermitian
  have hP_min : 0 < P_min := lambdaMin_pos hP
  have hP_max : 0 < P_max := lambdaMax_pos hP
  have hH_min : 0 < H_min := lambdaMin_pos hHα
  have hQ_min : 0 < Q_min := lambdaMin_pos (uvcQ_posDef hLMI)
  set V₀ := lyapV P (zCoord (Hα.toEuclideanLin (theta0 - thetaStar)))
  set V_cap := V₀ + 1
  set R := V_cap / (P_min * H_min) + 1
  set aNorm := Real.sqrt (∑ i, a i ^ 2)
  set M_norm := Real.sqrt (∑ i, (2 / a i) ^ 2)
  set C_win := 2 * Real.pi * M_norm * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
    ‖K.toEuclideanLin.toContinuousLinearMap‖ * (R + aNorm) + 1
  set ε := C_win / ω
  have hC_win_pos : 0 < C_win := by
    have hV0_nn : 0 ≤ V₀ := by
      simpa only [V₀] using (lyapV_rayleigh_bounds hP hHα (theta0 - thetaStar)).1.trans'
        (mul_nonneg (mul_nonneg hP_min.le hH_min.le) (norm_nonneg _))
    have hR_nn : 0 ≤ R := add_nonneg (div_nonneg (by linarith) (mul_pos hP_min hH_min).le)
      zero_le_one
    have hprod_nn : 0 ≤ 2 * Real.pi * M_norm * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
        ‖K.toEuclideanLin.toContinuousLinearMap‖ * (R + aNorm) := by
      positivity
    linarith
  have hε_pos : 0 < ε := div_pos hC_win_pos hω
  set v : ℝ → ℝ := fun t ↦ lyapV P (zCoord (Hα.toEuclideanLin (thetaHat t - thetaStar)))
  have htheta_cont : ContinuousOn thetaHat (Ici 0) :=
    continuousOn_of_lipschitzOn_Ici (norm_nonneg _) htheta_lip
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_lyapV_closedLoop htheta_cont
  intro t ht
  by_contra hgt
  push Not at hgt
  let E : Set ℝ := {s ∈ Icc 0 t | V_cap ≤ v s}
  have hE_ne : E.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hgt.le⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hE_closed : IsClosed E :=
    (hv_cont.mono (Icc_subset_Ici_self)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let t₀ := sInf E
  have ht₀_mem : t₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have hv0 : v 0 = V₀ := by simp only [v, htheta0, V₀]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
    have hv_ge : V_cap ≤ v 0 := h0 ▸ ht₀_mem.2
    linarith [hv0]
  have hV_cap_ge : 1 ≤ V_cap := by
    have hV0_nn : 0 ≤ V₀ := by
      simpa only [V₀] using (lyapV_rayleigh_bounds hP hHα (theta0 - thetaStar)).1.trans'
        (mul_nonneg (mul_nonneg hP_min.le hH_min.le) (norm_nonneg _))
    linarith
  have hv_cont_t₀ : ContinuousAt v t₀ := hv_cont.continuousAt (Ici_mem_nhds ht₀_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hv_cont_t₀ (1 / 2) (by norm_num)
  let a₀ : ℝ := max 0 (t₀ - δ / 2)
  have ha₀_nn : 0 ≤ a₀ := le_max_left _ _
  have ha₀_lt : a₀ < t₀ := max_lt ht₀_pos (by linarith)
  have hv_deriv_half : ∀ r ∈ Ioo a₀ t₀, deriv v r ≤ -(1 / 2 : ℝ) * Q_min := by
    intro r hr
    have hr_pos : 0 < r := ha₀_nn.trans_lt hr.1
    have hdist : dist r t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
      linarith [le_max_right 0 (t₀ - δ / 2), hr.1]
    have hvr_gt : 1 / 2 < v r := by
      have h1 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [ht₀_mem.2]
    have htheta_bdd : ∀ s ∈ Icc 0 r, ‖thetaHat s - thetaStar‖ ≤ R := by
      intro s hs
      have hs_lt : s < t₀ := hs.2.trans_lt hr.2
      have hvs_lt : v s < V_cap := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨hs.1, hs_lt.le.trans ht₀_mem.1.2⟩, hle⟩) hs_lt
      have hray := (lyapV_rayleigh_bounds hP hHα (thetaHat s - thetaStar)).1
      calc ‖thetaHat s - thetaStar‖
          ≤ v s / (P_min * H_min) := (le_div_iff₀' (mul_pos hP_min hH_min)).mpr hray
        _ ≤ V_cap / (P_min * H_min) :=
            div_le_div_of_nonneg_right hvs_lt.le (mul_pos hP_min hH_min).le
        _ ≤ R := by linarith
    have hwin_raw := norm_gradEstWindowAvg_sub_le qStar thetaStar
      (Matrix.isHermitian_iff_isSymm.mp hHα.isHermitian) thetaHat ha hk hω
      (norm_nonneg _) hr_pos.le (fun a' b' ha' hab _ ↦ htheta_lip a' b' ha' hab) htheta_bdd
    have hwin : ‖gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω r -
        Hα.toEuclideanLin (thetaHat r - thetaStar)‖ ≤ ε :=
      hwin_raw.trans (div_le_div_of_nonneg_right (by linarith) hω.le)
    have hlarge : max 2 (12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
        ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ / Q_min) * ε ≤
        ‖Hα.toEuclideanLin (thetaHat r - thetaStar)‖ := by
      have h1 : P_max * (max 2 (12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ / Q_min) * ε) ≤ 1 / 2 := by
        simpa only [← mul_assoc] using hω_cap
      have h2 := (lyapV_rayleigh_bounds hP hHα (thetaHat r - thetaStar)).2
      exact (mul_le_mul_iff_right₀ hP_max).mp (h1.trans (hvr_gt.le.trans h2))
    obtain ⟨d, hd, hd_le⟩ :=
      lyapV_closedLoop_deriv_half hLMI hα.1 hα.2 hr_pos hε_pos htheta_ode hwin hlarge
    rwa [hd.deriv]
  have hv_cont_Icc : ContinuousOn v (Icc a₀ t₀) :=
    hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha₀_nn))
  have hv_diff : ∀ r ∈ Ioo a₀ t₀, HasDerivAt v (deriv v r) r := fun r hr ↦ by
    have h1 := hv_deriv_half r hr
    by_contra hnd
    have hnd_diff : ¬DifferentiableAt ℝ v r := fun hd ↦ hnd hd.hasDerivAt
    rw [deriv_zero_of_not_differentiableAt hnd_diff] at h1
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) ha₀_lt hv_cont_Icc hv_diff
  have hdec : (v t₀ - v a₀) / (t₀ - a₀) ≤ -(1 / 2 : ℝ) * Q_min := by
    rw [← hslope]; exact hv_deriv_half ξ hξ
  have hva₀_lt : v a₀ < V_cap := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (csInf_le hE_bdd ⟨⟨ha₀_nn, ha₀_lt.le.trans ht₀_mem.1.2⟩, hle⟩) ha₀_lt
  have hvt₀_lt : v t₀ < v a₀ := by
    have hmul := (div_le_iff₀ (sub_pos.mpr ha₀_lt)).mp hdec
    nlinarith [sub_pos.mpr ha₀_lt]
  linarith [ht₀_mem.2, hva₀_lt, hvt₀_lt]

private lemma trap_and_reach_lyapV {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (hHα : (polytopicHessian H α).PosDef) {qStar ω ε : ℝ}
    (thetaStar : EuclideanSpace ℝ (Fin n)) (thetaHat : ℝ → EuclideanSpace ℝ (Fin n))
    (a : Fin n → ℝ) (k : Fin n → ℕ) (hε : 0 < ε)
    (htheta_cont : ContinuousOn thetaHat (Ici 0))
    (htheta_ode : ∀ t > 0,
      gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t ≠ 0 →
        HasDerivAt thetaHat ((L * X⁻¹).toEuclideanLin (unitVectorPhi
          (gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t))) t)
    (hwin_all : ∀ t ≥ 0,
      ‖gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t -
        (polytopicHessian H α).toEuclideanLin (thetaHat t - thetaStar)‖ ≤ ε) :
    let Hα := polytopicHessian H α
    let v : ℝ → ℝ := fun t ↦ lyapV X⁻¹ (zCoord (Hα.toEuclideanLin (thetaHat t - thetaStar)))
    let K_gain : ℝ := max 2 (12 * ‖X⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
      ‖(Hα * (L * X⁻¹)).toEuclideanLin.toContinuousLinearMap‖ /
      lambdaMin (uvcQ_posDef hLMI).isHermitian)
    let V_ε : ℝ := lambdaMax (uvcP_posDef hLMI).isHermitian * K_gain * ε
    let T_r_half : ℝ := 2 * v 0 / lambdaMin (uvcQ_posDef hLMI).isHermitian
    (∀ t₁ ≥ 0, v t₁ ≤ V_ε → ∀ t ≥ t₁, v t ≤ V_ε) ∧
      (∀ t ≥ 0, t < T_r_half → v t ≤ max (v 0) V_ε) ∧
      (∀ t ≥ T_r_half, v t ≤ V_ε) := by
  dsimp only
  rw [mem_unitSimplex_iff] at hα
  set Hα := polytopicHessian H α
  set K := L * X⁻¹
  set P := X⁻¹
  have hP : P.PosDef := uvcP_posDef hLMI
  set P_max := lambdaMax hP.isHermitian
  set Q_min := lambdaMin (uvcQ_posDef hLMI).isHermitian
  have hP_max : 0 < P_max := lambdaMax_pos hP
  have hQ_min : 0 < Q_min := lambdaMin_pos (uvcQ_posDef hLMI)
  set v : ℝ → ℝ := fun t ↦ lyapV P (zCoord (Hα.toEuclideanLin (thetaHat t - thetaStar)))
  set K_gain : ℝ := max 2 (12 * ‖P.toEuclideanLin.toContinuousLinearMap‖ *
    ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ / Q_min)
  set V_ε : ℝ := P_max * K_gain * ε
  set T_r_half : ℝ := 2 * v 0 / Q_min
  have hK_pos : 0 < K_gain := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hVε_pos : 0 < V_ε := mul_pos (mul_pos hP_max hK_pos) hε
  have hv_cont : ContinuousOn v (Ici 0) := continuousOn_lyapV_closedLoop htheta_cont
  have hderiv_above : ∀ r > 0, V_ε < v r →
      ∃ d, HasDerivAt v d r ∧ d ≤ -(1 / 2 : ℝ) * Q_min := by
    intro r hr hvr
    have hlarge : K_gain * ε ≤ ‖Hα.toEuclideanLin (thetaHat r - thetaStar)‖ := by
      have h2 := (lyapV_rayleigh_bounds hP hHα (thetaHat r - thetaStar)).2
      exact (mul_le_mul_iff_right₀ hP_max).mp (by linarith [hvr, h2])
    exact lyapV_closedLoop_deriv_half hLMI hα.1 hα.2 hr hε htheta_ode (hwin_all r hr.le) hlarge
  have htrap : ∀ t₁ ≥ 0, v t₁ ≤ V_ε → ∀ t ≥ t₁, v t ≤ V_ε := by
    intro t₁ ht₁ hv₁ t ht
    by_contra hgt; push Not at hgt
    have ht_lt : t₁ < t := lt_of_le_of_ne ht fun heq ↦ by subst heq; linarith
    let F : Set ℝ := {s ∈ Icc t₁ t | v s ≤ V_ε}
    have hF_ne : F.Nonempty := ⟨t₁, ⟨le_rfl, ht_lt.le⟩, hv₁⟩
    have hF_bdd : BddAbove F := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hF_closed : IsClosed F :=
      (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁)))
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let a₀ := sSup F
    have ha₀_mem : a₀ ∈ F := hF_closed.csSup_mem hF_ne hF_bdd
    have ha₀_lt : a₀ < t := lt_of_le_of_ne ha₀_mem.1.2 fun heq ↦ by
      have := heq ▸ ha₀_mem.2; linarith
    have hdiff : ∀ r ∈ Ioo a₀ t, HasDerivAt v (deriv v r) r := fun r hr ↦ by
      have hvr : V_ε < v r := by
        by_contra hle; push Not at hle
        exact not_le_of_gt hr.1 (le_csSup hF_bdd ⟨⟨ha₀_mem.1.1.trans hr.1.le, hr.2.le⟩, hle⟩)
      obtain ⟨d, hd, _⟩ := hderiv_above r ((ht₁.trans ha₀_mem.1.1).trans_lt hr.1) hvr
      rwa [hd.deriv]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) ha₀_lt
      (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (ht₁.trans ha₀_mem.1.1)))) hdiff
    have hvξ : V_ε < v ξ := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hξ.1 (le_csSup hF_bdd ⟨⟨ha₀_mem.1.1.trans hξ.1.le, hξ.2.le⟩, hle⟩)
    obtain ⟨d, hd, hd_le⟩ := hderiv_above ξ ((ht₁.trans ha₀_mem.1.1).trans_lt hξ.1) hvξ
    rw [hd.deriv] at hslope
    have hdec : (v t - v a₀) / (t - a₀) ≤ -(1 / 2 : ℝ) * Q_min := by rw [← hslope]; exact hd_le
    have := (div_le_iff₀ (sub_pos.mpr ha₀_lt)).mp hdec
    nlinarith [ha₀_mem.2, sub_pos.mpr ha₀_lt, hQ_min]
  have hdec_from_zero : ∀ t ≥ 0, V_ε < v t → v t ≤ v 0 - (1 / 2 : ℝ) * Q_min * t := by
    intro t ht hvt
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    have hall : ∀ r ∈ Ioo 0 t, V_ε < v r := fun r hr ↦ by
      by_contra hle; push Not at hle
      exact absurd (htrap r hr.1.le hle t hr.2.le) (not_le_of_gt hvt)
    have hdiff : ∀ r ∈ Ioo 0 t, HasDerivAt v (deriv v r) r := fun r hr ↦ by
      obtain ⟨d, hd, _⟩ := hderiv_above r hr.1 (hall r hr)
      rwa [hd.deriv]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) ht_pos
      (hv_cont.mono Icc_subset_Ici_self) hdiff
    obtain ⟨d, hd, hd_le⟩ := hderiv_above ξ hξ.1 (hall ξ hξ)
    rw [hd.deriv] at hslope
    have hdec : (v t - v 0) / (t - 0) ≤ -(1 / 2 : ℝ) * Q_min := by rw [← hslope]; exact hd_le
    have := (div_le_iff₀ (sub_pos.mpr ht_pos)).mp hdec
    linarith
  refine ⟨htrap, fun t ht _ ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hle : v t ≤ V_ε
    · exact hle.trans (le_max_right _ _)
    · push Not at hle
      have h1 := hdec_from_zero t ht hle
      have hnn : 0 ≤ (1 / 2 : ℝ) * Q_min * t := by positivity
      exact (show v t ≤ v 0 by linarith).trans (le_max_left _ _)
  · by_contra hgt; push Not at hgt
    have hTr_nn : 0 ≤ T_r_half := by
      have hv0_nn : 0 ≤ v 0 := by
        simpa only [v] using (lyapV_rayleigh_bounds hP hHα (thetaHat 0 - thetaStar)).1.trans'
          (mul_nonneg (mul_nonneg (lambdaMin_pos hP).le (lambdaMin_pos hHα).le) (norm_nonneg _))
      exact div_nonneg (mul_nonneg (by norm_num) hv0_nn) hQ_min.le
    have h1 := hdec_from_zero t (hTr_nn.trans ht) hgt
    have h2 : v 0 ≤ (1 / 2 : ℝ) * Q_min * t := by
      have : 2 * v 0 / Q_min ≤ t := ht
      rw [div_le_iff₀ hQ_min] at this
      linarith
    linarith [hVε_pos]

/-- **Practical closed-loop convergence**: using the causal sliding-window
period-averaged gradient estimator `gradEstWindowAvg` (with no external averaging proximity
assumption), for sufficiently large dither frequency $\omega \ge \omega_0$ every Lipschitz
Carathéodory solution $\hat{\theta}$ starting at $\theta_0$ satisfies
$\|\theta(t) - \theta^*\| \le \bar{\kappa} e^{-\eta t} + \|a\| + C_\omega / \omega$ and
$|y(t) - Q^*| \le \kappa_y e^{-\eta t} +
  \frac{3}{2}\|H_\alpha\|_{\mathrm{op}}\|a\|^2 + C_y/\omega^2$
for all $t \ge 0$. -/
theorem thm_1_practical_convergence {N n : ℕ} [NeZero n]
    {H : Fin N → Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {X M L : Matrix (Fin n) (Fin n) ℝ}
    (hLMI : UVCLMICondition H μ X M L) {α : Fin N → ℝ} (hα : α ∈ unitSimplex N)
    (hHα : (polytopicHessian H α).PosDef) (qStar : ℝ)
    (thetaStar theta0 : EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ) (ha : ∀ i, a i ≠ 0)
    (k : Fin n → ℕ) (hk : IsNonResonantFreqs k) {η : ℝ} (hη : 0 < η) :
    ∃ ω₀ > 0, ∃ kappaBar ≥ 0, ∃ kappaY ≥ 0, ∃ C_ω ≥ 0, ∃ C_y ≥ 0,
      ∀ ω ≥ ω₀, ∀ thetaHat : ℝ → EuclideanSpace ℝ (Fin n),
        thetaHat 0 = theta0 →
        (∀ s t, 0 ≤ s → s ≤ t →
          ‖thetaHat t - thetaHat s‖ ≤ ‖(L * X⁻¹).toEuclideanLin.toContinuousLinearMap‖ * (t - s)) →
        (∀ t > 0,
          gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t ≠ 0 →
            HasDerivAt thetaHat ((L * X⁻¹).toEuclideanLin (unitVectorPhi
              (gradEstWindowAvg qStar thetaStar (polytopicHessian H α) thetaHat a k ω t))) t) →
        let Hα := polytopicHessian H α
        let theta : ℝ → EuclideanSpace ℝ (Fin n) :=
          fun t ↦ thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t
        let y : ℝ → ℝ := fun t ↦ quadMap qStar thetaStar Hα (theta t)
        let aNorm : ℝ := Real.sqrt (∑ i, a i ^ 2)
        (∀ t ≥ 0, ‖theta t - thetaStar‖ ≤ kappaBar * Real.exp (-η * t) + aNorm + C_ω / ω) ∧
          (∀ t ≥ 0, |y t - qStar| ≤
            kappaY * Real.exp (-η * t) +
              ((3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖) * aNorm ^ 2 +
              C_y / ω ^ 2) := by
  have hα_s := (mem_unitSimplex_iff N α).mp hα
  set Hα := polytopicHessian H α
  set K := L * X⁻¹
  set P := X⁻¹
  have hP : P.PosDef := uvcP_posDef hLMI
  set P_min := lambdaMin hP.isHermitian
  set P_max := lambdaMax hP.isHermitian
  set H_min := lambdaMin hHα.isHermitian
  set Q_min := lambdaMin (uvcQ_posDef hLMI).isHermitian
  have hP_min : 0 < P_min := lambdaMin_pos hP
  have hP_max : 0 < P_max := lambdaMax_pos hP
  have hH_min : 0 < H_min := lambdaMin_pos hHα
  have hQ_min : 0 < Q_min := lambdaMin_pos (uvcQ_posDef hLMI)
  set V₀ := lyapV P (zCoord (Hα.toEuclideanLin (theta0 - thetaStar)))
  set V_cap := V₀ + 1
  set R := V_cap / (P_min * H_min) + 1
  set aNorm := Real.sqrt (∑ i, a i ^ 2)
  set M_norm := Real.sqrt (∑ i, (2 / a i) ^ 2)
  set C_win := 2 * Real.pi * M_norm * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
    ‖K.toEuclideanLin.toContinuousLinearMap‖ * (R + aNorm) + 1
  set K_gain := max 2 (12 * ‖P.toEuclideanLin.toContinuousLinearMap‖ *
    ‖(Hα * K).toEuclideanLin.toContinuousLinearMap‖ / Q_min)
  set ω₀ := 2 * P_max * K_gain * C_win + 1
  set T_r_half := 2 * V₀ / Q_min
  set kappaBar := (V₀ / (P_min * H_min)) * Real.exp (η * T_r_half)
  set C_ω := (P_max * K_gain * C_win) / (P_min * H_min)
  set kappaY := (3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ * kappaBar ^ 2
  set C_y := (3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ * C_ω ^ 2
  have hV0_nn : 0 ≤ V₀ :=
    (lyapV_rayleigh_bounds hP hHα (theta0 - thetaStar)).1.trans'
      (mul_nonneg (mul_nonneg hP_min.le hH_min.le) (norm_nonneg _))
  have hC_win_pos : 0 < C_win := by
    have hR_nn : 0 ≤ R := add_nonneg (div_nonneg (by linarith) (mul_pos hP_min hH_min).le)
      zero_le_one
    have hprod_nn : 0 ≤ 2 * Real.pi * M_norm * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
        ‖K.toEuclideanLin.toContinuousLinearMap‖ * (R + aNorm) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        (norm_nonneg _)) (norm_nonneg _)) (add_nonneg hR_nn (Real.sqrt_nonneg _))
    linarith
  have hK_pos : 0 < K_gain := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hω₀_pos : 0 < ω₀ := by positivity
  have hkappa_nn : 0 ≤ kappaBar :=
    mul_nonneg (div_nonneg hV0_nn (mul_pos hP_min hH_min).le) (Real.exp_pos _).le
  have hCω_nn : 0 ≤ C_ω :=
    div_nonneg (mul_nonneg (mul_nonneg hP_max.le hK_pos.le) hC_win_pos.le)
      (mul_pos hP_min hH_min).le
  have hkappaY_nn : 0 ≤ kappaY := by positivity
  have hCy_nn : 0 ≤ C_y := by positivity
  refine ⟨ω₀, hω₀_pos, kappaBar, hkappa_nn, kappaY, hkappaY_nn, C_ω, hCω_nn, C_y, hCy_nn,
    fun ω hω thetaHat htheta0 htheta_lip htheta_ode ↦ ?_⟩
  dsimp only
  have hω_pos : 0 < ω := hω₀_pos.trans_le hω
  have hω_cap : P_max * K_gain * (C_win / ω) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hω_pos]
    linarith
  have hboot := bootstrap_bound_lyapV hLMI hα hHα qStar thetaStar theta0 a ha k hk hω_pos
    htheta0 htheta_lip htheta_ode hω_cap
  have htheta_cont : ContinuousOn thetaHat (Ici 0) :=
    continuousOn_of_lipschitzOn_Ici (norm_nonneg _) htheta_lip
  have hwin_all : ∀ t ≥ 0,
      ‖gradEstWindowAvg qStar thetaStar Hα thetaHat a k ω t -
        Hα.toEuclideanLin (thetaHat t - thetaStar)‖ ≤ C_win / ω := by
    intro t ht
    have hbdd : ∀ r ∈ Icc 0 t, ‖thetaHat r - thetaStar‖ ≤ R := fun r hr ↦ by
      have h1 := (lyapV_rayleigh_bounds hP hHα (thetaHat r - thetaStar)).1
      have h2 := hboot r hr.1
      calc ‖thetaHat r - thetaStar‖
          ≤ lyapV P (zCoord (Hα.toEuclideanLin (thetaHat r - thetaStar))) / (P_min * H_min) :=
            (le_div_iff₀' (mul_pos hP_min hH_min)).mpr h1
        _ ≤ V_cap / (P_min * H_min) :=
            div_le_div_of_nonneg_right h2 (mul_pos hP_min hH_min).le
        _ ≤ R := by linarith
    refine (norm_gradEstWindowAvg_sub_le qStar thetaStar
      (Matrix.isHermitian_iff_isSymm.mp hHα.isHermitian) thetaHat ha hk hω_pos
      (norm_nonneg _) ht (fun a' b' ha' hab _ ↦ htheta_lip a' b' ha' hab) hbdd).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hω_pos.le
  obtain ⟨_, hlt_tr, hge_tr⟩ := trap_and_reach_lyapV hLMI hα hHα thetaStar thetaHat a k
    (div_pos hC_win_pos hω_pos) htheta_cont htheta_ode hwin_all
  dsimp only at hlt_tr hge_tr
  have hv0_eq :
      lyapV X⁻¹ (zCoord ((polytopicHessian H α).toEuclideanLin (thetaHat 0 - thetaStar))) = V₀ := by
    simp only [htheta0, V₀, P, Hα]
  rw [hv0_eq] at hlt_tr hge_tr
  have hthetaHat_bd : ∀ t ≥ 0,
      ‖thetaHat t - thetaStar‖ ≤ kappaBar * Real.exp (-η * t) + C_ω / ω := by
    intro t ht
    have hray := (lyapV_rayleigh_bounds hP hHα (thetaHat t - thetaStar)).1
    have hdiv : ‖thetaHat t - thetaStar‖ ≤
        lyapV P (zCoord (Hα.toEuclideanLin (thetaHat t - thetaStar))) / (P_min * H_min) :=
      (le_div_iff₀' (mul_pos hP_min hH_min)).mpr hray
    by_cases ht_ge : T_r_half ≤ t
    · have hv_le := hge_tr t ht_ge
      have hcω_eq : (P_max * K_gain * (C_win / ω)) / (P_min * H_min) = C_ω / ω := by
        simp only [C_ω]; ring
      have h1 : ‖thetaHat t - thetaStar‖ ≤ C_ω / ω :=
        hdiv.trans ((div_le_div_of_nonneg_right hv_le (mul_pos hP_min hH_min).le).trans_eq hcω_eq)
      have hexp_nn : 0 ≤ kappaBar * Real.exp (-η * t) := mul_nonneg hkappa_nn (Real.exp_pos _).le
      linarith
    · push Not at ht_ge
      have hv_le := hlt_tr t ht ht_ge
      rcases le_max_iff.mp hv_le with hv0 | hvε
      · have hexp_ge : 1 ≤ Real.exp (η * T_r_half) * Real.exp (-η * t) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith [hη, ht_ge]
        have h1 : ‖thetaHat t - thetaStar‖ ≤ V₀ / (P_min * H_min) :=
          hdiv.trans (div_le_div_of_nonneg_right hv0 (mul_pos hP_min hH_min).le)
        have h2 : V₀ / (P_min * H_min) ≤ kappaBar * Real.exp (-η * t) := by
          calc V₀ / (P_min * H_min) = (V₀ / (P_min * H_min)) * 1 := (mul_one _).symm
            _ ≤ (V₀ / (P_min * H_min)) * (Real.exp (η * T_r_half) * Real.exp (-η * t)) :=
                mul_le_mul_of_nonneg_left hexp_ge (div_nonneg hV0_nn (mul_pos hP_min hH_min).le)
            _ = kappaBar * Real.exp (-η * t) := by simp only [kappaBar, mul_assoc]
        linarith [div_nonneg hCω_nn hω_pos.le]
      · have hcω_eq : (P_max * K_gain * (C_win / ω)) / (P_min * H_min) = C_ω / ω := by
          simp only [C_ω]; ring
        have h1 : ‖thetaHat t - thetaStar‖ ≤ C_ω / ω :=
          hdiv.trans ((div_le_div_of_nonneg_right hvε (mul_pos hP_min hH_min).le).trans_eq hcω_eq)
        have hexp_nn : 0 ≤ kappaBar * Real.exp (-η * t) := mul_nonneg hkappa_nn (Real.exp_pos _).le
        linarith
  have hθ_bd : ∀ t ≥ 0,
      ‖thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t - thetaStar‖ ≤
        kappaBar * Real.exp (-η * t) + aNorm + C_ω / ω := by
    intro t ht
    rw [add_sub_right_comm]
    calc ‖thetaHat t - thetaStar + ditherS a (fun r ↦ (k r : ℝ) * ω) t‖
        ≤ ‖thetaHat t - thetaStar‖ + ‖ditherS a (fun r ↦ (k r : ℝ) * ω) t‖ := norm_add_le _ _
      _ ≤ (kappaBar * Real.exp (-η * t) + C_ω / ω) + aNorm :=
          add_le_add (hthetaHat_bd t ht) (norm_ditherS_le a _ t)
      _ = kappaBar * Real.exp (-η * t) + aNorm + C_ω / ω := by ring
  refine ⟨hθ_bd, fun t ht ↦ ?_⟩
  set u := kappaBar * Real.exp (-η * t)
  set w := C_ω / ω
  have hsq : ‖thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t - thetaStar‖ ^ 2 ≤
      3 * (u ^ 2 + aNorm ^ 2 + w ^ 2) := by
    have h1 : ‖thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t - thetaStar‖ ^ 2 ≤
        (u + aNorm + w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hθ_bd t ht) 2
    nlinarith [sq_nonneg (u - aNorm), sq_nonneg (aNorm - w), sq_nonneg (w - u)]
  have hexp_sq : u ^ 2 ≤ kappaBar ^ 2 * Real.exp (-η * t) := by
    have hle : Real.exp (-2 * η * t) ≤ Real.exp (-η * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc u ^ 2 = kappaBar ^ 2 * (Real.exp (-η * t) * Real.exp (-η * t)) := by simp only [u]; ring
      _ = kappaBar ^ 2 * Real.exp (-2 * η * t) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ kappaBar ^ 2 * Real.exp (-η * t) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hq := abs_quadMap_sub_le qStar thetaStar Hα
    (thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t)
  have hH_nn : 0 ≤ ‖Hα.toEuclideanLin.toContinuousLinearMap‖ := norm_nonneg _
  calc |quadMap qStar thetaStar Hα (thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t) - qStar|
      ≤ (1 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
          ‖thetaHat t + ditherS a (fun r ↦ (k r : ℝ) * ω) t - thetaStar‖ ^ 2 := hq
    _ ≤ (1 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
          (3 * (u ^ 2 + aNorm ^ 2 + w ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) hH_nn)
    _ = (3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
          (u ^ 2 + aNorm ^ 2 + w ^ 2) := by ring
    _ ≤ (3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖ *
          (kappaBar ^ 2 * Real.exp (-η * t) + aNorm ^ 2 + w ^ 2) := by
        gcongr
    _ = kappaY * Real.exp (-η * t) +
          ((3 / 2 : ℝ) * ‖Hα.toEuclideanLin.toContinuousLinearMap‖) * aNorm ^ 2 + C_y / ω ^ 2 := by
        simp only [kappaY, C_y, w]; ring

end ClosedLoopConvergence

end Papers.arxiv_2504_07251
