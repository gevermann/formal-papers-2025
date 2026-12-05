module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.TargetLyapunov
public import Papers.arxiv_2505_07353.TransportReg
public import Papers.arxiv_2505_07353.NeuralOperator
public import Papers.arxiv_2505_07353.Witness

/-!
# Stabilization under DeepONet-Approximated Adaptive Backstepping Control

Completes the proof of Theorem 3 (`IFAC_TrafficFlow.tex`, Section 4, lines 229–248 and 369–469):
1. Part B (`state_Linf_regulation`): pointwise-in-space `L² ∩ L∞` regularity and asymptotic
   regulation `‖u‖_∞, ‖v‖_∞, ‖û‖_∞, ‖v̂‖_∞ → 0` via the static backstepping target system `(α, β)`
   and characteristic transport formulas.
2. Part C (`global_stability_estimate`): explicit Lyapunov norm-equivalence constants `k₁, k₂ > 0`
   and the global stability bound `S(t) ≤ 2 (k₂ / k₁) θ₂ S(0) exp(θ₁ k₂ S(0))`.
3. Headline `theorem_3_stabilization`, unconditional non-vacuity witness `theorem_3_nonvacuity`,
   and the closed-loop `L²`-in-time Schur corollary of Lemma 1
   (`lemma_1_kernel_time_schur_isL2InTime`).
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology

/-! ## Section 1: Local Norm and Energy Helpers -/

private abbrev targetZ {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) (x t : ℝ) : ℝ :=
  backsteppingT (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (fun ξ ↦ sol.uHat ξ t) (fun ξ ↦ sol.vHat ξ t) x

private lemma slice_cont {f fx ft : ℝ → ℝ → ℝ} (hf : IsC1OnStrip f fx ft)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun x ↦ f x t) (Icc (0 : ℝ) 1) :=
  ((isC1OnStrip_iff _ _ _).mp hf).1.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx ↦ ⟨hx, ht⟩

private lemma targetZ_slice_cont {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ContinuousOn (fun x ↦ targetZ sol x t) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, _, hz_c1, _, _, _, _⟩ := adaptiveTarget_c1_pde sol
  exact slice_cont hz_c1 ht

private lemma exp_weighted_sq_nonneg (α : ℝ) (f : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (α * x) * (f x) ^ 2 :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private lemma lyapV_nonneg {a : ℝ} (ha : 0 ≤ a) (d k : ℝ) (w z : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ lyapV a d k w z t := by
  rw [lyapV_def, lyapV1_def, lyapV2_def]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(d * x)) * (w x t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact add_nonneg h1 (mul_nonneg ha (exp_weighted_sq_nonneg k _))

private lemma lyapV3_nonneg (P : SystemParams) (e eps cTilde : ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ lyapV3 (lyapV3Weight P) P.gamma P.gamma1 e eps cTilde t := by
  rw [lyapV3_def]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  exact add_nonneg (add_nonneg h1 (mul_nonneg (lyapV3Weight_pos P).le
      (exp_weighted_sq_nonneg P.gamma _)))
    (mul_nonneg (div_nonneg (lyapV3Weight_pos P).le P.hgamma1.le) (spatialL2Sq_nonneg _))

private lemma exp_neg_integral_bounds {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Real.exp (-α) * spatialL2Sq f ≤ (∫ x in (0 : ℝ)..1, Real.exp (-(α * x)) * (f x) ^ 2) ∧
    (∫ x in (0 : ℝ)..1, Real.exp (-(α * x)) * (f x) ^ 2) ≤ spatialL2Sq f := by
  have hw : IntervalIntegrable (fun x ↦ Real.exp (-(α * x)) * (f x) ^ 2) volume 0 1 :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
      (hf.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  refine ⟨?_, ?_⟩
  · rw [spatialL2Sq_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hf2.const_mul _) hw fun x hx ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (sq_nonneg _)
  · rw [spatialL2Sq_def]
    exact intervalIntegral.integral_mono_on zero_le_one hw hf2 fun x hx ↦ by
      have h1 : Real.exp (-(α * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.1])
      nlinarith [sq_nonneg (f x)]

private lemma exp_pos_integral_bounds {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    spatialL2Sq f ≤ (∫ x in (0 : ℝ)..1, Real.exp (α * x) * (f x) ^ 2) ∧
    (∫ x in (0 : ℝ)..1, Real.exp (α * x) * (f x) ^ 2) ≤ Real.exp α * spatialL2Sq f := by
  have hw : IntervalIntegrable (fun x ↦ Real.exp (α * x) * (f x) ^ 2) volume 0 1 :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hf.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hf2 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  refine ⟨?_, ?_⟩
  · rw [spatialL2Sq_def]
    exact intervalIntegral.integral_mono_on zero_le_one hf2 hw fun x hx ↦ by
      nlinarith [Real.one_le_exp (mul_nonneg hα hx.1), sq_nonneg (f x)]
  · rw [spatialL2Sq_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one hw (hf2.const_mul _) fun x hx ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (sq_nonneg _)

private lemma spatialL2Sq_le_exp_mul_exp_neg_integral {α : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    spatialL2Sq f ≤ Real.exp α * ∫ x in (0 : ℝ)..1, Real.exp (-(α * x)) * (f x) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_integral_bounds hα hf).1 (Real.exp_pos α).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

private lemma spatialL2Sq_decomp_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialL2Sq f ≤ 2 * spatialL2Sq g + 2 * spatialL2Sq (fun x ↦ f x - g x) := by
  rw [spatialL2Sq_def, spatialL2Sq_def, spatialL2Sq_def]
  have h1 := ((hg.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 : ℝ)
  have h2 := (((hf.sub hg).pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul
    (2 : ℝ)
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one) (h1.add h2) fun x _ ↦ by
      change (f x) ^ 2 ≤ 2 * (g x) ^ 2 + 2 * (f x - g x) ^ 2
      nlinarith [sq_nonneg (f x - 2 * g x)]
  rwa [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm

private lemma spatialL2Sq_sub_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialL2Sq (fun x ↦ f x - g x) ≤ 2 * spatialL2Sq f + 2 * spatialL2Sq g := by
  rw [spatialL2Sq_def, spatialL2Sq_def, spatialL2Sq_def]
  have h1 := ((hf.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 : ℝ)
  have h2 := ((hg.pow 2).intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 : ℝ)
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (((hf.sub hg).pow 2).intervalIntegrable_of_Icc zero_le_one) (h1.add h2) fun x _ ↦ by
      change (f x - g x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (g x) ^ 2
      nlinarith [sq_nonneg (f x + g x)]
  rwa [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm

private lemma uHat_vHat_L2_le_lyapV {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let d := lyapDelta P
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    let Cv := 3 * LBar ^ 2 * Real.exp d + (3 + 3 * LBar ^ 2) / lyapA P
    let V := lyapV (lyapA P) d (lyapK P) sol.uHat (targetZ sol) t
    spatialL2Sq (fun x ↦ sol.uHat x t) ≤ Real.exp d * V ∧
    spatialL2Sq (fun x ↦ sol.vHat x t) ≤ Cv * V := by
  intro d LBar Cv V
  have ha := lyapA_pos P; have hc := slice_cont sol.hcHat_c1 ht
  have hu := slice_cont sol.huHat_c1 ht; have hv := slice_cont sol.hvHat_c1 ht
  have hz := targetZ_slice_cont sol ht
  have hv_inv : spatialL2Sq (fun x ↦ sol.vHat x t) ≤ 3 * LBar ^ 2 *
      spatialL2Sq (fun x ↦ sol.uHat x t) + (3 +
        3 * LBar ^ 2) * spatialL2Sq (fun x ↦ targetZ sol x t) := by
    have heq : spatialL2Sq (fun x ↦ sol.vHat x t) =
        spatialL2Sq (backsteppingTInv (inverseKernelLu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
          (inverseKernelLv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
          (fun x ↦ sol.uHat x t) (fun x ↦ targetZ sol x t)) := by
      rw [spatialL2Sq_def, spatialL2Sq_def]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [backsteppingTInv_backsteppingT P.hlam P.hmu hc hu hv hx]
    rw [heq]
    exact spatialL2Sq_backsteppingTInv_le (inverseBoundLBar_pos P.hlam P.hmu P.r P.cBar).le
      (continuousOn_inverseKernelLu P.hlam P.hmu P.r hc)
      (continuousOn_inverseKernelLv P.hlam P.hmu P.r hc)
      (fun p hp ↦ abs_inverseKernelLu_le P.hlam P.hmu hc (fun x hx ↦ sol.hcHat_bound x hx t ht) hp)
      (fun p hp ↦ abs_inverseKernelLv_le P.hlam P.hmu hc (fun x hx ↦ sol.hcHat_bound x hx t ht) hp)
      hu hz
  have hu1 : spatialL2Sq (fun x ↦ sol.uHat x t) ≤ Real.exp d * lyapV1 d sol.uHat t := by
    rw [lyapV1_def]; exact spatialL2Sq_le_exp_mul_exp_neg_integral (lyapDelta_pos P).le hu
  have hz1 : spatialL2Sq (fun x ↦ targetZ sol x t) ≤ lyapV2 (lyapK P) (targetZ sol) t := by
    rw [lyapV2_def]; exact (exp_pos_integral_bounds (lyapK_pos P).le hz).1
  have hV_eq : V = lyapV1 d sol.uHat t + lyapA P * lyapV2 (lyapK P) (targetZ sol) t :=
    lyapV_def _ _ _ _ _ _
  have hV1_nn : 0 ≤ lyapV1 d sol.uHat t := by
    rw [lyapV1_def]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hV2_nn : 0 ≤ lyapV2 (lyapK P) (targetZ sol) t := by
    rw [lyapV2_def]; exact exp_weighted_sq_nonneg (lyapK P) _
  refine ⟨hu1.trans (mul_le_mul_of_nonneg_left
      (by rw [hV_eq]; exact le_add_of_nonneg_right (mul_nonneg ha.le hV2_nn)) (Real.exp_pos _).le),
    ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ 3 * LBar ^ 2 by positivity)
  have h2 : (3 + 3 * LBar ^ 2) * spatialL2Sq (fun x ↦ targetZ sol x t) ≤
      ((3 + 3 * LBar ^ 2) / lyapA P) * (lyapA P * lyapV2 (lyapK P) (targetZ sol) t) :=
    (mul_le_mul_of_nonneg_left hz1 (by positivity)).trans_eq (by field_simp [ha.ne'])
  dsimp only [Cv]; rw [hV_eq]
  nlinarith [mul_nonneg (show 0 ≤
    3 * LBar ^ 2 * Real.exp d by positivity) (mul_nonneg ha.le hV2_nn),
    mul_nonneg (show 0 ≤ (3 + 3 * LBar ^ 2) / lyapA P by positivity) hV1_nn]

/-! ## Section 2: Part B — Pointwise-in-Space Boundedness, `L² ∩ L∞`, and Regulation to `0` -/

private lemma abs_integral_mul_le {K f : ℝ → ℝ} {M : ℝ} (hK : ContinuousOn K (Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hbd : ∀ ξ ∈ Icc (0 : ℝ) 1, |K ξ| ≤ M) :
    |∫ ξ in (0 : ℝ)..1, K ξ * f ξ| ≤ M * ∫ ξ in (0 : ℝ)..1, |f ξ| := by
  have hmono : ∫ ξ in (0 : ℝ)..1, |K ξ * f ξ| ≤ ∫ ξ in (0 : ℝ)..1, M * |f ξ| :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hK.mul hf).abs.intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul hf.abs).intervalIntegrable_of_Icc zero_le_one) fun ξ hξ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd ξ hξ) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hmono

private lemma abs_integral_L1_sq_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ ξ in (0 : ℝ)..1, |f ξ|) ^ 2 ≤ spatialL2Sq f := by
  have hcs := intervalIntegral_cauchy_schwarz zero_le_one hf (continuousOn_const (c := (1 : ℝ)))
  simp only [abs_one, mul_one, one_pow, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hcs
  rwa [spatialL2Sq_def]

private lemma staticTarget_beta1_sq_le {P : SystemParams} {c : ℝ → ℝ}
    {KuHat KvHat : ℝ × ℝ → ℝ → ℝ} (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ}
    (hε : ε < approxEpsZero P)
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) :
    let KuS := kernelKu P.lam P.mu P.r c
    let KvS := kernelKv P.lam P.mu P.r c
    let β := fun x t ↦ backsteppingT KuS KvS (fun ξ ↦ sol.u ξ t) (fun ξ ↦ sol.v ξ t) x
    let V := fun t ↦ lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat (targetZ sol) t
    let E := errorEnergy P (fun x t ↦ sol.u x t - sol.uHat x t) (fun x t ↦ sol.v x t - sol.vHat x t)
    ∃ C_β : ℝ, 0 ≤ C_β ∧ ∀ t ∈ Ici (0 : ℝ), (β 1 t) ^ 2 ≤ C_β * (V t + E t) := by
  intro KuS KvS β V E
  obtain ⟨_, _, _, _, _, _, hbc1⟩ := staticTarget_c1_pde sol
  set KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
  set M := KBar + approxEpsZero P; set d := lyapDelta P
  set LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  set Cv := 3 * LBar ^ 2 * Real.exp d + (3 + 3 * LBar ^ 2) / lyapA P
  set C0 := 3 * (Real.exp d + Cv) + 2 * (Real.exp P.gamma + 1 / lyapV3Weight P)
  have hKBar_pos := kernelBoundKBar_pos P.hlam P.hmu P.r P.cBar
  have hC0_nn : 0 ≤ C0 := by
    have := lyapA_pos P; have := lyapV3Weight_pos P; dsimp [C0, Cv]; positivity
  refine ⟨4 * M ^ 2 * C0, by positivity, fun t ht ↦ ?_⟩
  have hu := slice_cont sol.hu_c1 ht; have hv := slice_cont sol.hv_c1 ht
  have huH := slice_cont sol.huHat_c1 ht; have hvH := slice_cont sol.hvHat_c1 ht
  have hcH := slice_cont sol.hcHat_c1 ht
  have hKuS_c : ContinuousOn (fun ξ ↦ KuS (1, ξ)) (Icc 0 1) :=
    (continuousOn_kernelKu P.hlam P.hmu P.r sol.hc_cont).comp
      (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, le_rfl⟩
  have hKvS_c : ContinuousOn (fun ξ ↦ KvS (1, ξ)) (Icc 0 1) :=
    (continuousOn_kernelKv P.hlam P.hmu P.r sol.hc_cont).comp
      (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, le_rfl⟩
  have hKHat_bd : ∀ ξ ∈ Icc (0 : ℝ) 1, |KuHat (1, ξ) t| ≤ M ∧ |KvHat (1, ξ) t| ≤ M := fun ξ hξ ↦ by
    have hp : (1, ξ) ∈ kernelTriangle := ⟨hξ.1, hξ.2, le_rfl⟩
    have ⟨hdu, hdv⟩ := happrox t ht ξ hξ
    have hKu_b := abs_kernelKu_le (r := P.r) P.hlam P.hmu hcH
      (fun x hx ↦ sol.hcHat_bound x hx t ht) hp
    have hKv_b := abs_kernelKv_le (r := P.r) P.hlam P.hmu hcH
      (fun x hx ↦ sol.hcHat_bound x hx t ht) hp
    have h1 := abs_sub_abs_le_abs_sub (KuHat (1, ξ) t)
      (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ))
    have h2 := abs_sub_abs_le_abs_sub (KvHat (1, ξ) t)
      (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ))
    exact ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
  have hU_le : |approxControlU KuHat KvHat sol.uHat sol.vHat t| ≤
      M * (∫ ξ in (0 : ℝ)..1, |sol.uHat ξ t|) + M * (∫ ξ in (0 : ℝ)..1, |sol.vHat ξ t|) := by
    rw [approxControlU_def]
    have hi1 : IntervalIntegrable (fun ξ ↦ KuHat (1, ξ) t * sol.uHat ξ t) volume 0 1 :=
      ((sol.hKuHat_cont t ht).mul huH).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun ξ ↦ KvHat (1, ξ) t * sol.vHat ξ t) volume 0 1 :=
      ((sol.hKvHat_cont t ht).mul hvH).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add hi1 hi2]
    exact (abs_add_le _ _).trans (add_le_add
      (abs_integral_mul_le (sol.hKuHat_cont t ht) huH fun ξ hξ ↦ (hKHat_bd ξ hξ).1)
      (abs_integral_mul_le (sol.hKvHat_cont t ht) hvH fun ξ hξ ↦ (hKHat_bd ξ hξ).2))
  have hIu_le : |∫ ξ in (0 : ℝ)..1, KuS (1, ξ) * sol.u ξ t| ≤
      M * ∫ ξ in (0 : ℝ)..1, |sol.u ξ t| :=
    abs_integral_mul_le hKuS_c hu fun ξ hξ ↦ by
      have hb := abs_kernelKu_le (r := P.r) P.hlam P.hmu sol.hc_cont sol.hc_bound (p := (1, ξ))
        ⟨hξ.1, hξ.2, le_rfl⟩
      dsimp [M]; linarith [approxEpsZero_pos P]
  have hIv_le : |∫ ξ in (0 : ℝ)..1, KvS (1, ξ) * sol.v ξ t| ≤
      M * ∫ ξ in (0 : ℝ)..1, |sol.v ξ t| :=
    abs_integral_mul_le hKvS_c hv fun ξ hξ ↦ by
      have hb := abs_kernelKv_le (r := P.r) P.hlam P.hmu sol.hc_cont sol.hc_bound (p := (1, ξ))
        ⟨hξ.1, hξ.2, le_rfl⟩
      dsimp [M]; linarith [approxEpsZero_pos P]
  have habs_b1 : |β 1 t| ≤ M * ((∫ ξ in (0 : ℝ)..1, |sol.uHat ξ t|) +
      (∫ ξ in (0 : ℝ)..1, |sol.vHat ξ t|) + (∫ ξ in (0 : ℝ)..1, |sol.u ξ t|) +
      ∫ ξ in (0 : ℝ)..1, |sol.v ξ t|) := by
    have hb1_eq : β 1 t = approxControlU KuHat KvHat sol.uHat sol.vHat t -
        (∫ ξ in (0 : ℝ)..1, KuS (1, ξ) * sol.u ξ t) -
        ∫ ξ in (0 : ℝ)..1, KvS (1, ξ) * sol.v ξ t := hbc1 t ht
    rw [hb1_eq]
    linarith [abs_sub (approxControlU KuHat KvHat sol.uHat sol.vHat t -
        ∫ ξ in (0 : ℝ)..1, KuS (1, ξ) * sol.u ξ t) (∫ ξ in (0 : ℝ)..1, KvS (1, ξ) * sol.v ξ t),
      abs_sub (approxControlU KuHat KvHat sol.uHat sol.vHat t)
        (∫ ξ in (0 : ℝ)..1, KuS (1, ξ) * sol.u ξ t)]
  have hsq_b1 : (β 1 t) ^ 2 ≤ 4 * M ^ 2 * (spatialL2Sq (fun x ↦ sol.uHat x t) +
      spatialL2Sq (fun x ↦ sol.vHat x t) + spatialL2Sq (fun x ↦ sol.u x t) +
      spatialL2Sq (fun x ↦ sol.v x t)) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs_b1 2; rw [sq_abs, mul_pow] at hpow
    set a1 := ∫ ξ in (0 : ℝ)..1, |sol.uHat ξ t|; set a2 := ∫ ξ in (0 : ℝ)..1, |sol.vHat ξ t|
    set a3 := ∫ ξ in (0 : ℝ)..1, |sol.u ξ t|; set a4 := ∫ ξ in (0 : ℝ)..1, |sol.v ξ t|
    have h4 : (a1 + a2 + a3 + a4) ^ 2 ≤ 4 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
      nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
        sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a3 - a4)]
    have hcs_sum : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 ≤ spatialL2Sq (fun x ↦ sol.uHat x t) +
        spatialL2Sq (fun x ↦ sol.vHat x t) + spatialL2Sq (fun x ↦ sol.u x t) +
        spatialL2Sq (fun x ↦ sol.v x t) :=
      add_le_add (add_le_add (add_le_add (abs_integral_L1_sq_le huH) (abs_integral_L1_sq_le hvH))
        (abs_integral_L1_sq_le hu)) (abs_integral_L1_sq_le hv)
    nlinarith [sq_nonneg M]
  have ⟨huH_V, hvH_V⟩ := uHat_vHat_L2_le_lyapV sol ht
  have he_E : spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) ≤ Real.exp P.gamma * E t := by
    have h1 := spatialL2Sq_le_exp_mul_exp_neg_integral P.hgamma.le (hu.sub huH)
    have h2 : (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (sol.u x t - sol.uHat x t) ^ 2) ≤
        E t := by
      dsimp only [E]; rw [errorEnergy_def]
      exact le_add_of_nonneg_right (mul_nonneg (lyapV3Weight_pos P).le
        (exp_weighted_sq_nonneg P.gamma _))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have heps_E : spatialL2Sq (fun x ↦ sol.v x t - sol.vHat x t) ≤ (1 / lyapV3Weight P) * E t := by
    have hp := lyapV3Weight_pos P
    have h2 : lyapV3Weight P *
        (∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (sol.v x t - sol.vHat x t) ^ 2) ≤ E t := by
      dsimp only [E]; rw [errorEnergy_def]
      exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    exact ((le_div_iff₀' hp).mpr ((mul_le_mul_of_nonneg_left
      (exp_pos_integral_bounds P.hgamma.le (hv.sub hvH)).1 hp.le).trans h2)).trans_eq
        (one_div_mul_eq_div _ _).symm
  have hsum_le : spatialL2Sq (fun x ↦ sol.uHat x t) + spatialL2Sq (fun x ↦ sol.vHat x t) +
      spatialL2Sq (fun x ↦ sol.u x t) + spatialL2Sq (fun x ↦ sol.v x t) ≤ C0 * (V t + E t) := by
    have ha := lyapA_pos P; have hp := lyapV3Weight_pos P
    have hV_nn : 0 ≤ V t := lyapV_nonneg ha.le _ _ _ _ _
    have hE_nn : 0 ≤ E t := errorEnergy_nonneg P _ _ t
    have h3_nn : 0 ≤ 3 * (Real.exp d + Cv) := by dsimp [Cv]; positivity
    have h2_nn : 0 ≤ 2 * (Real.exp P.gamma + 1 / lyapV3Weight P) := by positivity
    dsimp [C0]; nlinarith [spatialL2Sq_decomp_le hu huH, spatialL2Sq_decomp_le hv hvH]
  exact hsq_b1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))

private lemma tendsto_window_sSup_zero {F : ℝ → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hF_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ F t) (hF_tend : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun t ↦ sSup (F '' Icc (t - Δ) t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hF_tend ⊢
  intro η hη
  obtain ⟨T₀, hT₀⟩ := hF_tend (η / 2) (half_pos hη)
  refine ⟨max T₀ 0 + Δ, fun t ht ↦ ?_⟩
  have hne : (F '' Icc (t - Δ) t).Nonempty := ⟨F t, t, ⟨by linarith, le_rfl⟩, rfl⟩
  have h0_le : 0 ≤ sSup (F '' Icc (t - Δ) t) := Real.sSup_nonneg
    (by rintro _ ⟨s, hs, rfl⟩; exact hF_nn s (mem_Ici.mpr (by linarith [hs.1, le_max_right T₀ 0])))
  have hle_half : sSup (F '' Icc (t - Δ) t) ≤ η / 2 := csSup_le hne <| by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := hT₀ s (by linarith [hs.1, le_max_left T₀ 0])
    rw [Real.dist_eq, sub_zero] at h1; exact (le_abs_self _).trans h1.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0_le]; linarith

private lemma isLinfInTime_of_continuousOn_tendsto {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici (0 : ℝ))) (hg_tend : Tendsto g atTop (𝓝 0)) :
    IsLinfInTime g := by
  rw [isLinfInTime_iff]
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg_tend 1 one_pos
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) (max T₀ 0) ⊆ Ici (0 : ℝ)))
  refine ⟨max M₀ 1, fun t ht ↦ ?_⟩
  rcases le_total t (max T₀ 0) with hle | hge
  · have h := hM₀ t ⟨ht, hle⟩; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  · have h := hT₀ t ((le_max_left T₀ 0).trans hge)
    rw [Real.dist_eq, sub_zero] at h; exact h.le.trans (le_max_right _ _)

private lemma regulation_of_sq_window_sup_le {g F₁ F₂ : ℝ → ℝ} {C Δ : ℝ} (hΔ : 0 < Δ)
    (hg_cont : ContinuousOn g (Ici (0 : ℝ))) (hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t)
    (hF₁_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ F₁ t) (hF₂_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ F₂ t)
    (hF₁_tend : Tendsto F₁ atTop (𝓝 0)) (hF₂_tend : Tendsto F₂ atTop (𝓝 0))
    (hF₁_wsup : IntegrableOn (fun t ↦ sSup (F₁ '' Icc (t - Δ) t)) (Ici (2 * Δ)) volume)
    (hF₂_wsup : IntegrableOn (fun t ↦ sSup (F₂ '' Icc (t - Δ) t)) (Ici (2 * Δ)) volume)
    (hle : ∀ t ∈ Ici (2 * Δ),
      (g t) ^ 2 ≤ C * (sSup (F₁ '' Icc (t - Δ) t) + sSup (F₂ '' Icc (t - Δ) t))) :
    IsL2InTime g ∧ IsLinfInTime g ∧ Tendsto g atTop (𝓝 0) := by
  have hL2 : IsL2InTime g := by
    rw [isL2InTime_iff]
    have h0 : IntegrableOn (fun t ↦ (g t) ^ 2) (Icc (0 : ℝ) (2 * Δ)) volume :=
      ((hg_cont.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc
    have htail : IntegrableOn (fun t ↦ (g t) ^ 2) (Ici (2 * Δ)) volume := by
      refine ((hF₁_wsup.add hF₂_wsup).const_mul C).mono'
        (((hg_cont.pow 2).mono (Ici_subset_Ici.mpr (by linarith))).aestronglyMeasurable
          measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle t ht
    have hunion : Ici (0 : ℝ) = Icc (0 : ℝ) (2 * Δ) ∪ Ici (2 * Δ) := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t (2 * Δ)).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left (fun ht ↦ by linarith)⟩
    rw [hunion]; exact h0.union htail
  have hsq_tend : Tendsto (fun t ↦ (g t) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t ↦ sq_nonneg (g t))
      (eventually_atTop.mpr ⟨2 * Δ, fun t ht ↦ hle t ht⟩)
      (by simpa using ((tendsto_window_sSup_zero hΔ hF₁_nn hF₁_tend).add
        (tendsto_window_sSup_zero hΔ hF₂_nn hF₂_tend)).const_mul C)
  have htend : Tendsto g atTop (𝓝 0) :=
    (by simpa [Real.sqrt_zero] using hsq_tend.sqrt : Tendsto (fun t ↦ Real.sqrt ((g t) ^ 2))
      atTop (𝓝 0)).congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
                              exact Real.sqrt_sq (hg_nn t ht))
  exact ⟨hL2, isLinfInTime_of_continuousOn_tendsto hg_cont htend, htend⟩

private lemma regulation_of_le_linear_comb {g f₁ f₂ : ℝ → ℝ} {A B : ℝ}
    (hg_cont : ContinuousOn g (Ici (0 : ℝ))) (hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t)
    (hle : ∀ t ∈ Ici (0 : ℝ), g t ≤ A * f₁ t + B * f₂ t)
    (hf₁ : IsL2InTime f₁ ∧ IsLinfInTime f₁ ∧ Tendsto f₁ atTop (𝓝 0))
    (hf₂ : IsL2InTime f₂ ∧ IsLinfInTime f₂ ∧ Tendsto f₂ atTop (𝓝 0)) :
    IsL2InTime g ∧ IsLinfInTime g ∧ Tendsto g atTop (𝓝 0) := by
  have hL2 : IsL2InTime g := by
    rw [isL2InTime_iff]
    refine ((((isL2InTime_iff _).mp hf₁.1).const_mul (2 * A ^ 2)).add
        (((isL2InTime_iff _).mp hf₂.1).const_mul (2 * B ^ 2))).mono'
      ((hg_cont.pow 2).aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have hsq := pow_le_pow_left₀ (hg_nn t ht) (hle t ht) 2
    nlinarith [sq_nonneg (A * f₁ t - B * f₂ t)]
  have htend : Tendsto g atTop (𝓝 0) :=
    squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht ↦ hg_nn t ht⟩)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ hle t ht⟩)
      (by simpa using (hf₁.2.2.const_mul A).add (hf₂.2.2.const_mul B))
  exact ⟨hL2, isLinfInTime_of_continuousOn_tendsto hg_cont htend, htend⟩

private lemma abs_volterra_Linf_le {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {LBar x : ℝ}
    (hLBar : 0 ≤ LBar) (hx : x ∈ Icc (0 : ℝ) 1) (hK : ContinuousOn K kernelTriangle)
    (hK_bd : ∀ p ∈ kernelTriangle, |K p| ≤ LBar) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    |∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ| ≤ LBar * spatialLinfNorm f := by
  have hKx : ContinuousOn (fun ξ ↦ K (x, ξ)) (Icc 0 x) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
  have hmono : ∫ ξ in (0 : ℝ)..x, |K (x, ξ) * f ξ| ≤ ∫ _ in (0 : ℝ)..x, LBar * spatialLinfNorm f :=
    intervalIntegral.integral_mono_on hx.1
      ((hKx.mul (hf.mono (Icc_subset_Icc_right hx.2))).abs.intervalIntegrable_of_Icc hx.1)
      intervalIntegrable_const fun ξ hξ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hK_bd (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩)
          (abs_le_spatialLinfNorm hf ⟨hξ.1, hξ.2.trans hx.2⟩) (abs_nonneg _) hLBar
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
    (hmono.trans (mul_le_of_le_one_left (mul_nonneg hLBar (spatialLinfNorm_nonneg _)) hx.2))

private lemma spatialLinfNorm_le_add_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialLinfNorm g ≤ 1 * spatialLinfNorm f + 1 * spatialLinfNorm (fun x ↦ f x - g x) :=
  spatialLinfNorm_le_of_forall fun x hx ↦ by
    have h1 := abs_le_spatialLinfNorm hf hx
    have h2 : |f x - g x| ≤ spatialLinfNorm (fun x ↦ f x - g x) :=
      abs_le_spatialLinfNorm (f := fun x ↦ f x - g x) (hf.sub hg) hx
    have htri : |g x| ≤ |f x| + |f x - g x| := by
      calc |g x| = |f x - (f x - g x)| := by ring_nf
        _ ≤ |f x| + |f x - g x| := abs_sub _ _
    linarith

/-- Pointwise-in-space `L² ∩ L∞` regularity and asymptotic regulation to `0` for `u, v, û, v̂`
(`IFAC_TrafficFlow.tex`, Theorem 3, Part B, lines 369–435). -/
theorem state_Linf_regulation {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < approxEpsZero P)
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) :
    (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) ∧
      IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) atTop (𝓝 0)) ∧
    (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) ∧
      IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) atTop (𝓝 0)) ∧
    (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.uHat x t)) ∧
      IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.uHat x t)) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.uHat x t)) atTop (𝓝 0)) ∧
    (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.vHat x t)) ∧
      IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.vHat x t)) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.vHat x t)) atTop (𝓝 0)) := by
  let KuS := kernelKu P.lam P.mu P.r c; let KvS := kernelKv P.lam P.mu P.r c
  let β := fun x t ↦ backsteppingT KuS KvS (fun ξ ↦ sol.u ξ t) (fun ξ ↦ sol.v ξ t) x
  let V := fun t ↦ lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat (targetZ sol) t
  let E := errorEnergy P (fun x t ↦ sol.u x t - sol.uHat x t) (fun x t ↦ sol.v x t - sol.vHat x t)
  obtain ⟨_, _, hβ_c1, hα_pde, hβ_pde, hbc0, _⟩ := staticTarget_c1_pde sol
  obtain ⟨C_β, hC_β_nn, hβ1_sq⟩ := staticTarget_beta1_sq_le sol hε happrox
  set Δ := 1 / P.lam + 1 / P.mu
  have hΔ : 0 < Δ := add_pos (div_pos one_pos P.hlam) (div_pos one_pos P.hmu)
  obtain ⟨⟨_, _, hV_tend⟩, hV_wsup, _⟩ := target_lyapV_properties sol hε0 hε happrox
  obtain ⟨_, _, _, _, hV_d, _, _, _, _, _, _, _, _, _, hV_nn⟩ :=
    target_lyapV_deriv_le sol hε0 hε happrox
  have hV_cont : ContinuousOn V (Ici (0 : ℝ)) := fun t ht ↦ (hV_d t ht).continuousWithinAt
  have hu_L2 := (state_L2_in_L2_cap_Linf sol hε0 hε happrox).1.1
  obtain ⟨hE_tend, hE_wsup⟩ := error_L2_tendsto_zero sol hu_L2 Δ hΔ
  obtain ⟨_, _, hE_d, _⟩ := error_energy_deriv_le sol
  have hE_cont : ContinuousOn E (Ici (0 : ℝ)) := fun t ht ↦ (hE_d t ht).continuousWithinAt
  have hE_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ E t := fun t _ ↦ errorEnergy_nonneg P _ _ t
  have hβ1_wsup : ∀ t ∈ Ici (2 * Δ), ∀ s ∈ Icc (t - Δ) t,
      (β 1 s) ^ 2 ≤ C_β * (sSup (V '' Icc (t - Δ) t) + sSup (E '' Icc (t - Δ) t)) :=
    fun t ht s hs ↦ by
      have hsub : Icc (t - Δ) t ⊆ Ici (0 : ℝ) :=
        Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by linarith [mem_Ici.mp ht]))
      have hV_le := le_csSup (isCompact_Icc.image_of_continuousOn (hV_cont.mono hsub)).bddAbove
        ⟨s, hs, rfl⟩
      have hE_le := le_csSup (isCompact_Icc.image_of_continuousOn (hE_cont.mono hsub)).bddAbove
        ⟨s, hs, rfl⟩
      exact (hβ1_sq s (hsub hs)).trans (mul_le_mul_of_nonneg_left (add_le_add hV_le hE_le) hC_β_nn)
  have hβ_reg := regulation_of_sq_window_sup_le (C := C_β) hΔ
    (continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp hβ_c1).1)
    (fun _ _ ↦ spatialLinfNorm_nonneg _) hV_nn hE_nn hV_tend hE_tend (hV_wsup Δ hΔ) hE_wsup
    fun t ht ↦ by
      set B := C_β * (sSup (V '' Icc (t - Δ) t) + sSup (E '' Icc (t - Δ) t))
      have hB_nn : 0 ≤ B := (sq_nonneg (β 1 t)).trans (hβ1_wsup t ht t ⟨by linarith, le_rfl⟩)
      have hlinf : spatialLinfNorm (fun x ↦ β x t) ≤ Real.sqrt B :=
        spatialLinfNorm_le_of_forall fun x hx ↦ by
          have h1x : (1 - x) / P.mu ≤ 1 / P.mu :=
            div_le_div_of_nonneg_right (by linarith [hx.1]) P.hmu.le
          have hnn_s : 0 ≤ (1 - x) / P.mu := div_nonneg (sub_nonneg.mpr hx.2) P.hmu.le
          dsimp only [β]
          rw [transport_beta_eq P.hmu hβ_c1 hβ_pde hx
            (by linarith [mem_Ici.mp ht, div_pos one_pos P.hlam])]
          exact Real.le_sqrt_of_sq_le (by
            rw [sq_abs]
            exact hβ1_wsup t ht _ ⟨by dsimp [Δ]; linarith [div_pos one_pos P.hlam], by linarith⟩)
      have hsq := pow_le_pow_left₀ (spatialLinfNorm_nonneg _) hlinf 2
      rwa [Real.sq_sqrt hB_nn] at hsq
  have hu_reg := regulation_of_sq_window_sup_le (C := P.r ^ 2 * C_β) hΔ
    (continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.hu_c1).1)
    (fun _ _ ↦ spatialLinfNorm_nonneg _) hV_nn hE_nn hV_tend hE_tend (hV_wsup Δ hΔ) hE_wsup
    fun t ht ↦ by
      set B := P.r ^ 2 * C_β * (sSup (V '' Icc (t - Δ) t) + sSup (E '' Icc (t - Δ) t))
      have hB_nn : 0 ≤ B := by
        have h0 := (sq_nonneg (β 1 t)).trans (hβ1_wsup t ht t ⟨by linarith, le_rfl⟩)
        dsimp [B]; rw [mul_assoc]; exact mul_nonneg (sq_nonneg P.r) h0
      have hlinf : spatialLinfNorm (fun x ↦ sol.u x t) ≤ Real.sqrt B :=
        spatialLinfNorm_le_of_forall fun x hx ↦ by
          have hxl : x / P.lam ≤ 1 / P.lam := div_le_div_of_nonneg_right hx.2 P.hlam.le
          have hxl_nn : 0 ≤ x / P.lam := div_nonneg hx.1 P.hlam.le
          rw [transport_alpha_eq_of_beta P.hlam P.hmu sol.hu_c1 hβ_c1 hα_pde hβ_pde hbc0 hx
            (by linarith [mem_Ici.mp ht])]
          refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs, mul_pow]
          exact (mul_le_mul_of_nonneg_left
            (hβ1_wsup t ht _ ⟨by dsimp [Δ]; linarith, by linarith [div_pos one_pos P.hmu]⟩)
            (sq_nonneg P.r)).trans_eq (by dsimp [B]; ring)
      have hsq := pow_le_pow_left₀ (spatialLinfNorm_nonneg _) hlinf 2
      rwa [Real.sq_sqrt hB_nn] at hsq
  set LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  have hLBar_nn : 0 ≤ LBar := (inverseBoundLBar_pos P.hlam P.hmu P.r P.cBar).le
  have hv_reg := regulation_of_le_linear_comb (A := 1 + LBar) (B := LBar)
    (continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.hv_c1).1)
    (fun _ _ ↦ spatialLinfNorm_nonneg _) (fun t ht ↦ spatialLinfNorm_le_of_forall fun x hx ↦ by
      have hu_s := slice_cont sol.hu_c1 ht; have hv_s := slice_cont sol.hv_c1 ht
      have hβ_s := slice_cont hβ_c1 ht
      rw [(backsteppingTInv_backsteppingT (r := P.r) P.hlam P.hmu sol.hc_cont hu_s hv_s hx).symm,
        backsteppingTInv_def]
      have hI1 := abs_volterra_Linf_le hLBar_nn hx
        (continuousOn_inverseKernelLu P.hlam P.hmu P.r sol.hc_cont)
        (fun p hp ↦ abs_inverseKernelLu_le P.hlam P.hmu sol.hc_cont sol.hc_bound hp) hu_s
      have hI2 := abs_volterra_Linf_le hLBar_nn hx
        (continuousOn_inverseKernelLv P.hlam P.hmu P.r sol.hc_cont)
        (fun p hp ↦ abs_inverseKernelLv_le P.hlam P.hmu sol.hc_cont sol.hc_bound hp) hβ_s
      have hβx := abs_le_spatialLinfNorm hβ_s hx
      linarith [abs_add_le (β x t + ∫ ξ in (0 : ℝ)..x, inverseKernelLu P.lam P.mu P.r c (x, ξ) *
          sol.u ξ t) (∫ ξ in (0 : ℝ)..x, inverseKernelLv P.lam P.mu P.r c (x, ξ) * β ξ t),
        abs_add_le (β x t) (∫ ξ in (0 : ℝ)..x, inverseKernelLu P.lam P.mu P.r c (x,
          ξ) * sol.u ξ t)])
    hβ_reg hu_reg
  obtain ⟨heps_reg, he_reg⟩ := error_Linf_regulation sol hu_reg.1 hu_reg.2.1 hu_reg.2.2
  have huH_reg := regulation_of_le_linear_comb (A := 1) (B := 1)
    (continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.huHat_c1).1)
    (fun _ _ ↦ spatialLinfNorm_nonneg _)
    (fun t ht ↦ spatialLinfNorm_le_add_sub (slice_cont sol.hu_c1 ht) (slice_cont sol.huHat_c1 ht))
    hu_reg he_reg
  have hvH_reg := regulation_of_le_linear_comb (A := 1) (B := 1)
    (continuousOn_spatialLinfNorm ((isC1OnStrip_iff _ _ _).mp sol.hvHat_c1).1)
    (fun _ _ ↦ spatialLinfNorm_nonneg _)
    (fun t ht ↦ spatialLinfNorm_le_add_sub (slice_cont sol.hv_c1 ht) (slice_cont sol.hvHat_c1 ht))
    hv_reg heps_reg
  exact ⟨hu_reg, hv_reg, huH_reg, hvH_reg⟩

/-! ## Section 3: Part C — Norm Equivalence and Global Stability Estimate (`\eqref{eq:S(t)}`) -/

/-- Explicit lower norm-equivalence constant `k₁ > 0` satisfying `k₁ S(t) ≤ V₄(t)`. -/
def lyapK1 (P : SystemParams) : ℝ :=
  let a := lyapA P; let d := lyapDelta P
  let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  1 / (2 * Real.exp P.gamma + (2 + P.gamma1) / a + 3 * Real.exp d +
    3 * (3 * LBar ^ 2 * Real.exp d + (3 + 3 * LBar ^ 2) / a))

theorem lyapK1_def (P : SystemParams) : lyapK1 P =
    let a := lyapA P; let d := lyapDelta P
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    1 / (2 * Real.exp P.gamma + (2 + P.gamma1) / a + 3 * Real.exp d +
      3 * (3 * LBar ^ 2 * Real.exp d + (3 + 3 * LBar ^ 2) / a)) := by rfl

theorem lyapK1_pos (P : SystemParams) : 0 < lyapK1 P := by
  rw [lyapK1_def]; have := lyapA_pos P; have := P.hgamma1; positivity

/-- Explicit upper norm-equivalence constant `k₂ > 0` satisfying `V₄(t) ≤ k₂ S(t)`. -/
def lyapK2 (P : SystemParams) : ℝ :=
  let a := lyapA P; let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
  3 + 2 * a * Real.exp P.gamma + a * Real.exp (lyapK P) * (3 + 3 * KBar ^ 2) + a / P.gamma1

theorem lyapK2_def (P : SystemParams) : lyapK2 P =
    let a := lyapA P; let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
    3 + 2 * a * Real.exp P.gamma + a * Real.exp (lyapK P) * (3 + 3 * KBar ^ 2) + a / P.gamma1 := by
  rfl

theorem lyapK2_pos (P : SystemParams) : 0 < lyapK2 P := by
  rw [lyapK2_def]; have := lyapA_pos P; have := P.hgamma1; positivity

/-- Norm equivalence `k₁ S(t) ≤ V₄(t) ≤ k₂ S(t)` between the combined Lyapunov functional
`V₄ = V₃ + V` and the state-and-estimation norm `S` (`IFAC_TrafficFlow.tex`, lines 436–460). -/
theorem lyapV4_norm_equiv {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let e := fun x s ↦ sol.u x s - sol.uHat x s
    let eps := fun x s ↦ sol.v x s - sol.vHat x s
    let cTilde := fun x s ↦ c x - sol.cHat x s
    let z := fun x s ↦ backsteppingT
      (kernelKu P.lam P.mu P.r (fun y ↦ sol.cHat y s))
      (kernelKv P.lam P.mu P.r (fun y ↦ sol.cHat y s))
      (fun ξ ↦ sol.uHat ξ s) (fun ξ ↦ sol.vHat ξ s) x
    let V4 := lyapV3 (lyapV3Weight P) P.gamma P.gamma1 e eps cTilde t +
      lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat z t
    let S := stateNormS sol.u sol.v sol.uHat sol.vHat cTilde t
    lyapK1 P * S ≤ V4 ∧ V4 ≤ lyapK2 P * S := by
  intro e eps cTilde z V4 S
  set a := lyapA P; set d := lyapDelta P; set k := lyapK P
  set KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
  set LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  set V3t := lyapV3 (lyapV3Weight P) P.gamma P.gamma1 e eps cTilde t
  set Vt := lyapV a d k sol.uHat z t
  have ha : 0 < a := lyapA_pos P
  have hp_eq : lyapV3Weight P = a := by dsimp [a]; rw [lyapV3Weight_def, lyapA_def]
  have hu := slice_cont sol.hu_c1 ht; have hv := slice_cont sol.hv_c1 ht
  have huH := slice_cont sol.huHat_c1 ht; have hvH := slice_cont sol.hvHat_c1 ht
  have hcH := slice_cont sol.hcHat_c1 ht; have hz_s := targetZ_slice_cont sol ht
  have hS_eq : S = spatialL2Sq (fun x ↦ sol.u x t) + spatialL2Sq (fun x ↦ sol.v x t) +
      spatialL2Sq (fun x ↦ sol.uHat x t) + spatialL2Sq (fun x ↦ sol.vHat x t) +
      spatialL2Sq (fun x ↦ cTilde x t) := stateNormS_def _ _ _ _ _ _
  have hV4_eq : V4 = V3t + Vt := rfl
  refine ⟨?_, ?_⟩
  · set Cv := 3 * LBar ^ 2 * Real.exp d + (3 + 3 * LBar ^ 2) / a
    set M1 := 2 * Real.exp P.gamma + (2 + P.gamma1) / a + 3 * Real.exp d + 3 * Cv
    have hM1_pos : 0 < M1 := by have := P.hgamma1; dsimp [M1, Cv]; positivity
    have ⟨huH_V, hvH_V⟩ := uHat_vHat_L2_le_lyapV sol ht
    have hI1_nn : 0 ≤ ∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hI2_nn : 0 ≤ a * ∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2 :=
      mul_nonneg ha.le (exp_weighted_sq_nonneg P.gamma _)
    have hI3_nn : 0 ≤ a / P.gamma1 * spatialL2Sq (fun x ↦ cTilde x t) :=
      mul_nonneg (div_nonneg ha.le P.hgamma1.le) (spatialL2Sq_nonneg _)
    have hV3_eq : V3t = (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2) +
        a * (∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2) +
        (a / P.gamma1) * spatialL2Sq (fun x ↦ cTilde x t) := by
      dsimp [V3t]; rw [lyapV3_def, hp_eq]
    have he_c : ContinuousOn (fun x ↦ e x t) (Icc (0 : ℝ) 1) := hu.sub huH
    have heps_c : ContinuousOn (fun x ↦ eps x t) (Icc (0 : ℝ) 1) := hv.sub hvH
    have he_V3 : spatialL2Sq (fun x ↦ e x t) ≤ Real.exp P.gamma * V3t :=
      (spatialL2Sq_le_exp_mul_exp_neg_integral P.hgamma.le he_c).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
    have heps_V3 : spatialL2Sq (fun x ↦ eps x t) ≤ (1 / a) * V3t :=
      ((le_div_iff₀' ha).mpr ((mul_le_mul_of_nonneg_left
        (exp_pos_integral_bounds P.hgamma.le heps_c).1 ha.le).trans (by linarith))).trans_eq
        (one_div_mul_eq_div _ _).symm
    have hcT_V3 : spatialL2Sq (fun x ↦ cTilde x t) ≤ (P.gamma1 / a) * V3t := by
      have h3 := mul_le_mul_of_nonneg_left (show (a / P.gamma1) * spatialL2Sq (fun x ↦ cTilde x t) ≤
        V3t by linarith) (div_nonneg P.hgamma1.le ha.le)
      have hcancel : P.gamma1 / a * (a / P.gamma1 * spatialL2Sq (fun x ↦ cTilde x t)) =
          spatialL2Sq (fun x ↦ cTilde x t) := by field_simp [ha.ne', P.hgamma1.ne']
      linarith
    have hS_le : S ≤ M1 * V4 := by
      have hV3_nn : 0 ≤ V3t := lyapV3_nonneg P e eps cTilde t
      have hV_nn : 0 ≤ Vt := lyapV_nonneg ha.le d k sol.uHat z t
      have hcoef1 : 2 * Real.exp P.gamma + 2 * (1 / a) + P.gamma1 / a =
          2 * Real.exp P.gamma + (2 + P.gamma1) / a := by field_simp [ha.ne']; ring
      have hposA : 0 ≤ 3 * Real.exp d + 3 * Cv := by dsimp [Cv]; positivity
      have hposB : 0 ≤ 2 * Real.exp P.gamma + (2 + P.gamma1) / a := by
        have := P.hgamma1; positivity
      dsimp [M1]; nlinarith [spatialL2Sq_decomp_le hu huH, spatialL2Sq_decomp_le hv hvH]
    rw [lyapK1_def, one_div_mul_eq_div, div_le_iff₀' hM1_pos]; exact hS_le
  · have hV3_ub : V3t ≤ 2 * spatialL2Sq (fun x ↦ sol.u x t) +
        2 * a * Real.exp P.gamma * spatialL2Sq (fun x ↦ sol.v x t) +
        2 * spatialL2Sq (fun x ↦ sol.uHat x t) +
        2 * a * Real.exp P.gamma * spatialL2Sq (fun x ↦ sol.vHat x t) +
        (a / P.gamma1) * spatialL2Sq (fun x ↦ cTilde x t) := by
      have he_ub : (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (e x t) ^ 2) ≤
          spatialL2Sq (fun x ↦ e x t) := (exp_neg_integral_bounds P.hgamma.le (hu.sub huH)).2
      have heps_ub : (∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (eps x t) ^ 2) ≤
          Real.exp P.gamma * spatialL2Sq (fun x ↦ eps x t) :=
        (exp_pos_integral_bounds P.hgamma.le (hv.sub hvH)).2
      dsimp [V3t]; rw [lyapV3_def, hp_eq]
      nlinarith [spatialL2Sq_sub_le hu huH, spatialL2Sq_sub_le hv hvH,
        mul_nonneg ha.le (Real.exp_pos P.gamma).le]
    have hV_ub : Vt ≤ (1 + 3 * a * Real.exp k * KBar ^ 2) * spatialL2Sq (fun x ↦ sol.uHat x t) +
        a * Real.exp k * (3 + 3 * KBar ^ 2) * spatialL2Sq (fun x ↦ sol.vHat x t) := by
      have h1 : lyapV1 d sol.uHat t ≤ spatialL2Sq (fun x ↦ sol.uHat x t) := by
        rw [lyapV1_def]; exact (exp_neg_integral_bounds (lyapDelta_pos P).le huH).2
      have h2 : lyapV2 k z t ≤ Real.exp k * spatialL2Sq (fun x ↦ targetZ sol x t) := by
        rw [lyapV2_def]; exact (exp_pos_integral_bounds (lyapK_pos P).le hz_s).2
      have h3 : spatialL2Sq (fun x ↦ targetZ sol x t) ≤ 3 * KBar ^ 2 *
          spatialL2Sq (fun x ↦ sol.uHat x t) + (3 + 3 * KBar ^ 2) *
          spatialL2Sq (fun x ↦ sol.vHat x t) :=
        spatialL2Sq_backsteppingT_le (kernelBoundKBar_pos P.hlam P.hmu P.r P.cBar).le
          (continuousOn_kernelKu P.hlam P.hmu P.r hcH)
          (continuousOn_kernelKv P.hlam P.hmu P.r hcH)
          (fun p hp ↦ abs_kernelKu_le P.hlam P.hmu hcH (fun x hx ↦ sol.hcHat_bound x hx t ht) hp)
          (fun p hp ↦ abs_kernelKv_le P.hlam P.hmu hcH (fun x hx ↦ sol.hcHat_bound x hx t ht) hp)
          huH hvH
      dsimp [Vt]; rw [lyapV_def]; nlinarith [mul_nonneg ha.le (Real.exp_pos k).le]
    have hK2_eq : lyapK2 P = 3 + 2 * a * Real.exp P.gamma +
        a * Real.exp k * (3 + 3 * KBar ^ 2) + a / P.gamma1 := lyapK2_def P
    have h1_nn : 0 ≤ 2 * a * Real.exp P.gamma := by positivity
    have h2_nn : 0 ≤ a * Real.exp k * (3 + 3 * KBar ^ 2) := by positivity
    have h3_nn : 0 ≤ a / P.gamma1 := by have := P.hgamma1; positivity
    have h4_nn : 0 ≤ 3 * a * Real.exp k := by positivity
    rw [hV4_eq, hS_eq, hK2_eq]
    nlinarith [spatialL2Sq_nonneg (fun x ↦ sol.u x t), spatialL2Sq_nonneg (fun x ↦ sol.v x t),
      spatialL2Sq_nonneg (fun x ↦ sol.uHat x t), spatialL2Sq_nonneg (fun x ↦ sol.vHat x t),
      spatialL2Sq_nonneg (fun x ↦ cTilde x t)]

/-- Global stability estimate (`IFAC_TrafficFlow.tex`, Theorem 3, Part C, eq. `\eqref{eq:S(t)}`):
`S(t) ≤ 2 (k₂ / k₁) θ₂ S(0) exp(θ₁ k₂ S(0))` for all `t ≥ 0`. -/
theorem global_stability_estimate {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < approxEpsZero P)
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let S := stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s)
    S t ≤ 2 * (lyapK2 P / lyapK1 P) * lyapTheta2 P * S 0 *
      Real.exp (lyapTheta1 P * lyapK2 P * S 0) := by
  intro S
  let e := fun x s ↦ sol.u x s - sol.uHat x s; let eps := fun x s ↦ sol.v x s - sol.vHat x s
  let cTilde := fun x s ↦ c x - sol.cHat x s
  let V3 := lyapV3 (lyapV3Weight P) P.gamma P.gamma1 e eps cTilde
  let V := lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat (targetZ sol)
  let V4 := fun s ↦ V3 s + V s
  obtain ⟨_, _, hV_bound⟩ := target_lyapV_properties sol hε0 hε happrox
  have hV0_nn : 0 ≤ V 0 := lyapV_nonneg (lyapA_pos P).le _ _ _ _ _
  have hV40_nn : 0 ≤ V4 0 := add_nonneg (lyapV3_nonneg P e eps cTilde 0) hV0_nn
  have hθ1_pos := lyapTheta1_pos P; have hθ2_gt := one_lt_lyapTheta2 P; have hk1_pos := lyapK1_pos P
  have hVt_le : V t ≤ lyapTheta2 P * V4 0 * Real.exp (lyapTheta1 P * V4 0) := by
    have hexp_t : Real.exp (-(1 / 2 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp ht])
    have hfac : Real.exp (-(1 / 2 * t)) * V 0 + lyapTheta2 P * V3 0 ≤ lyapTheta2 P * V4 0 := by
      dsimp only [V4]; nlinarith
    have hexp_v : Real.exp (lyapTheta1 P * V3 0) ≤ Real.exp (lyapTheta1 P * V4 0) :=
      Real.exp_le_exp.mpr (by dsimp only [V4]; nlinarith)
    exact (hV_bound t ht).trans (mul_le_mul hfac hexp_v (Real.exp_pos _).le (by positivity))
  have hV3t_le : V3 t ≤ lyapTheta2 P * V4 0 * Real.exp (lyapTheta1 P * V4 0) := by
    have h1 : V3 t ≤ V4 0 := (lyapV3_le_zero sol ht).trans (le_add_of_nonneg_right hV0_nn)
    have h2 : 1 ≤ Real.exp (lyapTheta1 P * V4 0) := Real.one_le_exp (mul_nonneg hθ1_pos.le hV40_nn)
    have h3 : V4 0 ≤ lyapTheta2 P * V4 0 := by nlinarith
    exact h1.trans (h3.trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hV40_nn) h2))
  have hV4t_le : V4 t ≤ 2 * lyapTheta2 P * V4 0 * Real.exp (lyapTheta1 P * V4 0) := by
    dsimp only [V4]; linarith
  have hlow := (lyapV4_norm_equiv sol ht).1; have hup := (lyapV4_norm_equiv sol self_mem_Ici).2
  have hS0_nn : 0 ≤ S 0 := by
    dsimp only [S]; rw [stateNormS_def]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (spatialL2Sq_nonneg _)
      (spatialL2Sq_nonneg _)) (spatialL2Sq_nonneg _)) (spatialL2Sq_nonneg _))
      (spatialL2Sq_nonneg _)
  have hk1_S : lyapK1 P * S t ≤ 2 * lyapTheta2 P * (lyapK2 P * S 0) *
      Real.exp (lyapTheta1 P * (lyapK2 P * S 0)) :=
    (hlow.trans hV4t_le).trans (mul_le_mul (mul_le_mul_of_nonneg_left hup (by linarith))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hup hθ1_pos.le))
      (Real.exp_pos _).le (mul_nonneg (by linarith) (mul_nonneg (lyapK2_pos P).le hS0_nn)))
  exact ((le_div_iff₀' hk1_pos).mpr hk1_S).trans_eq
    (by rw [← mul_assoc (lyapTheta1 P)]; field_simp [hk1_pos.ne'])

/-! ## Section 4: Headline Theorem 3, Non-Vacuity Witness, and Lemma 1 Closed-Loop Corollary -/

/-- **Theorem 3** (`IFAC_TrafficFlow.tex`, Section 4, lines 229–248):
*Stabilization under approximate adaptive backstepping control.*
For any system parameter tuple `P`, there exist explicit strictly positive constants
`ε₀, k₁, k₂, θ₁, θ₂` such that for every classical closed-loop solution `sol` whose approximate
boundary feedback kernels `(K̂^u, K̂^v)` have uniform accuracy `ε ∈ (0, ε₀)` on `{1} × [0, 1]`,
all spatial `L²` and `L∞` norms of `(u, v, û, v̂)` belong to `L²([0, ∞)) ∩ L∞([0, ∞))`,
the spatial `L∞` norms converge to `0` as `t → ∞`, and the combined state norm `S` satisfies
the global stability bound `\eqref{eq:S(t)}`. -/
theorem theorem_3_stabilization (P : SystemParams) :
    ∃ ε₀ k₁ k₂ θ₁ θ₂ : ℝ,
      0 < ε₀ ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
      ∀ {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
        (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ},
        0 < ε → ε < ε₀ →
        (∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
          |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
          |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) →
        (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.u x t)) ∧
          IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.u x t))) ∧
        (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.v x t)) ∧
          IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.v x t))) ∧
        (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.uHat x t)) ∧
          IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.uHat x t))) ∧
        (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.vHat x t)) ∧
          IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.vHat x t))) ∧
        (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) ∧
          IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) ∧
          Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) atTop (𝓝 0)) ∧
        (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) ∧
          IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) ∧
          Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) atTop (𝓝 0)) ∧
        (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.uHat x t)) ∧
          IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.uHat x t)) ∧
          Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.uHat x t)) atTop (𝓝 0)) ∧
        (IsL2InTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.vHat x t)) ∧
          IsLinfInTime (fun t ↦ spatialLinfNorm (fun x ↦ sol.vHat x t)) ∧
          Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.vHat x t)) atTop (𝓝 0)) ∧
        ∀ t : ℝ, 0 < t →
          stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) t ≤
            2 * (k₂ / k₁) * θ₂ *
              stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) 0 *
              Real.exp (θ₁ * k₂ *
                stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) 0) := by
  refine ⟨approxEpsZero P, lyapK1 P, lyapK2 P, lyapTheta1 P, lyapTheta2 P, approxEpsZero_pos P,
    lyapK1_pos P, lyapK2_pos P, lyapTheta1_pos P, zero_lt_one.trans (one_lt_lyapTheta2 P), ?_⟩
  intro c KuHat KvHat sol ε hε_pos hε happrox
  obtain ⟨hu2, hv2, huH2, hvH2⟩ := state_L2_in_L2_cap_Linf sol hε_pos.le hε happrox
  obtain ⟨huI, hvI, huHI, hvHI⟩ := state_Linf_regulation sol hε_pos.le hε happrox
  exact ⟨hu2, hv2, huH2, hvH2, huI, hvI, huHI, hvHI,
    fun t ht ↦ global_stability_estimate sol hε_pos.le hε happrox ht.le⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_3_stabilization`:
exhibits explicit parameters `P`, nonzero coupling `c`, kernels `KuHat, KvHat`, a non-trivial
`sol : ClosedLoopSol P c KuHat KvHat` with `u(1/2, 0) > 0`, `v(1, 0) > 0`, and `S(0) > 0`, and
constants `ε₀, k₁, k₂, θ₁, θ₂, ε` with `0 < ε < ε₀` satisfying every hypothesis and conclusion
of `theorem_3_stabilization`. -/
theorem theorem_3_nonvacuity :
    ∃ (P : SystemParams) (c : ℝ → ℝ) (KuHat KvHat : ℝ × ℝ → ℝ → ℝ)
      (sol : ClosedLoopSol P c KuHat KvHat) (ε₀ k₁ k₂ θ₁ θ₂ ε : ℝ),
      0 < ε₀ ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < θ₁ ∧ 0 < θ₂ ∧ 0 < ε ∧ ε < ε₀ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, c x ≠ 0) ∧
      0 < sol.u (1 / 2) 0 ∧
      0 < sol.v 1 0 ∧
      0 < stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) 0 ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
        |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
        |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.u x t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ spatialLinfNorm (fun x ↦ sol.v x t)) atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 < t →
        stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) t ≤
          2 * (k₂ / k₁) * θ₂ *
            stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) 0 *
            Real.exp (θ₁ * k₂ *
              stateNormS sol.u sol.v sol.uHat sol.vHat (fun x s ↦ c x - sol.cHat x s) 0) := by
  obtain ⟨P, c, KuHat, KvHat, sol, hc_ne, hu_pos, hv_pos, hS0_pos, happrox_all⟩ :=
    closedLoopSol_nonvacuity
  obtain ⟨ε₀, k₁, k₂, θ₁, θ₂, hε₀, hk₁, hk₂, hθ₁, hθ₂, hmain⟩ := theorem_3_stabilization P
  have hε_pos : 0 < ε₀ / 2 := half_pos hε₀
  have hε_lt : ε₀ / 2 < ε₀ := half_lt_self hε₀
  have happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε₀ / 2 ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε₀ / 2 :=
    fun t ht ξ hξ ↦ happrox_all (ε₀ / 2) hε_pos t ht (1, ξ) ⟨hξ.1, hξ.2, le_rfl⟩
  obtain ⟨_, _, _, _, huI, hvI, _, _, hstab⟩ := hmain sol hε_pos hε_lt happrox
  exact ⟨P, c, KuHat, KvHat, sol, ε₀, k₁, k₂, θ₁, θ₂, ε₀ / 2,
    hε₀, hk₁, hk₂, hθ₁, hθ₂, hε_pos, hε_lt, hc_ne, hu_pos, hv_pos, hS0_pos, happrox,
    huI.2.2, hvI.2.2, hstab⟩

/-- Closed-loop `L²`-in-time Schur corollary of **Lemma 1**: for any closed-loop
solution `sol`, the kernel-time Schur operator factor
`t ↦ kernelTimeSchurConst λ μ r c̄ · ∫₀¹ |ĉ_t(s, t)| ds` belongs to `L²([0, ∞))` and controls the
`L²([0, 1])` operator norms of `K^u_t` and `K^v_t`. -/
theorem lemma_1_kernel_time_schur_isL2InTime {P : SystemParams} {c : ℝ → ℝ}
    {KuHat KvHat : ℝ × ℝ → ℝ → ℝ} (sol : ClosedLoopSol P c KuHat KvHat) :
    IsL2InTime (fun t ↦
      kernelTimeSchurConst P.lam P.mu P.r P.cBar * ∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ h : ℝ → ℝ, ContinuousOn h (Icc (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x,
          kernelKu_t P.lam P.mu P.r sol.cHat sol.cHat_t (x, ξ) t * h ξ) ^ 2 ≤
        (kernelTimeSchurConst P.lam P.mu P.r P.cBar *
          ∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ^ 2 * ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2) ∧
      (∫ x in (0 : ℝ)..1, (∫ ξ in (0 : ℝ)..x,
          kernelKv_t P.lam P.mu P.r sol.cHat sol.cHat_t (x, ξ) t * h ξ) ^ 2 ≤
        (kernelTimeSchurConst P.lam P.mu P.r P.cBar *
          ∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ^ 2 * ∫ ξ in (0 : ℝ)..1, (h ξ) ^ 2)) := by
  obtain ⟨_, hI_c, _⟩ := cHat_t_L1_sq_integrable_le sol
  obtain ⟨_, _, _, _, hschur⟩ :=
    lemma_1_kernel_wellposedness P.hlam P.hmu sol.hcHat_c1 sol.hcHat_bound
  refine ⟨?_, fun t ht h hh ↦ ?_⟩
  · rw [isL2InTime_iff]
    set Cs := kernelTimeSchurConst P.lam P.mu P.r P.cBar
    have heq : (fun t ↦ (Cs * ∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ^ 2) =
        fun t ↦ Cs ^ 2 * (∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ^ 2 := by ext t; ring
    rw [heq]
    exact hI_c.const_mul (Cs ^ 2)
  · obtain ⟨hku, hkv⟩ := hschur t ht h hh
    exact ⟨by rwa [mul_pow], by rwa [mul_pow]⟩

end

end

end Papers.arxiv_2505_07353
