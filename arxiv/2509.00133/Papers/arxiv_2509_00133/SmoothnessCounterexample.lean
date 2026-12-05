module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00133.NetworkDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Layer `C^∞` Regularity and Depth-2 Non-Differentiability Witnesses

This module formalizes the regularity analysis of the smoothed BitNet forward map `f_W(x)` and
population risk `ℛ_ε(W)` from Section 3 (`ass:reg`, `lem:lipschitz-forward`, line 378) and
Appendix B (`lem:grad-bound`, line 1218) of Dongwon Kim and Dongseok Lee, *Latent-Space
Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
Quantization and STE Limits* (`arXiv:2509.00133v1`).

## Main declarations

* `contDiff_smoothedBitLinearLayer_of_const_input`, `contDiff_networkForward_one`: `C^∞`
  differentiability of `W ↦ smoothedBitLinearLayer ε b δ σ W x` and of the depth-`1` forward map
  `W ↦ networkForward ε b δ σ W x` whenever `ε ≠ 0` and `σ` is `C^∞`.
* `pseudoHuberLoss`, `contDiff_pseudoHuberLoss`, `norm_fderiv_pseudoHuberLoss_le`,
  `norm_iteratedFDeriv_two_pseudoHuberLoss_le`: smooth pseudo-Huber loss `√(1 + ‖u - y‖²)`
  satisfying all global regularity bounds of Assumption 3.1 (R2).
* `erratum2Dims`, `not_differentiableAt_networkForward_depthTwo_witness`,
  `not_differentiableAt_depthTwo_assReg_witness`: explicit depth-`2` (`dims = ![1, 2, 1]`,
  `ε = 1 / 2`, `b = 2`, `δ = 1 / 2`, linear activations, Dirac data `δ_{(1, 0)}`) witnesses
  proving that neither `W ↦ networkForward ... W (onesVec 1)` nor `W ↦ populationRisk ... W` is
  Fréchet differentiable at the threshold weight tuple where `‖h^{(1)}(1)‖_∞ = ε`, both for
  quadratic loss and under all standing hypotheses of Assumption 3.1 (R1)–(R5) using
  `pseudoHuberLoss`.

## Source correspondence

* Section 3 (`ass:reg`, `lem:lipschitz-forward`, lines 354–379): `contDiff_networkForward_one`
  (for `L = 1`), `pseudoHuberLoss`, `not_differentiableAt_networkForward_depthTwo_witness`, and
  `not_differentiableAt_depthTwo_assReg_witness` (disproving global `C^1` smoothness for `L ≥ 2`).
* Appendix B (`lem:grad-bound`, line 1218): `not_differentiableAt_networkForward_depthTwo_witness`
  and `not_differentiableAt_depthTwo_assReg_witness` (showing `W ↦ ℛ_ε(W)` is not everywhere
  differentiable for `L ≥ 2`).
-/

namespace Papers.arxiv_2509_00133

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius Topology

/-- For fixed `x` and `ε ≠ 0`, `W ↦ smoothedBitLinearLayer ε b δ σ W x` is `C^∞` whenever `σ` is
`C^∞` (`contDiff_networkForward_one`). -/
theorem contDiff_smoothedBitLinearLayer_of_const_input {n m : ℕ} {ε : ℝ} (hε : ε ≠ 0) (b : ℕ)
    (δ : ℝ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (x : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ (⊤ : ℕ∞) fun W : Matrix (Fin n) (Fin m) ℝ ↦
      smoothedBitLinearLayer ε b δ σ W x := by
  have hentry : ∀ i' j', ContDiff ℝ (⊤ : ℕ∞) fun W : Matrix (Fin n) (Fin m) ℝ ↦ W i' j' :=
    fun i' j' ↦
      LinearMap.toContinuousLinearMap
        { toFun := fun W : Matrix (Fin n) (Fin m) ℝ ↦ W i' j'
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } |>.contDiff
  have hmean : ContDiff ℝ (⊤ : ℕ∞) fun W : Matrix (Fin n) (Fin m) ℝ ↦ layerMean n m W :=
    contDiff_const.mul (ContDiff.sum fun i' (_ : i' ∈ Finset.univ) ↦
      ContDiff.sum fun j' (_ : j' ∈ Finset.univ) ↦ hentry i' j')
  have hproj : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun W : Matrix (Fin n) (Fin m) ℝ ↦
      zeroMeanProj n m W i j := fun i j ↦ by
    simpa only [zeroMeanProj_apply] using (hentry i j).sub hmean
  have hβ : ContDiff ℝ (⊤ : ℕ∞) (smoothL1Scale (n := n) (m := m) ε) :=
    contDiff_const.mul <| ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦
      ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦ (contDiff_smoothAbs hε).comp (hproj i j)
  have hWt : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) fun W : Matrix (Fin n) (Fin m) ℝ ↦
      smoothedQuantWeight ε W i j := fun i j ↦
    (contDiff_smoothSign ε).comp (hproj i j)
  refine PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  refine hσ.comp (ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦ ?_)
  exact ((hβ.mul (hWt i j)).mul contDiff_const)

/-- For depth `L = 1`, `W ↦ networkForward ε b δ σ W x` is `C^∞` for every `x` and `ε ≠ 0`
whenever `σ 0` is `C^∞` (`lem:lipschitz-forward`, line 378, single-layer case). -/
theorem contDiff_networkForward_one {dims : Fin 2 → ℕ} {ε : ℝ} (hε : ε ≠ 0) (b : ℕ) (δ : ℝ)
    {σ : ActivationTuple 1} (hσ : ContDiff ℝ (⊤ : ℕ∞) (σ 0))
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    ContDiff ℝ (⊤ : ℕ∞) fun W : WeightTuple dims ↦ networkForward ε b δ σ W x := by
  have h0 : (fun W : WeightTuple dims ↦ networkForward ε b δ σ W x) =
      fun W : WeightTuple dims ↦ smoothedBitLinearLayer ε b δ (σ 0) (W 0) x := by
    ext W i
    rw [networkForward_def]
    change (prefixForward ε b δ σ W (Fin.succ 0) x).ofLp i = _
    rw [prefixForward_succ]
    change (smoothedBitLinearLayer ε b δ (σ 0) (W 0) (prefixForward ε b δ σ W 0 x)).ofLp i = _
    rw [prefixForward_zero]
  rw [h0]
  exact (contDiff_smoothedBitLinearLayer_of_const_input hε b δ hσ x).comp
    (contDiff_pi.mp contDiff_id 0)

/-- Layer dimensions `(1, 2, 1)` for the `L = 2` non-differentiability witness. -/
abbrev erratum2Dims : Fin 3 → ℕ := ![1, 2, 1]

private def erratum2WeightPath (t : ℝ) : WeightTuple erratum2Dims
  | ⟨0, _⟩ => Matrix.of ![![t], ![-t]]
  | ⟨1, _⟩ => Matrix.of ![![1, 0]]

private lemma erratum2WeightPath_differentiable (t : ℝ) :
    DifferentiableAt ℝ erratum2WeightPath t := by
  refine differentiableAt_pi.mpr fun ℓ ↦ ?_
  fin_cases ℓ
  · refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact differentiableAt_id
    · exact differentiableAt_id.neg
  · refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases i; fin_cases j
    · exact differentiableAt_const (1 : ℝ)
    · exact differentiableAt_const (0 : ℝ)

private lemma erratum2_layer0_pos :
    0 < smoothActQuant (1 / 2) 2 (1 / 2) (onesVec 1) 0 := by
  have hmax : vecMaxNorm (onesVec 1) = 1 := by
    apply le_antisymm
    · rw [vecMaxNorm_le_iff zero_le_one]; intro j; fin_cases j; simp
    · simpa using abs_apply_le_vecMaxNorm (onesVec 1) 0
  have harg : (onesVec 1 0 / absmaxScale (1 / 2) (onesVec 1)) * quantRange 2 = 2 := by
    simp [absmaxScale_apply, hmax, quantRange_def]; norm_num
  rw [smoothActQuant_apply, harg, smoothClip_def]
  norm_num [quantRange_def]
  have hexp : Real.exp (-7) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsig : 1 / 2 < logisticSigmoid 7 := by
    rw [logisticSigmoid_def, one_div, inv_lt_inv₀ zero_lt_two (by positivity)]
    linarith
  linarith

private lemma erratum2_h1_coords (t : ℝ) :
    let c₀ := smoothActQuant (1 / 2) 2 (1 / 2) (onesVec 1) 0
    let g := c₀ * smoothAbs (1 / 2) t * smoothSign (1 / 2) t
    prefixForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t) 1 (onesVec 1) =
      WithLp.toLp 2 ![g, -g] := by
  intro c₀ g
  have hmean : layerMean 2 1 !![t; -t] = 0 := by
    rw [layerMean_apply]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hβ : smoothL1Scale (1 / 2) !![t; -t] = smoothAbs (1 / 2) t := by
    rw [smoothL1Scale_def, zeroMeanProj_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, hmean, zero_smul, sub_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have habs : smoothAbs (1 / 2) (-t) = smoothAbs (1 / 2) t := by simp [smoothAbs_def]
    rw [habs]; ring
  change smoothedBitLinearLayer (1 / 2) 2 (1 / 2) id !![t; -t] (onesVec 1) =
    WithLp.toLp 2 ![g, -g]
  ext i
  fin_cases i
  · change smoothedBitLinearLayer (1 / 2) 2 (1 / 2) id !![t; -t] (onesVec 1) (0 : Fin 2) = g
    rw [smoothedBitLinearLayer_apply, id_eq, hβ, smoothedQuantWeight_def, zeroMeanProj_def]
    simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, hmean, zero_smul, sub_zero,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero]
    change smoothAbs (1 / 2) t * smoothSign (1 / 2) t * c₀ = g
    dsimp [g]; ring
  · change smoothedBitLinearLayer (1 / 2) 2 (1 / 2) id !![t; -t] (onesVec 1) (1 : Fin 2) = -g
    rw [smoothedBitLinearLayer_apply, id_eq, hβ, smoothedQuantWeight_def, zeroMeanProj_def]
    simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, hmean, zero_smul, sub_zero,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, smoothSign_neg]
    change smoothAbs (1 / 2) t * -smoothSign (1 / 2) t * c₀ = -g
    dsimp [g]; ring

private lemma erratum2_exists_threshold :
    let c₀ := smoothActQuant (1 / 2) 2 (1 / 2) (onesVec 1) 0
    let g := fun t : ℝ ↦ c₀ * smoothAbs (1 / 2) t * smoothSign (1 / 2) t
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, g t₀ = 1 / 2 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t ∧ (t < t₀ → g t < 1 / 2) ∧ (t₀ ≤ t → 1 / 2 ≤ g t) := by
  intro c₀ g
  have hc₀ := erratum2_layer0_pos
  have hg_cont : Continuous g :=
    (continuous_const.mul (contDiff_smoothAbs (by norm_num)).continuous).mul
      (contDiff_smoothSign (1 / 2)).continuous
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (c₀ * (smoothAbsDeriv (1 / 2) t * smoothSign (1 / 2) t +
        smoothAbs (1 / 2) t * smoothSignDeriv (1 / 2) t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_smoothAbs (by norm_num : (1 / 2 : ℝ) ≠ 0) t).const_mul c₀).mul
      (hasDerivAt_smoothSign (1 / 2) t)
    refine h1.congr_deriv ?_; ring
  have hg_strictMono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    have hsd_pos : 0 < smoothAbsDeriv (1 / 2) t :=
      div_pos ht (Real.sqrt_pos_of_pos (by positivity))
    have hs_pos : 0 < smoothSign (1 / 2) t := by
      rw [smoothSign_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      have hpos : 0 < t / (1 / 2) := div_pos ht (by norm_num)
      have hexp1 : Real.exp (-(t / (1 / 2))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
      have hexp2 : 1 < Real.exp (t / (1 / 2)) := Real.one_lt_exp_iff.mpr hpos
      exact div_pos (by linarith) (Real.cosh_pos _)
    have ha_pos : 0 < smoothAbs (1 / 2) t :=
      Real.sqrt_pos_of_pos (by positivity)
    have hspd_pos : 0 < smoothSignDeriv (1 / 2) t := smoothSignDeriv_pos (by norm_num) t
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : 1 / 2 < g 1 := by
    have ha1 : (1 : ℝ) ≤ smoothAbs (1 / 2) 1 := by
      have hle := abs_le_smoothAbs (1 / 2) 1
      rwa [abs_of_pos zero_lt_one] at hle
    have hs1 : 1 / 2 < smoothSign (1 / 2) 1 := by
      rw [smoothSign_def, Real.tanh_eq_sinh_div_cosh]
      have hdiv : (1 : ℝ) / (1 / 2) = 2 := by norm_num
      rw [hdiv, Real.sinh_eq, Real.cosh_eq]
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have hexpm2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hpos : 0 < Real.exp 2 + Real.exp (-2) := by positivity
      rw [div_div_div_cancel_right₀ two_ne_zero, lt_div_iff₀ hpos]
      linarith
    have hc1 : 1 < c₀ := by
      have hmax : vecMaxNorm (onesVec 1) = 1 := by
        apply le_antisymm
        · rw [vecMaxNorm_le_iff zero_le_one]; intro j; fin_cases j; simp
        · simpa using abs_apply_le_vecMaxNorm (onesVec 1) 0
      have harg : (onesVec 1 0 / absmaxScale (1 / 2) (onesVec 1)) * quantRange 2 = 2 := by
        simp [absmaxScale_apply, hmax, quantRange_def]; norm_num
      change 1 < (smoothActQuant (1 / 2) 2 (1 / 2) (onesVec 1)).ofLp 0
      rw [smoothActQuant_apply, harg, smoothClip_def]
      norm_num [quantRange_def]
      have hexp : Real.exp (-7) < 1 / 10 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        have h4 : (16 : ℝ) ≤ Real.exp 4 := by
          rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
        have h42 : (64 : ℝ) ≤ Real.exp 4 * Real.exp 2 := by nlinarith
        have h7 : (10 : ℝ) < Real.exp 7 := by
          rw [show (7 : ℝ) = 4 + 2 + 1 by norm_num, Real.exp_add, Real.exp_add]
          nlinarith [Real.exp_pos 1]
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 7) (by norm_num)]
        linarith
      have hsig : 5 / 6 < logisticSigmoid 7 := by
        rw [logisticSigmoid_def, lt_inv_comm₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have h12 : (1 : ℝ) < c₀ * smoothAbs (1 / 2) 1 := by nlinarith
    calc
      (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
      _ < (c₀ * smoothAbs (1 / 2) 1) * smoothSign (1 / 2) 1 := by nlinarith
  have hivt : (1 / 2 : ℝ) ∈ g '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨by linarith, hg1.le⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt
  have ht₀_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    have : t₀ = 0 := le_antisymm hle ht₀_mem.1
    subst this; linarith
  have ht₀_lt : t₀ < 1 := by
    by_contra hge; push Not at hge
    have : t₀ = 1 := le_antisymm ht₀_mem.2 hge
    subst this; linarith
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, ht₀_eq, fun t ht ↦ ⟨?_, fun hlt ↦ ?_, fun hge ↦ ?_⟩⟩
  · by_cases ht0 : t = 0
    · simp [g, ht0]
    · exact (hg0 ▸ hg_strictMono (le_refl 0) ht.1 (lt_of_le_of_ne ht.1 (Ne.symm ht0))).le
  · exact ht₀_eq ▸ hg_strictMono ht.1 ht₀_mem.1 hlt
  · by_cases heq : t = t₀
    · simp [heq, ht₀_eq]
    · exact (ht₀_eq ▸ hg_strictMono ht₀_mem.1 ht.1 (lt_of_le_of_ne hge (Ne.symm heq))).le

/-! ### Smooth pseudo-Huber loss satisfying Assumption 3.1 (R2) -/

/-- Smooth pseudo-Huber loss `ℓ(u, y) = √(1 + ‖u - y‖²)`, which is `C^∞` with globally bounded
first and second derivatives (`ass:reg`(R2)). -/
noncomputable def pseudoHuberLoss {d : ℕ} (u y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(1 + ‖u - y‖ ^ 2)

theorem pseudoHuberLoss_def {d : ℕ} (u y : EuclideanSpace ℝ (Fin d)) :
    pseudoHuberLoss u y = √(1 + ‖u - y‖ ^ 2) := rfl

/-- `Function.uncurry pseudoHuberLoss` is `C^∞` on `ℝ^d × ℝ^d`. -/
theorem contDiff_pseudoHuberLoss {d : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (pseudoHuberLoss (d := d))) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 - p.2) :=
    contDiff_fst.sub contDiff_snd
  refine ContDiff.sqrt (contDiff_const.add (hsub.norm_sq ℝ)) fun p ↦ ?_
  positivity

private lemma hasFDerivAt_sqrt_one_add_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ √(1 + ‖w‖ ^ 2))
      ((√(1 + ‖v‖ ^ 2))⁻¹ • innerSL ℝ v) v := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  exact (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).sqrt hpos.ne').congr_fderiv
    (by
      ext h
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [(Real.sqrt_pos_of_pos hpos).ne'])

/-- Global first-derivative bound `‖∇_1 pseudoHuberLoss(u, y)‖ ≤ 1 * (1 + ‖u‖)` (`ass:reg`(R2)). -/
theorem norm_fderiv_pseudoHuberLoss_le {d : ℕ} (u y : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun u' ↦ pseudoHuberLoss u' y) u‖ ≤ 1 * (1 + ‖u‖) := by
  have hfd : HasFDerivAt (fun u' ↦ pseudoHuberLoss u' y)
      ((√(1 + ‖u - y‖ ^ 2))⁻¹ • innerSL ℝ (u - y)) u := by
    exact ((hasFDerivAt_sqrt_one_add_norm_sq (u - y)).comp u
      ((hasFDerivAt_id u).sub_const y)).congr_fderiv (by rw [ContinuousLinearMap.comp_id])
  rw [hfd.fderiv]
  have hpos : 0 < √(1 + ‖u - y‖ ^ 2) := Real.sqrt_pos_of_pos (by positivity)
  have hle1 : ‖(√(1 + ‖u - y‖ ^ 2))⁻¹ • innerSL ℝ (u - y)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
    rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hpos), innerSL_apply_apply, one_mul]
    have hnorm : ‖u - y‖ ≤ √(1 + ‖u - y‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    calc
      (√(1 + ‖u - y‖ ^ 2))⁻¹ * |inner ℝ (u - y) h|
        ≤ (√(1 + ‖u - y‖ ^ 2))⁻¹ * (‖u - y‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (u - y) h) (inv_nonneg.mpr hpos.le)
      _ ≤ (√(1 + ‖u - y‖ ^ 2))⁻¹ * (√(1 + ‖u - y‖ ^ 2) * ‖h‖) := by gcongr
      _ = ‖h‖ := by field_simp [hpos.ne']
  linarith [norm_nonneg u]

/-- Global second-derivative operator-norm bound `‖∇² pseudoHuberLoss(p)‖ ≤ 8` (`ass:reg`(R2)). -/
theorem norm_iteratedFDeriv_two_pseudoHuberLoss_le {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (Function.uncurry (pseudoHuberLoss (d := d))) p‖ ≤ 8 := by
  let E := EuclideanSpace ℝ (Fin d)
  let ψ : E → ℝ := fun v ↦ √(1 + ‖v‖ ^ 2)
  let subL : (E × E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  let innerL : E →L[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := innerSL ℝ
      map_add' := map_add _
      map_smul' := fun r x ↦ by simp
      cont := (innerSL ℝ).continuous }
  let g : E → E →L[ℝ] ℝ := fun v ↦ (ψ v)⁻¹ • innerL v
  have hfderiv_eq : fderiv ℝ (Function.uncurry (pseudoHuberLoss (d := d))) =
      fun q : E × E ↦ (g (subL q)).comp subL := funext fun q ↦
    ((hasFDerivAt_sqrt_one_add_norm_sq (subL q)).comp q subL.hasFDerivAt).fderiv
  have hpos : 0 < ψ (subL p) := Real.sqrt_pos_of_pos (by positivity)
  have hinv : HasFDerivAt (fun w : E ↦ (ψ w)⁻¹)
      ((-(ψ (subL p) ^ 2)⁻¹) • ((ψ (subL p))⁻¹ • innerSL ℝ (subL p))) (subL p) :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt (subL p) (hasFDerivAt_sqrt_one_add_norm_sq (subL p))
  have hg : HasFDerivAt g
      ((ψ (subL p))⁻¹ • innerL +
        ((-(ψ (subL p) ^ 2)⁻¹) • ((ψ (subL p))⁻¹ • innerSL ℝ (subL p))).smulRight
          (innerL (subL p))) (subL p) := hinv.smul innerL.hasFDerivAt
  let postcomp : (E →L[ℝ] ℝ) →L[ℝ] (E × E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip subL
  have h2 : HasFDerivAt (fderiv ℝ (Function.uncurry (pseudoHuberLoss (d := d))))
      (postcomp.comp (((ψ (subL p))⁻¹ • innerL +
        ((-(ψ (subL p) ^ 2)⁻¹) • ((ψ (subL p))⁻¹ • innerSL ℝ (subL p))).smulRight
          (innerL (subL p))).comp subL)) p := by
    rw [hfderiv_eq]; exact postcomp.hasFDerivAt.comp p (hg.comp p subL.hasFDerivAt)
  refine ContinuousMultilinearMap.opNorm_le_bound (by norm_num) fun m ↦ ?_
  rw [iteratedFDeriv_two_apply, h2.fderiv, Fin.prod_univ_two, Real.norm_eq_abs]
  let v := subL p; let h := subL (m 0); let k := subL (m 1)
  have hval : ((postcomp.comp (((ψ v)⁻¹ • innerL +
      ((-(ψ v ^ 2)⁻¹) • ((ψ v)⁻¹ • innerSL ℝ v)).smulRight (innerL v)).comp subL)) (m 0))
      (m 1) = (ψ v)⁻¹ * inner ℝ h k - (ψ v)⁻¹ ^ 3 * inner ℝ v h * inner ℝ v k := by
    simp only [postcomp, innerL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, innerSL_apply_apply, smul_eq_mul, v, h, k]
    field_simp [hpos.ne']; ring
  rw [hval]
  have hinv_le : (ψ v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])
  have hv_le : ‖v‖ ≤ ψ v := by
    rw [← Real.sqrt_sq (norm_nonneg v)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsub_le : ∀ w : E × E, ‖subL w‖ ≤ 2 * ‖w‖ := fun w ↦ by
    change ‖w.1 - w.2‖ ≤ 2 * ‖w‖
    linarith [norm_sub_le w.1 w.2, norm_fst_le w, norm_snd_le w]
  have ht1 : |(ψ v)⁻¹ * inner ℝ h k| ≤ ‖h‖ * ‖k‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc (ψ v)⁻¹ * |inner ℝ h k| ≤ 1 * (‖h‖ * ‖k‖) :=
          mul_le_mul hinv_le (abs_real_inner_le_norm h k) (abs_nonneg _) zero_le_one
      _ = ‖h‖ * ‖k‖ := one_mul _
  have ht2 : |(ψ v)⁻¹ ^ 3 * inner ℝ v h * inner ℝ v k| ≤ ‖h‖ * ‖k‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hpos) 3)]
    have hcs1 := abs_real_inner_le_norm v h
    have hcs2 := abs_real_inner_le_norm v k
    have hprod : (ψ v)⁻¹ ^ 3 * ‖v‖ ^ 2 ≤ 1 := by
      have hsq : ‖v‖ ^ 2 ≤ ψ v ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
      have h3 : (ψ v)⁻¹ ^ 3 * ψ v ^ 2 = (ψ v)⁻¹ := by field_simp [hpos.ne']
      calc (ψ v)⁻¹ ^ 3 * ‖v‖ ^ 2 ≤ (ψ v)⁻¹ ^ 3 * ψ v ^ 2 := by gcongr
        _ = (ψ v)⁻¹ := h3
        _ ≤ 1 := hinv_le
    calc (ψ v)⁻¹ ^ 3 * |inner ℝ v h| * |inner ℝ v k|
        ≤ (ψ v)⁻¹ ^ 3 * (‖v‖ * ‖h‖) * (‖v‖ * ‖k‖) := by gcongr
      _ = ((ψ v)⁻¹ ^ 3 * ‖v‖ ^ 2) * (‖h‖ * ‖k‖) := by ring
      _ ≤ 1 * (‖h‖ * ‖k‖) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = ‖h‖ * ‖k‖ := one_mul _
  have hhk : ‖h‖ * ‖k‖ ≤ 4 * (‖m 0‖ * ‖m 1‖) := by
    have hh := hsub_le (m 0); have hk := hsub_le (m 1)
    nlinarith [norm_nonneg h, norm_nonneg k, norm_nonneg (m 0), norm_nonneg (m 1)]
  linarith [abs_sub ((ψ v)⁻¹ * inner ℝ h k) ((ψ v)⁻¹ ^ 3 * inner ℝ v h * inner ℝ v k)]

private lemma erratum2_path_props :
    ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
      let idx0 : Fin (erratum2Dims (Fin.last 2)) := ⟨0, by decide⟩
      let F : ℝ → ℝ := fun t ↦
        networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t) (onesVec 1) idx0
      ¬ DifferentiableAt ℝ F t₀ ∧ ContinuousAt F t₀ ∧ 0 < F t₀ := by
  let c₀ := smoothActQuant (1 / 2) 2 (1 / 2) (onesVec 1) 0
  let g := fun t : ℝ ↦ c₀ * smoothAbs (1 / 2) t * smoothSign (1 / 2) t
  obtain ⟨t₀, ht₀, hgt₀, hmono⟩ := erratum2_exists_threshold
  let W₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let β₂ := smoothL1Scale (1 / 2) W₂
  let w₂₀ := smoothedQuantWeight (1 / 2) W₂ 0 0
  let w₂₁ := smoothedQuantWeight (1 / 2) W₂ 0 1
  have hmean2 : layerMean 1 2 W₂ = 1 / 2 := by rw [layerMean_apply]; simp [W₂]
  have hw₂_opp : w₂₁ = -w₂₀ := by
    dsimp [w₂₀, w₂₁]; simp only [zeroMeanProj_apply]
    rw [hmean2]; simp [W₂]; norm_num [smoothSign_neg]
  have hw₂₀_pos : 0 < w₂₀ := by
    dsimp [w₂₀]; simp only [zeroMeanProj_apply]; rw [hmean2]
    simp only [W₂, Matrix.of_apply, Matrix.cons_val_zero, smoothSign_def,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have h1 : Real.exp (-((1 - 1 / 2) / (1 / 2))) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 1 < Real.exp ((1 - 1 / 2) / (1 / 2)) := Real.one_lt_exp_iff.mpr (by norm_num)
    exact div_pos (by linarith) (Real.cosh_pos _)
  have hβ₂_pos : 0 < β₂ := by
    dsimp [β₂]; rw [smoothL1Scale_def]
    have hp0 : zeroMeanProj 1 2 W₂ 0 0 = 1 / 2 := by
      rw [zeroMeanProj_apply, hmean2]; simp [W₂]; norm_num
    have hp1 : zeroMeanProj 1 2 W₂ 0 1 = -(1 / 2) := by
      rw [zeroMeanProj_apply, hmean2]; simp [W₂]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, hp0, hp1]
    have h1 : 0 < smoothAbs (1 / 2) (1 / 2) := Real.sqrt_pos_of_pos (by norm_num)
    have h2 : 0 < smoothAbs (1 / 2) (-(1 / 2)) := Real.sqrt_pos_of_pos (by norm_num)
    positivity
  let clip2 := smoothClip (1 / 2) (-quantRange 2 + 1 / 2) (quantRange 2 - 1 / 2)
  let φ : ℝ → ℝ := fun u ↦ β₂ * w₂₀ * (clip2 u - clip2 (-u))
  let idx0 : Fin (erratum2Dims (Fin.last 2)) := ⟨0, by decide⟩
  have hfwd_val : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t) (onesVec 1) idx0 =
        if t < t₀ then φ (4 * g t) else φ 2 := by
    intro t ht
    have h1 := erratum2_h1_coords t
    have hmax_vec : vecMaxNorm (WithLp.toLp 2 ![g t, -g t]) = g t := by
      apply le_antisymm
      · rw [vecMaxNorm_le_iff (hmono t ht).1]; intro j; fin_cases j
        · change |g t| ≤ g t; exact (abs_of_nonneg (hmono t ht).1).le
        · change |-g t| ≤ g t; rw [abs_neg]; exact (abs_of_nonneg (hmono t ht).1).le
      · have h0 := abs_apply_le_vecMaxNorm (WithLp.toLp 2 ![g t, -g t]) 0
        rwa [WithLp.ofLp_toLp, Matrix.cons_val_zero, abs_of_nonneg (hmono t ht).1] at h0
    have hlast : networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t)
        (onesVec 1) =
        smoothedBitLinearLayer (1 / 2) 2 (1 / 2) id (erratum2WeightPath t 1)
          (prefixForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t) 1
            (onesVec 1)) := rfl
    rw [hlast, h1]
    change smoothedBitLinearLayer (1 / 2) 2 (1 / 2) id W₂ (WithLp.toLp 2 ![g t, -g t]) 0 = _
    rw [smoothedBitLinearLayer_apply, id_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change β₂ * w₂₀ * smoothActQuant (1 / 2) 2 (1 / 2) (WithLp.toLp 2 ![g t, -g t]) 0 +
      β₂ * w₂₁ * smoothActQuant (1 / 2) 2 (1 / 2) (WithLp.toLp 2 ![g t, -g t]) 1 = _
    rw [hw₂_opp]
    simp only [smoothActQuant_apply, absmaxScale_apply, hmax_vec,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs with hlt
    · rw [max_eq_left ((hmono t ht).2.1 hlt).le]
      have harg0 : g t / (1 / 2) * quantRange 2 = 4 * g t := by simp [quantRange_def]; ring
      have harg1 : -g t / (1 / 2) * quantRange 2 = -(4 * g t) := by simp [quantRange_def]; ring
      rw [harg0, harg1]; dsimp [φ, clip2]; ring
    · push Not at hlt
      have hge := (hmono t ht).2.2 hlt
      rw [max_eq_right hge]
      have hgpos : 0 < g t := lt_of_lt_of_le (by norm_num) hge
      have harg0 : g t / g t * quantRange 2 = 2 := by
        rw [div_self hgpos.ne', one_mul]; simp [quantRange_def]
      have harg1 : -g t / g t * quantRange 2 = -2 := by
        rw [neg_div, div_self hgpos.ne']; simp [quantRange_def]
      rw [harg0, harg1]; dsimp [φ, clip2]; ring
  let F : ℝ → ℝ := fun t ↦
    networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t) (onesVec 1) idx0
  have hF_not_diff : ¬ DifferentiableAt ℝ F t₀ := by
    intro hdiff
    have hright : HasDerivWithinAt F 0 (Set.Ioi t₀) t₀ := by
      refine (hasDerivWithinAt_const t₀ _ (φ 2)).congr_of_eventuallyEq ?_ (by
        dsimp [F]; rw [hfwd_val t₀ ⟨ht₀.1.le, ht₀.2.le⟩]; simp)
      filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
      dsimp [F]
      rw [hfwd_val t ⟨ht₀.1.le.trans ht.1.le, ht.2.le⟩,
        ite_eq_right_iff.mpr (not_lt.mpr ht.1.le).elim]
    have hderiv_zero : deriv F t₀ = 0 := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi t₀))
      have h2 := hasDerivWithinAt_iff_tendsto_slope.mp hright
      rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] at h1 h2
      exact tendsto_nhds_unique h1 h2
    have hg_deriv : HasDerivAt g
        (c₀ * (smoothAbsDeriv (1 / 2) t₀ * smoothSign (1 / 2) t₀ +
          smoothAbs (1 / 2) t₀ * smoothSignDeriv (1 / 2) t₀)) t₀ := by
      have h1 := ((hasDerivAt_smoothAbs (by norm_num : (1 / 2 : ℝ) ≠ 0) t₀).const_mul c₀).mul
        (hasDerivAt_smoothSign (1 / 2) t₀)
      refine h1.congr_deriv ?_; ring
    have hg'_pos : 0 < deriv g t₀ := by
      rw [hg_deriv.deriv]
      have hsq : 0 < t₀ ^ 2 + (1 / 2 : ℝ) ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos ht₀.1) (sq_nonneg _)
      have h1 : 0 < smoothAbsDeriv (1 / 2) t₀ := div_pos ht₀.1 (Real.sqrt_pos_of_pos hsq)
      have h2 : 0 < smoothSign (1 / 2) t₀ := by
        rw [smoothSign_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
        have hpos : 0 < t₀ / (1 / 2) := div_pos ht₀.1 (by norm_num)
        have hexp1 : Real.exp (-(t₀ / (1 / 2))) < 1 :=
          Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
        have hexp2 : 1 < Real.exp (t₀ / (1 / 2)) := Real.one_lt_exp_iff.mpr hpos
        exact div_pos (by linarith) (Real.cosh_pos _)
      have h3 : 0 < smoothAbs (1 / 2) t₀ := Real.sqrt_pos_of_pos hsq
      have h4 : 0 < smoothSignDeriv (1 / 2) t₀ := smoothSignDeriv_pos (by norm_num) t₀
      exact mul_pos erratum2_layer0_pos (add_pos (mul_pos h1 h2) (mul_pos h3 h4))
    have hclip_deriv : ∀ u : ℝ, 0 < deriv clip2 u := fun u ↦ by
      dsimp [clip2]
      rw [(hasDerivAt_smoothClip (1 / 2) (-quantRange 2 + 1 / 2) (quantRange 2 - 1 / 2) u).deriv]
      have hba : 0 < (quantRange 2 - 1 / 2 - (-quantRange 2 + 1 / 2)) / (1 / 2) := by
        norm_num [quantRange_def]
      have hs1 : 0 < logisticSigmoid ((u - (-quantRange 2 + 1 / 2)) / (1 / 2)) :=
        logisticSigmoid_pos _
      have hs2 : 0 < 1 - logisticSigmoid ((u - (-quantRange 2 + 1 / 2)) / (1 / 2)) :=
        sub_pos.mpr (logisticSigmoid_lt_one _)
      positivity
    have hφ_deriv : HasDerivAt (fun t ↦ φ (4 * g t))
        (β₂ * w₂₀ * (deriv clip2 (4 * g t₀) + deriv clip2 (-(4 * g t₀))) *
          (4 * deriv g t₀)) t₀ := by
      have h4g : HasDerivAt (fun t ↦ 4 * g t) (4 * deriv g t₀) t₀ :=
        (hg_deriv.differentiableAt.hasDerivAt).const_mul 4
      have hneg4g : HasDerivAt (fun t ↦ -(4 * g t)) (-(4 * deriv g t₀)) t₀ := h4g.neg
      have hclip_diff : Differentiable ℝ clip2 :=
        (contDiff_smoothClip _ _ _).differentiable (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
      have hc1 := (hclip_diff.differentiableAt.hasDerivAt).comp t₀ h4g
      have hc2 := (hclip_diff.differentiableAt.hasDerivAt).comp t₀ hneg4g
      refine ((hc1.sub hc2).const_mul (β₂ * w₂₀)).congr_deriv ?_; ring
    have hleft : HasDerivWithinAt F
        (β₂ * w₂₀ * (deriv clip2 (4 * g t₀) + deriv clip2 (-(4 * g t₀))) * (4 * deriv g t₀))
        (Set.Iio t₀) t₀ := by
      refine hφ_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT ht₀.1] with t ht
        dsimp [F]
        rw [hfwd_val t ⟨ht.1.le, ht.2.le.trans ht₀.2.le⟩,
          ite_eq_left_iff.mpr fun hge ↦ False.elim (hge ht.2)]
      · dsimp [F]
        rw [hfwd_val t₀ ⟨ht₀.1.le, ht₀.2.le⟩, ite_eq_right_iff.mpr (lt_irrefl t₀).elim]
        have hg0 : g t₀ = 1 / 2 := hgt₀
        dsimp [φ]; rw [hg0]; norm_num
    have hderiv_pos : deriv F t₀ =
        β₂ * w₂₀ * (deriv clip2 (4 * g t₀) + deriv clip2 (-(4 * g t₀))) * (4 * deriv g t₀) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        (hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio t₀))
      have h2 := hasDerivWithinAt_iff_tendsto_slope.mp hleft
      rw [Set.sdiff_singleton_eq_self (Set.notMem_Iio.mpr le_rfl)] at h1 h2
      exact tendsto_nhds_unique h1 h2
    have hc1 := hclip_deriv (4 * g t₀); have hc2 := hclip_deriv (-(4 * g t₀))
    have hpos : 0 < β₂ * w₂₀ * (deriv clip2 (4 * g t₀) + deriv clip2 (-(4 * g t₀))) *
        (4 * deriv g t₀) := by positivity
    linarith
  have hFt₀ : F t₀ = φ 2 := by
    dsimp [F]; rw [hfwd_val t₀ ⟨ht₀.1.le, ht₀.2.le⟩]; simp
  have hφ2_pos : 0 < φ 2 := by
    dsimp [φ, clip2]
    rw [smoothClip_def, smoothClip_def]; norm_num [quantRange_def]
    rw [logisticSigmoid_def, logisticSigmoid_def]
    have hexp : (1 : ℝ) + Real.exp (-7) < 1 + Real.exp 1 := by
      linarith [Real.exp_lt_exp.mpr (by norm_num : (-7 : ℝ) < 1)]
    have hlt : (1 + Real.exp 1)⁻¹ < (1 + Real.exp (-7))⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hexp
    norm_num; exact mul_pos (mul_pos hβ₂_pos hw₂₀_pos) (by linarith)
  have hcont : ContinuousAt F t₀ := by
    have hne : ∀ k : Fin 3, NeZero (erratum2Dims k) := fun k ↦ by
      fin_cases k <;> exact ⟨by decide⟩
    obtain ⟨Lfwd, hLfwd0, hfwd⟩ := exists_lipschitz_networkForward (dims := erratum2Dims)
      (ε := 1 / 2) (b := 2) (δ := 1 / 2) (σ := fun _ z ↦ z)
      (by norm_num) (by norm_num) (C := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun _ z z' ↦ by simp) (|t₀| + 2)
    refine Metric.continuousAt_iff.mpr fun ε' hε' ↦ ?_
    obtain ⟨δ₁, hδ₁, hpath_close⟩ := Metric.continuousAt_iff.mp
      (erratum2WeightPath_differentiable t₀).continuousAt
      (ε' / (Lfwd * 2 + 1)) (div_pos hε' (by positivity))
    refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun {t} ht ↦ ?_⟩
    rw [lt_min_iff] at ht
    have hbox0 : ∀ s : ℝ, |s| ≤ |t₀| + 2 →
        maxEntryNorm (erratum2WeightPath s 0) ≤ |t₀| + 2 := fun s hs ↦ by
      rw [maxEntryNorm_le_iff (by positivity)]; intro i j; fin_cases i <;> fin_cases j
      · change |s| ≤ |t₀| + 2; exact hs
      · change |-s| ≤ |t₀| + 2; rwa [abs_neg]
    have hbox1 : ∀ s : ℝ, maxEntryNorm (erratum2WeightPath s 1) ≤ |t₀| + 2 := fun s ↦ by
      rw [maxEntryNorm_le_iff (by positivity)]; intro i j; fin_cases i; fin_cases j
      · change |(1 : ℝ)| ≤ |t₀| + 2; norm_num; linarith [abs_nonneg t₀]
      · change |(0 : ℝ)| ≤ |t₀| + 2; norm_num; linarith [abs_nonneg t₀]
    have ht_box : erratum2WeightPath t ∈ CompactWeightBox erratum2Dims (|t₀| + 2) := fun ℓ ↦ by
      fin_cases ℓ
      · exact hbox0 t (by linarith [abs_sub_abs_le_abs_sub t t₀, Real.dist_eq t t₀ ▸ ht.2])
      · exact hbox1 t
    have ht₀_box : erratum2WeightPath t₀ ∈ CompactWeightBox erratum2Dims (|t₀| + 2) := fun ℓ ↦ by
      fin_cases ℓ
      · exact hbox0 t₀ (by linarith)
      · exact hbox1 t₀
    have hsum : ∑ ℓ : Fin 2, ‖erratum2WeightPath t ℓ - erratum2WeightPath t₀ ℓ‖ ≤
        2 * dist (erratum2WeightPath t) (erratum2WeightPath t₀) := by
      rw [Fin.sum_univ_two]
      have h0 := norm_le_pi_norm (erratum2WeightPath t - erratum2WeightPath t₀) 0
      have h1 := norm_le_pi_norm (erratum2WeightPath t - erratum2WeightPath t₀) 1
      rw [Pi.sub_apply] at h0 h1; rw [dist_eq_norm] at *; linarith
    have hlip_F : |F t - F t₀| ≤ ‖networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z)
        (erratum2WeightPath t) (onesVec 1) -
        networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t₀)
          (onesVec 1)‖ := by
      have h := PiLp.norm_apply_le (networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z)
        (erratum2WeightPath t) (onesVec 1) -
        networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t₀) (onesVec 1)) idx0
      rwa [PiLp.sub_apply, Real.norm_eq_abs] at h
    calc dist (F t) (F t₀) = |F t - F t₀| := Real.dist_eq _ _
      _ ≤ Lfwd * ∑ ℓ : Fin 2, ‖erratum2WeightPath t ℓ - erratum2WeightPath t₀ ℓ‖ :=
          hlip_F.trans (hfwd (onesVec 1) ht_box ht₀_box)
      _ ≤ Lfwd * (2 * dist (erratum2WeightPath t) (erratum2WeightPath t₀)) :=
          mul_le_mul_of_nonneg_left hsum hLfwd0
      _ < (Lfwd * 2 + 1) * (ε' / (Lfwd * 2 + 1)) := by
          have hdist_lt := hpath_close ht.1
          have hnn := dist_nonneg (x := erratum2WeightPath t) (y := erratum2WeightPath t₀)
          nlinarith
      _ = ε' := mul_div_cancel₀ _ (by positivity)
  exact ⟨t₀, ht₀, hF_not_diff, hcont, by rw [← hFt₀] at hφ2_pos; exact hφ2_pos⟩

/-- Counterexample witness for Lemma 3.1 (`lem:lipschitz-forward`, line 378) and Lemma B.1
(`lem:grad-bound`, line 1218): for depth `L = 2` (`dims = ![1, 2, 1]`), `ε = 1 / 2`, `b = 2`,
`δ = 1 / 2`, linear activations `σ^{(ℓ)}(z) = z`, quadratic loss `ℓ(u, y) = (1 / 2) ‖u - y‖²`,
and Dirac data `π = δ_{(1, 0)}`, `W ↦ networkForward ... W (onesVec 1)` and
`W ↦ populationRisk ... W` are not Fréchet differentiable at the threshold weight tuple where
`‖h^{(1)}(1)‖_∞ = ε`. -/
theorem not_differentiableAt_networkForward_depthTwo_witness :
    ∃ W : WeightTuple erratum2Dims,
      ¬ DifferentiableAt ℝ
        (fun W' : WeightTuple erratum2Dims ↦
          networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) W' (onesVec 1)) W ∧
      ¬ DifferentiableAt ℝ
        (populationRisk (Measure.dirac (onesVec 1, (0 : EuclideanSpace ℝ (Fin 1))))
          (fun u y ↦ (1 / 2 : ℝ) * ‖u - y‖ ^ 2) (1 / 2) 2 (1 / 2) (fun _ z ↦ z)) W := by
  obtain ⟨t₀, _, hF_not_diff, hcont, hFt₀_pos⟩ := erratum2_path_props
  let idx0 : Fin (erratum2Dims (Fin.last 2)) := ⟨0, by decide⟩
  let F : ℝ → ℝ := fun t ↦
    networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) (erratum2WeightPath t) (onesVec 1) idx0
  refine ⟨erratum2WeightPath t₀, ?_, ?_⟩
  · intro hdiff
    have hcomp : DifferentiableAt ℝ F t₀ := by
      change DifferentiableAt ℝ
        ((EuclideanSpace.proj (𝕜 := ℝ) idx0) ∘
          (fun W' : WeightTuple erratum2Dims ↦
            networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z) W' (onesVec 1)) ∘
          erratum2WeightPath) t₀
      exact ((EuclideanSpace.proj (𝕜 := ℝ) idx0).differentiableAt.comp _ hdiff).comp t₀
        (erratum2WeightPath_differentiable t₀)
    exact hF_not_diff hcomp
  · intro hdiff
    let x₀ : EuclideanSpace ℝ (Fin (erratum2Dims 0)) := onesVec 1
    let y₀ : EuclideanSpace ℝ (Fin (erratum2Dims (Fin.last 2))) := 0
    have hrisk_eq : ∀ t : ℝ,
        populationRisk (Measure.dirac (x₀, y₀))
          (fun u y ↦ (1 / 2 : ℝ) * ‖u - y‖ ^ 2) (1 / 2) 2 (1 / 2) (fun _ z ↦ z)
          (erratum2WeightPath t) = (1 / 2 : ℝ) * (F t) ^ 2 := fun t ↦ by
      rw [populationRisk_def, integral_dirac]
      change (1 / 2 : ℝ) * ‖networkForward (1 / 2) 2 (1 / 2) (fun _ z ↦ z)
        (erratum2WeightPath t) (onesVec 1) - 0‖ ^ 2 = (1 / 2 : ℝ) * (F t) ^ 2
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq]
      change (1 / 2 : ℝ) * ∑ _ : Fin 1, (F t) ^ 2 = _; simp
    have hcomp : DifferentiableAt ℝ (fun t ↦ (1 / 2 : ℝ) * (F t) ^ 2) t₀ := by
      have heq : (fun t ↦ (1 / 2 : ℝ) * (F t) ^ 2) =
          (populationRisk (Measure.dirac (x₀, y₀))
            (fun u y ↦ (1 / 2 : ℝ) * ‖u - y‖ ^ 2) (1 / 2) 2 (1 / 2) (fun _ z ↦ z)) ∘
            erratum2WeightPath := funext fun t ↦ (hrisk_eq t).symm
      rw [heq]; exact hdiff.comp t₀ (erratum2WeightPath_differentiable t₀)
    have hF_eq_sqrt : ∀ᶠ t in 𝓝 t₀, F t = √(2 * ((1 / 2 : ℝ) * (F t) ^ 2)) := by
      filter_upwards [hcont.eventually (lt_mem_nhds hFt₀_pos)] with t ht
      have hring : 2 * ((1 / 2 : ℝ) * (F t) ^ 2) = (F t) ^ 2 := by ring
      rw [hring, Real.sqrt_sq ht.le]
    have hsqrt_diff : DifferentiableAt ℝ (fun t ↦ √(2 * ((1 / 2 : ℝ) * (F t) ^ 2))) t₀ :=
      DifferentiableAt.sqrt (hcomp.const_mul 2) (by positivity)
    exact hF_not_diff (hsqrt_diff.congr_of_eventuallyEq hF_eq_sqrt)

/-- Full Assumption 3.1 (R1)–(R5) counterexample witness for Lemma 3.1 (`lem:lipschitz-forward`,
line 378) and Lemma B.1 (`lem:grad-bound`, line 1218): using `pseudoHuberLoss`, all standing
hypotheses (R1)–(R5) hold globally and `W ∈ CompactWeightBox erratum2Dims 2`, yet neither
`W ↦ networkForward ... W (onesVec 1)` nor `W ↦ populationRisk ... W` is Fréchet differentiable
at `W`. -/
theorem not_differentiableAt_depthTwo_assReg_witness :
    let π : Measure (EuclideanSpace ℝ (Fin (erratum2Dims 0)) ×
        EuclideanSpace ℝ (Fin (erratum2Dims (Fin.last 2)))) :=
      Measure.dirac (onesVec 1, (0 : EuclideanSpace ℝ (Fin 1)))
    let σ : ActivationTuple 2 := fun _ z ↦ z
    ((1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) ∧
    ((1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
    IsProbabilityMeasure π ∧
    (∀ᵐ p ∂π, vecMaxNorm p.1 ≤ 1 ∧ vecMaxNorm p.2 ≤ 1) ∧
    ContDiff ℝ (2 : ℕ∞) (Function.uncurry (pseudoHuberLoss (d := 1))) ∧
    (∀ u y : EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ (fun u' ↦ pseudoHuberLoss u' y) u‖ ≤ 1 * (1 + ‖u‖)) ∧
    (∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ‖iteratedFDeriv ℝ 2 (Function.uncurry (pseudoHuberLoss (d := 1))) p‖ ≤ 8) ∧
    (∀ ℓ : Fin 2, ContDiff ℝ (2 : ℕ∞) (σ ℓ) ∧
      (∀ z : ℝ, |deriv (σ ℓ) z| ≤ 1) ∧
      (∀ z : ℝ, |deriv (deriv (σ ℓ)) z| ≤ 1) ∧
      (∀ z : ℝ, |σ ℓ z| ≤ 1 * (1 + |z|))) ∧
    ∃ W : WeightTuple erratum2Dims,
      W ∈ CompactWeightBox erratum2Dims 2 ∧
      ¬ DifferentiableAt ℝ
        (fun W' : WeightTuple erratum2Dims ↦
          networkForward (1 / 2) 2 (1 / 2) σ W' (onesVec 1)) W ∧
      ¬ DifferentiableAt ℝ
        (populationRisk π pseudoHuberLoss (1 / 2) 2 (1 / 2) σ) W := by
  intro π σ
  obtain ⟨t₀, ht₀, hF_not_diff, hcont, hFt₀_pos⟩ := erratum2_path_props
  let idx0 : Fin (erratum2Dims (Fin.last 2)) := ⟨0, by decide⟩
  let F : ℝ → ℝ := fun t ↦
    networkForward (1 / 2) 2 (1 / 2) σ (erratum2WeightPath t) (onesVec 1) idx0
  refine ⟨by norm_num, by norm_num, inferInstance, ?_,
    contDiff_pseudoHuberLoss.of_le (by simp),
    norm_fderiv_pseudoHuberLoss_le, norm_iteratedFDeriv_two_pseudoHuberLoss_le, ?_,
    erratum2WeightPath t₀, ?_, ?_, ?_⟩
  · have hmeas : MeasurableSet
        {p : EuclideanSpace ℝ (Fin (erratum2Dims 0)) ×
          EuclideanSpace ℝ (Fin (erratum2Dims (Fin.last 2))) |
            vecMaxNorm p.1 ≤ 1 ∧ vecMaxNorm p.2 ≤ 1} :=
      ((isClosed_le ((lipschitzWith_vecMaxNorm _).continuous.comp continuous_fst)
        continuous_const).inter
        (isClosed_le ((lipschitzWith_vecMaxNorm _).continuous.comp continuous_snd)
          continuous_const)).measurableSet
    rw [ae_dirac_iff hmeas]
    refine ⟨?_, ?_⟩
    · rw [vecMaxNorm_le_iff zero_le_one]; intro j; fin_cases j; simp
    · rw [vecMaxNorm_le_iff zero_le_one]; intro j; fin_cases j; change |(0 : ℝ)| ≤ 1; norm_num
  · intro ℓ
    refine ⟨contDiff_id, fun z ↦ by simp [σ], fun z ↦ ?_, fun z ↦ ?_⟩
    · have h1 : deriv (σ ℓ) = fun _ : ℝ ↦ (1 : ℝ) := funext fun _ ↦ by simp [σ]
      rw [h1]; simp
    · dsimp [σ]; linarith [abs_nonneg z]
  · intro ℓ
    fin_cases ℓ
    · rw [maxEntryNorm_le_iff (by norm_num)]; intro i j; fin_cases i <;> fin_cases j
      · change |t₀| ≤ 2; rw [abs_of_pos ht₀.1]; linarith [ht₀.2]
      · change |-t₀| ≤ 2; rw [abs_neg, abs_of_pos ht₀.1]; linarith [ht₀.2]
    · rw [maxEntryNorm_le_iff (by norm_num)]; intro i j; fin_cases i; fin_cases j
      · change |(1 : ℝ)| ≤ 2; norm_num
      · change |(0 : ℝ)| ≤ 2; norm_num
  · intro hdiff
    have hcomp : DifferentiableAt ℝ F t₀ := by
      change DifferentiableAt ℝ
        ((EuclideanSpace.proj (𝕜 := ℝ) idx0) ∘
          (fun W' : WeightTuple erratum2Dims ↦
            networkForward (1 / 2) 2 (1 / 2) σ W' (onesVec 1)) ∘
          erratum2WeightPath) t₀
      exact ((EuclideanSpace.proj (𝕜 := ℝ) idx0).differentiableAt.comp _ hdiff).comp t₀
        (erratum2WeightPath_differentiable t₀)
    exact hF_not_diff hcomp
  · intro hdiff
    have hrisk_eq : ∀ t : ℝ,
        populationRisk π pseudoHuberLoss (1 / 2) 2 (1 / 2) σ (erratum2WeightPath t) =
          √(1 + (F t) ^ 2) := fun t ↦ by
      rw [populationRisk_def, integral_dirac]
      change pseudoHuberLoss (networkForward (1 / 2) 2 (1 / 2) σ (erratum2WeightPath t)
        (onesVec 1)) 0 = _
      rw [pseudoHuberLoss_def, sub_zero, EuclideanSpace.real_norm_sq_eq]
      change √(1 + ∑ _ : Fin 1, (F t) ^ 2) = _; simp
    have hcomp : DifferentiableAt ℝ (fun t ↦ √(1 + (F t) ^ 2)) t₀ := by
      have heq : (fun t ↦ √(1 + (F t) ^ 2)) =
          (populationRisk π pseudoHuberLoss (1 / 2) 2 (1 / 2) σ) ∘ erratum2WeightPath :=
        funext fun t ↦ (hrisk_eq t).symm
      rw [heq]; exact hdiff.comp t₀ (erratum2WeightPath_differentiable t₀)
    have hF_eq_sqrt : ∀ᶠ t in 𝓝 t₀, F t = √((√(1 + (F t) ^ 2)) ^ 2 - 1) := by
      filter_upwards [hcont.eventually (lt_mem_nhds hFt₀_pos)] with t ht
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_left, Real.sqrt_sq ht.le]
    have hsub_ne : (√(1 + (F t₀) ^ 2)) ^ 2 - 1 ≠ 0 := by
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_left]; positivity
    have hsqrt_diff : DifferentiableAt ℝ (fun t ↦ √((√(1 + (F t) ^ 2)) ^ 2 - 1)) t₀ :=
      ((hcomp.pow 2).sub_const 1).sqrt hsub_ne
    exact hF_not_diff (hsqrt_diff.congr_of_eventuallyEq hF_eq_sqrt)

end

end Papers.arxiv_2509_00133
