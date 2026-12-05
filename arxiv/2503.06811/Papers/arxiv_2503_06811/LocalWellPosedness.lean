module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2503_06811.DuhamelOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Well-Posedness, Duhamel Contraction, and Theorem 1.3

This module establishes the `W^{1,(4,2)}(ℝ × [0, T])` contraction estimates for `tauMap`,
proves that solutions of the nonlocal bi-Laplacian initial-value problem `(1.1)`–`(1.2)`
coincide with fixed points of `tauMap`, and concludes **Theorem 1.3** in Efendiev and Vougalter
(`arXiv:2503.06811`, Sections 1–2):

1. **Component and full `W^{1,(4,2)}` contraction bounds**:
   * `norm_val_tauMap_sub_sq_le` (`\label{u1u2l2v1v2}`), `norm_dx4_tauMap_sub_sq_le`
     (`\label{u1u2l2v1v22}`), `norm_dt_tauMap_sub_sq_le` (`\label{ddtu1u2l2}`),
     `norm_tauMap_sub_le` (`\label{contr}`), and `contractingWith_tauMap`.
2. **Equivalence and local well-posedness (`Theorem 1.3`)**:
   * `isBiLaplacianSolution_iff_fixedPoint`, `eq_fixedPoint_tauMap_of_isBiLaplacianSolution`, and
     `theorem_1_3_contraction_and_wellPosedness`.

## Main declarations

* `Papers.«arxiv-2503.06811».norm_val_tauMap_sub_sq_le`,
  `Papers.«arxiv-2503.06811».norm_dx4_tauMap_sub_sq_le`,
  `Papers.«arxiv-2503.06811».norm_dt_tauMap_sub_sq_le`
* `Papers.«arxiv-2503.06811».norm_tauMap_sub_le`,
  `Papers.«arxiv-2503.06811».contractingWith_tauMap`
* `Papers.«arxiv-2503.06811».isBiLaplacianSolution_iff_fixedPoint`,
  `Papers.«arxiv-2503.06811».eq_fixedPoint_tauMap_of_isBiLaplacianSolution`
* `Papers.«arxiv-2503.06811».theorem_1_3_contraction_and_wellPosedness`

## Source correspondence

* `main.tex` (lines 372–384, 620–1058):
  * `\label{u1u2l2v1v2}`, `\label{u1u2l2v1v22}`, `\label{ddtu1u2l2}`, `\label{contr}`:
    `norm_val_tauMap_sub_sq_le`, `norm_dx4_tauMap_sub_sq_le`, `norm_dt_tauMap_sub_sq_le`,
    `norm_tauMap_sub_le`
  * Theorem 1.3 & `\label{qlt}`: `contractingWith_tauMap`,
    `isBiLaplacianSolution_iff_fixedPoint`, `theorem_1_3_contraction_and_wellPosedness`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

private instance instIsFiniteMeasureTimeLocal (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  isFiniteMeasure_timeMeasure T

/-- Space-time `L²` contraction bound on `(tauMap ... v₁ - tauMap ... v₂).val`
(`\label{u1u2l2v1v2}`). -/
theorem norm_val_tauMap_sub_sq_le {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v₁ v₂ : ParabolicW142 T) :
    ‖(tauMap hT ha b G hF u₀ v₁ - tauMap hT ha b G hF u₀ v₂).val‖ ^ 2 ≤
      Real.exp (2 * a * T) * l ^ 2 * T ^ 2 * (∫ x : ℝ, |kernelVal G x|) ^ 2 *
        ‖(v₁ - v₂).val‖ ^ 2 := by
  have hCG : 0 ≤ ∫ x : ℝ, |kernelVal G x| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← norm_parabolicValSlice T _, parabolicValSlice_sub]
  refine (norm_tauSlice_sub_sq_le hT ha b
    (integrableOn_nonlocalReaction_slice G hF v₁) (integrableOn_nonlocalReaction_slice G hF v₂)
    v₁ v₂ (mul_nonneg hCG hF.l_pos.le) (fun _ ↦ norm_nonlocalReactionLp_sub_le G hF _ _)
    ((parabolicValSlice_tauMap_ae hT ha b G hF u₀ v₁).mono fun t ht ↦
      ht.trans (tauValCurve_def ha b G hF u₀ v₁ t))
    ((parabolicValSlice_tauMap_ae hT ha b G hF u₀ v₂).mono fun t ht ↦
      ht.trans (tauValCurve_def ha b G hF u₀ v₂ t))).trans_eq ?_
  rw [mul_pow]; ring

/-- Space-time `L²` contraction bound on `(tauMap ... v₁ - tauMap ... v₂).dx4`
(`\label{u1u2l2v1v22}`). -/
theorem norm_dx4_tauMap_sub_sq_le {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v₁ v₂ : ParabolicW142 T) :
    ‖(tauMap hT ha b G hF u₀ v₁ - tauMap hT ha b G hF u₀ v₂).dx4‖ ^ 2 ≤
      Real.exp (2 * a * T) * l ^ 2 * T ^ 2 * (∫ x : ℝ, |kernelFourthDeriv G x|) ^ 2 *
        ‖(v₁ - v₂).val‖ ^ 2 := by
  have hCG4 : 0 ≤ ∫ x : ℝ, |kernelFourthDeriv G x| := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← norm_parabolicDx4Slice T _, parabolicDx4Slice_sub]
  refine (norm_tauSlice_sub_sq_le hT ha b
    (integrableOn_nonlocalReactionDx4_slice G hF v₁)
    (integrableOn_nonlocalReactionDx4_slice G hF v₂)
    v₁ v₂ (mul_nonneg hCG4 hF.l_pos.le) (fun _ ↦ norm_nonlocalReactionDx4Lp_sub_le G hF _ _)
    ((parabolicDx4Slice_tauMap_ae hT ha b G hF u₀ v₁).mono fun t ht ↦
      ht.trans (tauDx4Curve_def ha b G hF u₀ v₁ t))
    ((parabolicDx4Slice_tauMap_ae hT ha b G hF u₀ v₂).mono fun t ht ↦
      ht.trans (tauDx4Curve_def ha b G hF u₀ v₂ t))).trans_eq ?_
  rw [mul_pow]; ring

/-- Space-time `L²` contraction bound on `(tauMap ... v₁ - tauMap ... v₂).dt`
(`\label{ddtu1u2l2}`). -/
theorem norm_dt_tauMap_sub_sq_le {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v₁ v₂ : ParabolicW142 T) :
    ‖(tauMap hT ha b G hF u₀ v₁ - tauMap hT ha b G hF u₀ v₂).dt‖ ^ 2 ≤
      2 * kernelConst G ^ 2 * l ^ 2 *
        (Real.exp (2 * a * T) * T ^ 2 * (a + |b| + 1) ^ 2 + 1) * ‖(v₁ - v₂).val‖ ^ 2 := by
  let u₁ := tauMap hT ha b G hF u₀ v₁; let u₂ := tauMap hT ha b G hF u₀ v₂
  let d := u₁ - u₂; let g := kernelConst G
  have hg : 0 ≤ g := kernelConst_nonneg G; have hl : 0 ≤ l := hF.l_pos.le
  have hval_sq := norm_val_tauMap_sub_sq_le hT ha b G hF u₀ v₁ v₂
  have hdx4_sq := norm_dx4_tauMap_sub_sq_le hT ha b G hF u₀ v₁ v₂
  have hg_sq : (∫ x : ℝ, |kernelVal G x|) ^ 2 + (∫ x : ℝ, |kernelFourthDeriv G x|) ^ 2 =
      g ^ 2 := by
    dsimp only [g]; rw [kernelConst_def, Real.sq_sqrt (by positivity)]
  let M : ℝ := g * l * Real.exp (a * T) * T * ‖(v₁ - v₂).val‖
  have hM : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = Real.exp (2 * a * T) * l ^ 2 * T ^ 2 * g ^ 2 * ‖(v₁ - v₂).val‖ ^ 2 := by
    dsimp only [M]; rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 2 * (a * T) = 2 * a * T by ring]; ring
  have hle : ∀ x C : ℝ, 0 ≤ x → 0 ≤ C → x ^ 2 ≤ C ^ 2 → x ≤ C := fun _ _ _ _ _ ↦ by nlinarith
  have hval_le : ‖d.val‖ ≤ M := hle _ _ (norm_nonneg _) hM (hval_sq.trans <| by
    have := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_abs_kernelVal_le_kernelConst G) 2
    rw [hM_sq]; gcongr)
  have hdx4_le : ‖d.dx4‖ ≤ M := hle _ _ (norm_nonneg _) hM (hdx4_sq.trans <| by
    have := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_abs_kernelFourthDeriv_le_kernelConst G) 2
    rw [hM_sq]; gcongr)
  have hdx1_le : ‖parabolicDx1 T d‖ ≤ M := hle _ _ (norm_nonneg _) hM <|
    (norm_parabolicDx1_sq_le T d).trans <| (add_le_add hval_sq hdx4_sq).trans_eq <| by
      calc _ = Real.exp (2 * a * T) * l ^ 2 * T ^ 2 *
            ((∫ x, |kernelVal G x|) ^ 2 + (∫ x, |kernelFourthDeriv G x|) ^ 2) *
            ‖(v₁ - v₂).val‖ ^ 2 := by ring
        _ = M ^ 2 := by rw [hg_sq, hM_sq]
  have hnl_sq :
      ‖nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂‖ ^ 2 ≤
        g ^ 2 * l ^ 2 * ‖(v₁ - v₂).val‖ ^ 2 := by
    have heq : (bochnerSpaceTimeEquiv T).symm
        (nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂) =
        nonlocalReactionBochner T G hF (parabolicValSlice T v₁) -
          nonlocalReactionBochner T G hF (parabolicValSlice T v₂) := by
      rw [map_sub, symm_nonlocalReactionSpaceTime, symm_nonlocalReactionSpaceTime,
        parabolicValSlice_def, parabolicValSlice_def]
    rw [← (bochnerSpaceTimeEquiv T).symm.norm_map, heq, norm_sq_bochnerTimeL2_eq,
      ← norm_parabolicValSlice T (v₁ - v₂), parabolicValSlice_sub, norm_sq_bochnerTimeL2_eq,
      ← integral_const_mul]
    refine integral_mono_ae (MeasureTheory.Lp.memLp _).norm.integrable_sq
      ((MeasureTheory.Lp.memLp _).norm.integrable_sq.const_mul _) ?_
    filter_upwards [
      MeasureTheory.Lp.coeFn_sub (nonlocalReactionBochner T G hF (parabolicValSlice T v₁))
        (nonlocalReactionBochner T G hF (parabolicValSlice T v₂)),
      coeFn_nonlocalReactionBochner_ae T G hF (parabolicValSlice T v₁),
      coeFn_nonlocalReactionBochner_ae T G hF (parabolicValSlice T v₂),
      MeasureTheory.Lp.coeFn_sub (parabolicValSlice T v₁) (parabolicValSlice T v₂)]
      with t hsub h1 h2 hv
    rw [hsub, Pi.sub_apply, h1, h2]
    have hg0 := integral_abs_kernelVal_le_kernelConst G
    have hpt : ‖nonlocalReactionLp G hF (parabolicValSlice T v₁ t) -
        nonlocalReactionLp G hF (parabolicValSlice T v₂ t)‖ ≤
        g * l * ‖(parabolicValSlice T v₁ - parabolicValSlice T v₂) t‖ := by
      rw [hv, Pi.sub_apply]; exact (norm_nonlocalReactionLp_sub_le G hF _ _).trans (by gcongr)
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (by ring)
  have hnl_le : ‖nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂‖ ≤
      g * l * ‖(v₁ - v₂).val‖ :=
    hle _ _ (norm_nonneg _) (by positivity) (hnl_sq.trans_eq (by ring))
  have hpde : d.dt = -d.dx4 + b • parabolicDx1 T d + a • d.val +
      (nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂) := by
    have hv : d.val = u₁.val - u₂.val := (sub_eq_add_neg u₁.val u₂.val).symm
    have hx4 : d.dx4 = u₁.dx4 - u₂.dx4 := (sub_eq_add_neg u₁.dx4 u₂.dx4).symm
    have hdt : d.dt = u₁.dt - u₂.dt := (sub_eq_add_neg u₁.dt u₂.dt).symm
    rw [hdt, hv, hx4, parabolicDx1_sub, tauMap_aux_pde, tauMap_aux_pde]
    simp only [smul_sub]; abel
  have hdt_le : ‖d.dt‖ ≤ g * l * Real.exp (a * T) * T * (a + |b| + 1) * ‖(v₁ - v₂).val‖ +
      g * l * ‖(v₁ - v₂).val‖ := by
    rw [hpde]
    calc ‖-d.dx4 + b • parabolicDx1 T d + a • d.val +
          (nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂)‖
        ≤ ‖-d.dx4‖ + ‖b • parabolicDx1 T d‖ + ‖a • d.val‖ +
            ‖nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂‖ :=
          (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left (norm_add_le _ _) _)) _)
      _ = ‖d.dx4‖ + |b| * ‖parabolicDx1 T d‖ + a * ‖d.val‖ +
            ‖nonlocalReactionSpaceTime T G hF v₁ - nonlocalReactionSpaceTime T G hF v₂‖ := by
          rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg ha]
      _ ≤ M + |b| * M + a * M + g * l * ‖(v₁ - v₂).val‖ := by gcongr
      _ = _ := by dsimp only [M]; ring
  calc ‖d.dt‖ ^ 2
      ≤ (g * l * Real.exp (a * T) * T * (a + |b| + 1) * ‖(v₁ - v₂).val‖ +
          g * l * ‖(v₁ - v₂).val‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdt_le 2
    _ ≤ 2 * (g * l * Real.exp (a * T) * T * (a + |b| + 1) * ‖(v₁ - v₂).val‖) ^ 2 +
          2 * (g * l * ‖(v₁ - v₂).val‖) ^ 2 := by
        nlinarith [sq_nonneg
          (g * l * Real.exp (a * T) * T * (a + |b| + 1) * ‖(v₁ - v₂).val‖ -
            g * l * ‖(v₁ - v₂).val‖)]
    _ = 2 * g ^ 2 * l ^ 2 * (Real.exp (2 * a * T) * T ^ 2 * (a + |b| + 1) ^ 2 + 1) *
          ‖(v₁ - v₂).val‖ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
          Nat.cast_ofNat, show 2 * (a * T) = 2 * a * T by ring]; ring

/-- Full `W^{1,(4,2)}(ℝ × [0, T])` contraction inequality (`\label{contr}`). -/
theorem norm_tauMap_sub_le {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v₁ v₂ : ParabolicW142 T) :
    ‖tauMap hT ha b G hF u₀ v₁ - tauMap hT ha b G hF u₀ v₂‖ ≤
      contractionConst G l T a b * ‖v₁ - v₂‖ := by
  let d := tauMap hT ha b G hF u₀ v₁ - tauMap hT ha b G hF u₀ v₂
  let g := kernelConst G
  have hg_sq : (∫ x : ℝ, |kernelVal G x|) ^ 2 + (∫ x : ℝ, |kernelFourthDeriv G x|) ^ 2 =
      g ^ 2 := by
    dsimp only [g]; rw [kernelConst_def, Real.sq_sqrt (by positivity)]
  have hsq : ‖d‖ ^ 2 ≤ (contractionConst G l T a b * ‖(v₁ - v₂).val‖) ^ 2 := by
    rw [ParabolicW142.norm_sq_eq]
    have hval := norm_val_tauMap_sub_sq_le hT ha b G hF u₀ v₁ v₂
    have hdx4 := norm_dx4_tauMap_sub_sq_le hT ha b G hF u₀ v₁ v₂
    have hdt := norm_dt_tauMap_sub_sq_le hT ha b G hF u₀ v₁ v₂
    have hsum : ‖d.dt‖ ^ 2 + ‖d.dx4‖ ^ 2 + ‖d.val‖ ^ 2 ≤
        g ^ 2 * l ^ 2 * (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2) *
          ‖(v₁ - v₂).val‖ ^ 2 := by
      have hfac : Real.exp (2 * a * T) * l ^ 2 * T ^ 2 * (∫ x, |kernelVal G x|) ^ 2 *
            ‖(v₁ - v₂).val‖ ^ 2 +
          Real.exp (2 * a * T) * l ^ 2 * T ^ 2 * (∫ x, |kernelFourthDeriv G x|) ^ 2 *
            ‖(v₁ - v₂).val‖ ^ 2 =
          Real.exp (2 * a * T) * l ^ 2 * T ^ 2 * g ^ 2 * ‖(v₁ - v₂).val‖ ^ 2 := by
        rw [← hg_sq]; ring
      linarith
    exact hsum.trans_eq (by
      rw [contractionConst_def, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)])
  have h1 : ‖d‖ ≤ contractionConst G l T a b * ‖(v₁ - v₂).val‖ := by
    have hnn := mul_nonneg (contractionConst_nonneg G hF.l_pos.le T a b)
      (norm_nonneg (v₁ - v₂).val)
    nlinarith [norm_nonneg d]
  exact h1.trans (mul_le_mul_of_nonneg_left (ParabolicW142.norm_val_le (v₁ - v₂))
    (contractionConst_nonneg G hF.l_pos.le T a b))

/-- Strict contraction witness for `tauMap` under the quantitative smallness condition
`contractionConst G l T a b < 1` (`\label{qlt}`, Theorem 1.3). -/
theorem contractingWith_tauMap {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4} (hG : KernelAssumptions G)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (hqlt : contractionConst G l T a b < 1) :
    ContractingWith
      ⟨contractionConst G l T a b, (contractionConst_pos hG hF.l_pos T a b).le⟩
      (tauMap hT ha b G hF u₀) := by
  refine ⟨by exact_mod_cast hqlt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact norm_tauMap_sub_le hT ha b G hF u₀ v₁ v₂

private lemma eq_zero_of_homog_biLaplacian {T : ℝ} (hT : 0 < T) {a : ℝ} (_ha : 0 ≤ a) (b : ℝ)
    {z : ParabolicW142 T} (hpde : z.dt = -z.dx4 + b • parabolicDx1 T z + a • z.val)
    (hinit : parabolicTrace T hT z 0 = 0) : z = 0 := by
  have hz_trace : ∀ t ∈ Set.Icc 0 T, parabolicTrace T hT z t = 0 := by
    let w : ℕ → ℝ → MeasureTheory.Lp ℂ 2 volume :=
      fun n t ↦ cutoffProj ((n : ℝ) + 1) (parabolicTrace T hT z t)
    have hw_cont : ∀ n : ℕ, ContinuousOn (w n) (Set.Icc 0 T) := fun n ↦
      (cutoffProj ((n : ℝ) + 1)).continuous.comp_continuousOn (continuousOn_parabolicTrace hT z)
    have hslice_eq : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
        w n t = ∫ r in (0 : ℝ)..t,
          cutoffSymbProj a b ((n : ℝ) + 1) (parabolicTrace T hT z r) := fun n t ht ↦ by
      let P := cutoffProj ((n : ℝ) + 1)
      have hftc := parabolicTrace_sub_eq_integral hT z ⟨le_rfl, hT.le⟩ ht
      rw [hinit, sub_zero] at hftc
      have hint_dt : IntervalIntegrable (fun r ↦ parabolicDtSlice T z r) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
        let g : ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := ⇑(parabolicDtSlice T z)
        have hi : Integrable g (timeMeasure T) :=
          (MeasureTheory.Lp.memLp (parabolicDtSlice T z)).integrable (by norm_num)
        rw [timeMeasure_eq_restrict_Ioo T] at hi
        exact IntegrableOn.mono_set hi (Set.Ioo_subset_Ioo_right ht.2)
      calc w n t = P (∫ r in (0 : ℝ)..t, parabolicDtSlice T z r) := by change P _ = _; rw [hftc]
        _ = ∫ r in (0 : ℝ)..t, P (parabolicDtSlice T z r) :=
            (P.intervalIntegral_comp_comm hint_dt).symm
        _ = _ := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
            refine integral_congr_ae ?_
            have hpde_slice : parabolicDtSlice T z = -parabolicDx4Slice T z +
                b • parabolicDx1Slice T z + a • parabolicValSlice T z := by
              have h := congrArg (bochnerSpaceTimeEquiv T).symm hpde
              simp only [map_add, map_neg, map_smul, symm_parabolicDx1,
                ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def] at h
              exact h
            have hle_m : (volume : Measure ℝ).restrict (Set.Ioc 0 t) ≤ timeMeasure T :=
              Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
            have hdt_ae : (parabolicDtSlice T z : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[
                timeMeasure T] fun r ↦ -parabolicDx4Slice T z r +
                  b • parabolicDx1Slice T z r + a • parabolicValSlice T z r := by
              rw [hpde_slice]
              exact coeFn_linearComb_bochner_ae a b (parabolicValSlice T z)
                (parabolicDx4Slice T z) (parabolicDx1Slice T z)
            filter_upwards [hdt_ae.filter_mono (ae_mono hle_m),
              (ae_eq_parabolicTrace hT z).filter_mono (ae_mono hle_m),
              (ae_fourier_parabolicDx4Slice T z).filter_mono (ae_mono hle_m),
              (ae_fourier_parabolicDx1Slice T z).filter_mono (ae_mono hle_m)]
              with r hdt htr h4 h1
            dsimp only [P]
            rw [hdt, cutoffProj_biLaplacian_eq h4 h1, htr]
    have hw_zero : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, w n t = 0 := fun n t ht ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
        (hw_cont n)
      let C := cutoffBound a b ((n : ℝ) + 1)
      have hC_nn : 0 ≤ C := cutoffBound_nonneg a b ((n : ℝ) + 1)
      have hgron : ∀ k : ℕ, ∀ s ∈ Set.Icc 0 T,
          ‖w n s‖ ≤ M * (C * s) ^ k / (k.factorial : ℝ) := by
        intro k; induction k with
        | zero => intro s hs; simpa using hM s hs
        | succ k ih =>
            intro s hs
            have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 T := by
              rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
            have hint : IntervalIntegrable (fun r ↦ C * ‖w n r‖) volume 0 s :=
              ((ContinuousOn.const_mul (hw_cont n).norm C).mono hsub).intervalIntegrable
            have hw_eq : w n s =
                ∫ r in (0 : ℝ)..s, cutoffSymbCLM a b ((n : ℝ) + 1) (w n r) :=
              (hslice_eq n s hs).trans (intervalIntegral.integral_congr fun r _ ↦ by
                dsimp only [w]
                rw [cutoffSymbProj_apply, ← cutoffSymbCLM_cutoffCLM, ← cutoffProj_apply])
            have hle_int : ‖w n s‖ ≤ ∫ r in (0 : ℝ)..s, C * ‖w n r‖ := by
              rw [hw_eq]
              refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
                (intervalIntegral.integral_mono_on hs.1 (((cutoffSymbCLM a b
                  ((n : ℝ) + 1)).continuous.comp_continuousOn (hw_cont n)).norm.mono
                  hsub).intervalIntegrable hint fun r _ ↦
                  norm_cutoffSymbCLM_le a b ((n : ℝ) + 1) (w n r))
            have hstep : ∫ r in (0 : ℝ)..s, C * ‖w n r‖ ≤
                ∫ r in (0 : ℝ)..s, C * (M * (C * r) ^ k / (k.factorial : ℝ)) :=
              intervalIntegral.integral_mono_on hs.1 hint
                (Continuous.intervalIntegrable (by fun_prop) 0 s)
                fun r hr ↦ mul_le_mul_of_nonneg_left (ih r ⟨hr.1, hr.2.trans hs.2⟩) hC_nn
            have hcalc : ∫ r in (0 : ℝ)..s, C * (M * (C * r) ^ k / (k.factorial : ℝ)) =
                M * (C * s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
              rw [show (fun r : ℝ ↦ C * (M * (C * r) ^ k / (k.factorial : ℝ))) =
                  fun r : ℝ ↦ (M * C ^ (k + 1) / (k.factorial : ℝ)) * r ^ k from by
                    ext r; rw [mul_pow]; ring,
                intervalIntegral.integral_const_mul, integral_pow,
                zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul,
                Nat.cast_succ, mul_pow]
              field_simp
            exact hle_int.trans (hstep.trans_eq hcalc)
      have htend : Tendsto (fun k : ℕ ↦ M * (C * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
        simpa [mul_div_assoc, mul_zero] using
          (tendsto_const_nhds (x := M)).mul
            (FloorSemiring.tendsto_pow_div_factorial_atTop (C * t))
      exact norm_le_zero_iff.mp
        (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ hgron k t ht)
    intro t ht
    apply realFourierLp.injective; rw [map_zero]; refine eq_of_forall_cutoffCLM fun n ↦ ?_
    rw [map_zero, ← cutoffProj_apply]; exact hw_zero n t ht
  have hz_val : z.val = 0 := by
    apply (bochnerSpaceTimeEquiv T).symm.injective; rw [map_zero, ← parabolicValSlice_def]
    apply MeasureTheory.Lp.ext
    filter_upwards [ae_eq_parabolicTrace hT z,
      MeasureTheory.Lp.coeFn_zero (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) 2 (timeMeasure T),
      ae_restrict_mem measurableSet_Ioc] with t htr hz ht
    rw [htr, hz, Pi.zero_apply]; exact hz_trace t ⟨ht.1.le, ht.2⟩
  have hz_dx4 : z.dx4 = 0 := by
    apply (bochnerSpaceTimeEquiv T).symm.injective; rw [map_zero, ← parabolicDx4Slice_def]
    apply MeasureTheory.Lp.ext
    have hz_val_slice : parabolicValSlice T z = 0 := by
      rw [parabolicValSlice_def, hz_val, map_zero]
    filter_upwards [ae_fourier_parabolicDx4Slice T z,
      MeasureTheory.Lp.coeFn_zero (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) 2 (timeMeasure T)]
      with t hf4 hz0
    rw [hz0, Pi.zero_apply]; apply realFourierLp.injective; apply MeasureTheory.Lp.ext
    rw [hz_val_slice, hz0, Pi.zero_apply, map_zero] at hf4
    filter_upwards [hf4, MeasureTheory.Lp.coeFn_zero ℂ 2 volume,
      MeasureTheory.Lp.coeFn_zero ℂ 2 volume] with p hp hzp1 hzp2
    rw [hp, hzp1, Pi.zero_apply, mul_zero, map_zero, hzp2, Pi.zero_apply]
  have hz_dt : z.dt = 0 := by
    have hdx1_zero : parabolicDx1 T z = 0 := by
      have hsq := norm_parabolicDx1_sq_le T z
      rw [hz_val, hz_dx4, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (parabolicDx1 T z)])
    rw [hpde, hz_val, hz_dx4, hdx1_zero, neg_zero, smul_zero, smul_zero, add_zero, add_zero]
  exact ParabolicW142.ext hz_val hz_dx4 hz_dt

/-- **Equivalence between PDE solutions and Duhamel fixed points** (`main.tex` lines 382–384):
`u ∈ ParabolicW142 T` solves `(1.1)`–`(1.2)` if and only if `tauMap hT ha b G hF u₀ u = u`. -/
theorem isBiLaplacianSolution_iff_fixedPoint {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (u : ParabolicW142 T) :
    IsBiLaplacianSolution hT a b G hF u₀ u ↔ tauMap hT ha b G hF u₀ u = u := by
  constructor
  · intro hsol
    let z := u - tauMap hT ha b G hF u₀ u
    have hpde_z : z.dt = -z.dx4 + b • parabolicDx1 T z + a • z.val := by
      have hv : z.val = u.val - (tauMap hT ha b G hF u₀ u).val :=
        (sub_eq_add_neg u.val (tauMap hT ha b G hF u₀ u).val).symm
      have hx4 : z.dx4 = u.dx4 - (tauMap hT ha b G hF u₀ u).dx4 :=
        (sub_eq_add_neg u.dx4 (tauMap hT ha b G hF u₀ u).dx4).symm
      have hdt : z.dt = u.dt - (tauMap hT ha b G hF u₀ u).dt :=
        (sub_eq_add_neg u.dt (tauMap hT ha b G hF u₀ u).dt).symm
      rw [hdt, hv, hx4, parabolicDx1_sub, hsol.pde_eq, tauMap_aux_pde]
      simp only [smul_sub]; abel
    have hinit_z : parabolicTrace T hT z 0 = 0 := by
      have hi1 := (hasInitialCondition_def hT u (h4ValueLp u₀)).mp hsol.init_eq
      have hi2 := (hasInitialCondition_def hT (tauMap hT ha b G hF u₀ u) (h4ValueLp u₀)).mp
        (hasInitialCondition_tauMap hT ha b G hF u₀ u)
      rw [parabolicTrace_sub hT u (tauMap hT ha b G hF u₀ u) ⟨le_rfl, hT.le⟩,
        hi1, hi2, sub_self]
    exact (sub_eq_zero.mp (eq_zero_of_homog_biLaplacian hT ha b hpde_z hinit_z)).symm
  · intro hfix
    refine ⟨?_, ?_⟩
    · have hpde := tauMap_aux_pde hT ha b G hF u₀ u; rwa [hfix] at hpde
    · have hinit := hasInitialCondition_tauMap hT ha b G hF u₀ u; rwa [hfix] at hinit

/-- Any solution of `(1.1)`–`(1.2)` coincides with the Banach fixed point of `tauMap` when
`contractionConst G l T a b < 1`. -/
theorem eq_fixedPoint_tauMap_of_isBiLaplacianSolution {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4} (hG : KernelAssumptions G)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (hqlt : contractionConst G l T a b < 1) {w : ParabolicW142 T}
    (hsol : IsBiLaplacianSolution hT a b G hF u₀ w) :
    w = (contractingWith_tauMap hT ha b hG hF u₀ hqlt).fixedPoint (tauMap hT ha b G hF u₀) :=
  (contractingWith_tauMap hT ha b hG hF u₀ hqlt).fixedPoint_unique
    ((isBiLaplacianSolution_iff_fixedPoint hT ha b G hF u₀ w).mp hsol)

/-- **Theorem 1.3** (`arXiv:2503.06811`, `main.tex:372-384`): under `KernelAssumptions G`,
`ReactionAssumptions F k l h`, and the smallness condition `contractionConst G l T a b < 1`,
the Duhamel map `tauMap` is a strict contraction on `W^{1,(4,2)}(ℝ × [0, T])`, and problem
`(1.1)`–`(1.2)` admits a unique solution in `W^{1,(4,2)}(ℝ × [0, T])`, equal to the Banach fixed
point of `tauMap`. -/
theorem theorem_1_3_contraction_and_wellPosedness {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4} (hG : KernelAssumptions G)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (hqlt : contractionConst G l T a b < 1) :
    (∃ K : ℝ≥0, (K : ℝ) = contractionConst G l T a b ∧ (K : ℝ) < 1 ∧
        ContractingWith K (tauMap hT ha b G hF u₀)) ∧
      (∃! w : ParabolicW142 T, IsBiLaplacianSolution hT a b G hF u₀ w) ∧
      IsBiLaplacianSolution hT a b G hF u₀
        ((contractingWith_tauMap hT ha b hG hF u₀ hqlt).fixedPoint
          (tauMap hT ha b G hF u₀)) := by
  have hcw := contractingWith_tauMap hT ha b hG hF u₀ hqlt
  let w := hcw.fixedPoint (tauMap hT ha b G hF u₀)
  have hsol : IsBiLaplacianSolution hT a b G hF u₀ w :=
    (isBiLaplacianSolution_iff_fixedPoint hT ha b G hF u₀ w).mpr hcw.fixedPoint_isFixedPt
  refine ⟨⟨_, rfl, by exact_mod_cast hqlt, hcw⟩, ⟨w, hsol, fun v hv ↦ ?_⟩, hsol⟩
  exact eq_fixedPoint_tauMap_of_isBiLaplacianSolution hT ha b hG hF u₀ hqlt hv

end Papers.arxiv_2503_06811
