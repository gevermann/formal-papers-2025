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

public import Papers.arxiv_2503_06811.DuhamelCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Duhamel Fixed-Point Operator `tauMap`, Trace, and Auxiliary PDE Identity

This module constructs the Duhamel value and fourth-derivative curves `tauValCurve` and
`tauDx4Curve`, verifies their `[0, T]` continuity and `p⁴` Fourier relation, proves the Bochner
fundamental theorem of calculus identity, and packages the fixed-point map
`tauMap : ParabolicW142 T → ParabolicW142 T` (`\label{aux}`) for Efendiev and Vougalter
(`arXiv:2503.06811`, Sections 1–2):

1. **Duhamel spatial curves**:
   * `tauValCurve` and `tauDx4Curve`, with `continuousOn_tauValCurve`, `continuousOn_tauDx4Curve`,
     and `realFourierLp_tauDx4Curve_eq_ae`.
2. **Duhamel fixed-point map `tauMap`**:
   * `tauMap`, slice identities `parabolicValSlice_tauMap_ae` and `parabolicDx4Slice_tauMap_ae`,
     continuous `L²(ℝ)` trace `parabolicTrace_tauMap_eq`, auxiliary PDE `tauMap_aux_pde`, and
     initial condition `hasInitialCondition_tauMap`.

## Main declarations

* `Papers.«arxiv-2503.06811».tauValCurve`, `Papers.«arxiv-2503.06811».tauDx4Curve`
* `Papers.«arxiv-2503.06811».continuousOn_tauValCurve`,
  `Papers.«arxiv-2503.06811».continuousOn_tauDx4Curve`,
  `Papers.«arxiv-2503.06811».realFourierLp_tauDx4Curve_eq_ae`
* `Papers.«arxiv-2503.06811».tauMap`
* `Papers.«arxiv-2503.06811».parabolicValSlice_tauMap_ae`,
  `Papers.«arxiv-2503.06811».parabolicDx4Slice_tauMap_ae`,
  `Papers.«arxiv-2503.06811».parabolicTrace_tauMap_eq`
* `Papers.«arxiv-2503.06811».tauMap_aux_pde`,
  `Papers.«arxiv-2503.06811».hasInitialCondition_tauMap`

## Source correspondence

* `main.tex` (Sections 1–2, `\label{duh}`, `\label{aux}`,
  lines 345–367, 420–620).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

private instance instIsFiniteMeasureTimeOp (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  isFiniteMeasure_timeMeasure T

/-- Duhamel spatial curve `t ↦ S(t) u₀ + ∫_0^t S(t - s) (G * F(v(·, s), ·)) ds` in `L²(ℝ; ℝ)`
defining the value component of `tauMap` (`\label{aux}`). -/
def tauValCurve {T a : ℝ} (ha : 0 ≤ a) (b : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) (t : ℝ) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  semigroupCLM a b ha t (h4ValueLp u₀) +
    ∫ s in (0 : ℝ)..t,
      semigroupCLM a b ha (t - s) (nonlocalReactionLp G hF (parabolicValSlice T v s))

/-- Definitional unfolding of `tauValCurve`. -/
theorem tauValCurve_def {T a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) (t : ℝ) :
    tauValCurve ha b G hF u₀ v t =
      semigroupCLM a b ha t (h4ValueLp u₀) +
        ∫ s in (0 : ℝ)..t,
          semigroupCLM a b ha (t - s) (nonlocalReactionLp G hF (parabolicValSlice T v s)) := by
  unfold tauValCurve; rfl

/-- Duhamel fourth-derivative spatial curve
`t ↦ S(t) (u₀^{(4)}) + ∫_0^t S(t - s) (G^{(4)} * F(v(·, s), ·)) ds` in `L²(ℝ; ℝ)`
(`\label{aux2}`). -/
def tauDx4Curve {T a : ℝ} (ha : 0 ≤ a) (b : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) (t : ℝ) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  semigroupCLM a b ha t (h4FourthDerivLp u₀) +
    ∫ s in (0 : ℝ)..t,
      semigroupCLM a b ha (t - s) (nonlocalReactionDx4Lp G hF (parabolicValSlice T v s))

/-- Definitional unfolding of `tauDx4Curve`. -/
theorem tauDx4Curve_def {T a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) (t : ℝ) :
    tauDx4Curve ha b G hF u₀ v t =
      semigroupCLM a b ha t (h4FourthDerivLp u₀) +
        ∫ s in (0 : ℝ)..t,
          semigroupCLM a b ha (t - s)
            (nonlocalReactionDx4Lp G hF (parabolicValSlice T v s)) := by
  unfold tauDx4Curve; rfl

/-- Continuity of `tauValCurve ha b G hF u₀ v` on `[0, T]` in `L²(ℝ; ℝ)`. -/
theorem continuousOn_tauValCurve {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    ContinuousOn (tauValCurve ha b G hF u₀ v) (Set.Icc 0 T) := by
  rw [show tauValCurve ha b G hF u₀ v = _ from funext (tauValCurve_def ha b G hF u₀ v)]
  exact (continuous_semigroupCLM_apply a b ha (h4ValueLp u₀)).continuousOn.add
    (continuousOn_duhamelIntegral a b ha hT (integrableOn_nonlocalReaction_slice G hF v))

/-- Continuity of `tauDx4Curve ha b G hF u₀ v` on `[0, T]` in `L²(ℝ; ℝ)`. -/
theorem continuousOn_tauDx4Curve {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    ContinuousOn (tauDx4Curve ha b G hF u₀ v) (Set.Icc 0 T) := by
  rw [show tauDx4Curve ha b G hF u₀ v = _ from funext (tauDx4Curve_def ha b G hF u₀ v)]
  exact (continuous_semigroupCLM_apply a b ha (h4FourthDerivLp u₀)).continuousOn.add
    (continuousOn_duhamelIntegral a b ha hT (integrableOn_nonlocalReactionDx4_slice G hF v))

/-- Spatial fourth-derivative Fourier multiplier identity for `tauDx4Curve` and `tauValCurve` at
every `t ∈ [0, T]`:
`realFourierLp (tauDx4Curve ... t) p = p⁴ * realFourierLp (tauValCurve ... t) p`
almost everywhere on `ℝ` (`\label{aux2}`). -/
theorem realFourierLp_tauDx4Curve_eq_ae {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (tauDx4Curve ha b G hF u₀ v t) p =
        (p : ℂ) ^ 4 * realFourierLp (tauValCurve ha b G hF u₀ v t) p := by
  refine ae_pow4_of_forall_cutoffCLM fun n ↦ ?_
  let R : ℝ := (n : ℝ) + 1; let P := cutoffProj R
  let Q := (cutoffPow4CLM R).restrictScalars ℝ ∘L realFourierLp.toContinuousLinearMap
  have hsemi : ∀ w₄ w₀ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ),
      (∀ᵐ p ∂(volume : Measure ℝ), realFourierLp w₄ p = (p : ℂ) ^ 4 * realFourierLp w₀ p) →
      ∀ τ : ℝ, P (semigroupCLM a b ha τ w₄) = Q (semigroupCLM a b ha τ w₀) := by
    intro w₄ w₀ hw τ; dsimp only [P, Q]; rw [cutoffProj_apply]; apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_cutoffCLM R (realFourierLp (semigroupCLM a b ha τ w₄)),
      coeFn_cutoffPow4CLM R (realFourierLp (semigroupCLM a b ha τ w₀)),
      realFourierLp_semigroupCLM_ae a b ha τ w₄,
      realFourierLp_semigroupCLM_ae a b ha τ w₀, hw] with p hp hq h4 h0 hw'
    change (cutoffCLM R (realFourierLp (semigroupCLM a b ha τ w₄)) : ℝ → ℂ) p =
      (cutoffPow4CLM R (realFourierLp (semigroupCLM a b ha τ w₀)) : ℝ → ℂ) p
    rw [hp, hq, h4, h0, hw', freqCutoff_def, freqCutoff_def]; split_ifs <;> ring
  have hu₀ : ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (h4FourthDerivLp u₀) p = (p : ℂ) ^ 4 * realFourierLp (h4ValueLp u₀) p := by
    rw [realFourierLp_eq_bochnerPlancherel, realFourierLp_eq_bochnerPlancherel]
    exact bochnerFourier_h4FourthDerivLp_ae u₀
  have h1 := intervalIntegrable_semigroup_comp a b ha hT
    (integrableOn_nonlocalReactionDx4_slice G hF v) ht
  have h2 := intervalIntegrable_semigroup_comp a b ha hT
    (integrableOn_nonlocalReaction_slice G hF v) ht
  rw [← cutoffProj_apply]
  change P (tauDx4Curve ha b G hF u₀ v t) = Q (tauValCurve ha b G hF u₀ v t)
  rw [tauDx4Curve_def, tauValCurve_def, map_add, map_add, hsemi _ _ hu₀ t,
    ← P.intervalIntegral_comp_comm h1, ← Q.intervalIntegral_comp_comm h2]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦
    hsemi _ _ (realFourierLp_nonlocalReactionDx4Lp_ae G hF (parabolicValSlice T v s)) (t - s)

private def tauDx1Curve {T a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) (t : ℝ) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  dx1ValCLM (tauValCurve ha b G hF u₀ v t) + dx1Dx4CLM (tauDx4Curve ha b G hF u₀ v t)

private def tauDtCurve {T a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) (t : ℝ) : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  -tauDx4Curve ha b G hF u₀ v t + b • tauDx1Curve ha b G hF u₀ v t +
    a • tauValCurve ha b G hF u₀ v t + nonlocalReactionLp G hF (parabolicValSlice T v t)

private lemma intervalIntegrable_tauDtCurve {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (tauDtCurve ha b G hF u₀ v) volume 0 t := by
  have hc0 := continuousOn_tauValCurve hT ha b G hF u₀ v
  have hc4 := continuousOn_tauDx4Curve hT ha b G hF u₀ v
  have hc1 : ContinuousOn (tauDx1Curve ha b G hF u₀ v) (Set.Icc 0 T) :=
    (dx1ValCLM.continuous.comp_continuousOn hc0).add
      (dx1Dx4CLM.continuous.comp_continuousOn hc4)
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  refine (((hc4.neg.add (hc1.const_smul b)).add (hc0.const_smul a)).mono
    hsub).intervalIntegrable.add ?_
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  exact (integrableOn_nonlocalReaction_slice G hF v).mono_set (Set.Ioo_subset_Ioo_right ht.2)

private lemma tauValCurve_ftc {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    tauValCurve ha b G hF u₀ v t =
      h4ValueLp u₀ + ∫ r in (0 : ℝ)..t, tauDtCurve ha b G hF u₀ v r := by
  apply realFourierLp.injective; refine eq_of_forall_cutoffCLM fun n ↦ ?_
  let R : ℝ := (n : ℝ) + 1; let P := cutoffProj R; let B := cutoffSymbProj a b R
  let W : ℝ → MeasureTheory.Lp ℝ 2 volume :=
    fun r ↦ nonlocalReactionLp G hF (parabolicValSlice T v r)
  have hW_int : IntegrableOn W (Set.Ioo 0 T) volume :=
    integrableOn_nonlocalReaction_slice G hF v
  have hRHS : P (h4ValueLp u₀ + ∫ r in (0 : ℝ)..t, tauDtCurve ha b G hF u₀ v r) =
      P (h4ValueLp u₀) + ∫ r in (0 : ℝ)..t, (B (tauValCurve ha b G hF u₀ v r) + P (W r)) := by
    dsimp only [P]; rw [map_add]; congr 1
    rw [← (cutoffProj R).intervalIntegral_comp_comm
      (intervalIntegrable_tauDtCurve hT ha b G hF u₀ v ht)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hr
    have h4 := realFourierLp_tauDx4Curve_eq_ae hT ha b G hF u₀ v ⟨hr.1, hr.2.trans ht.2⟩
    have h1 : ∀ᵐ p ∂(volume : Measure ℝ),
        realFourierLp (tauDx1Curve ha b G hF u₀ v r) p =
          Complex.I * (p : ℂ) * realFourierLp (tauValCurve ha b G hF u₀ v r) p :=
      realFourierLp_dx1Split_ae h4
    change cutoffProj R (-tauDx4Curve ha b G hF u₀ v r + b • tauDx1Curve ha b G hF u₀ v r +
      a • tauValCurve ha b G hF u₀ v r + W r) = _
    rw [map_add, cutoffProj_biLaplacian_eq h4 h1]
  have hLHS : P (tauValCurve ha b G hF u₀ v t) =
      P (h4ValueLp u₀) + ∫ r in (0 : ℝ)..t, (B (tauValCurve ha b G hF u₀ v r) + P (W r)) := by
    dsimp only [P]; rw [tauValCurve_def, map_add]
    have heq1 : P (semigroupCLM a b ha t (h4ValueLp u₀)) =
        P (h4ValueLp u₀) + ∫ r in (0 : ℝ)..t, B (semigroupCLM a b ha r (h4ValueLp u₀)) := by
      rw [← integral_cutoffSymb_semigroup a b ha R ht.1 (h4ValueLp u₀), add_sub_cancel]
    have hint_A : IntervalIntegrable
        (fun r ↦ B (semigroupCLM a b ha r (h4ValueLp u₀))) volume 0 t :=
      (B.continuous.comp (continuous_semigroupCLM_apply a b ha (h4ValueLp u₀))).intervalIntegrable
        0 t
    have hint_W : IntervalIntegrable W volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (hW_int.mono_set (Set.Ioo_subset_Ioo_right ht.2))
    have hint_B : IntervalIntegrable (fun r ↦
        B (∫ s in (0 : ℝ)..r, semigroupCLM a b ha (r - s) (W s)) + P (W r)) volume 0 t := by
      refine IntervalIntegrable.add (ContinuousOn.intervalIntegrable ?_)
        ⟨P.integrable_comp hint_W.1, P.integrable_comp hint_W.2⟩
      rw [Set.uIcc_of_le ht.1]
      exact B.continuous.comp_continuousOn
        ((continuousOn_duhamelIntegral a b ha hT hW_int).mono (Set.Icc_subset_Icc_right ht.2))
    rw [heq1, fubini_cutoffSymb_duhamel a b ha R hT hW_int ht, add_assoc,
      ← intervalIntegral.integral_add hint_A hint_B]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← add_assoc, ← map_add, ← tauValCurve_def]
  rw [← cutoffProj_apply, ← cutoffProj_apply]
  exact hLHS.trans hRHS.symm

private def tauValBochner {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) : BochnerTimeL2 T :=
  (memLp_timeMeasure_of_continuousOn
    (continuousOn_tauValCurve hT.le ha b G hF u₀ v)).toLp (tauValCurve ha b G hF u₀ v)

private def tauDx4Bochner {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) : BochnerTimeL2 T :=
  (memLp_timeMeasure_of_continuousOn
    (continuousOn_tauDx4Curve hT.le ha b G hF u₀ v)).toLp (tauDx4Curve ha b G hF u₀ v)

private def tauDtBochner {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) : BochnerTimeL2 T :=
  -tauDx4Bochner hT ha b G hF u₀ v +
    b • (dx1ValCLM.compLpL 2 (timeMeasure T) (tauValBochner hT ha b G hF u₀ v) +
      dx1Dx4CLM.compLpL 2 (timeMeasure T) (tauDx4Bochner hT ha b G hF u₀ v)) +
    a • tauValBochner hT ha b G hF u₀ v + nonlocalReactionBochner T G hF (parabolicValSlice T v)

private lemma coeFn_tauValBochner_ae {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    (tauValBochner hT ha b G hF u₀ v : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T]
      tauValCurve ha b G hF u₀ v :=
  (memLp_timeMeasure_of_continuousOn (continuousOn_tauValCurve hT.le ha b G hF u₀ v)).coeFn_toLp

private lemma coeFn_tauDx4Bochner_ae {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    (tauDx4Bochner hT ha b G hF u₀ v : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T]
      tauDx4Curve ha b G hF u₀ v :=
  (memLp_timeMeasure_of_continuousOn (continuousOn_tauDx4Curve hT.le ha b G hF u₀ v)).coeFn_toLp

private lemma tauValBochner_ftc {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    ∀ᵐ t ∂timeMeasure T, tauValBochner hT ha b G hF u₀ v t =
      h4ValueLp u₀ + ∫ r in (0 : ℝ)..t, tauDtBochner hT ha b G hF u₀ v r := by
  let Uv := tauValBochner hT ha b G hF u₀ v; let U4 := tauDx4Bochner hT ha b G hF u₀ v
  let U1 := dx1ValCLM.compLpL 2 (timeMeasure T) Uv + dx1Dx4CLM.compLpL 2 (timeMeasure T) U4
  let Ut := tauDtBochner hT ha b G hF u₀ v
  have hdt_ae : (Ut : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T]
      tauDtCurve ha b G hF u₀ v := by
    filter_upwards [MeasureTheory.Lp.coeFn_add (-U4 + b • U1 + a • Uv)
        (nonlocalReactionBochner T G hF (parabolicValSlice T v)),
      coeFn_linearComb_bochner_ae a b Uv U4 U1,
      MeasureTheory.Lp.coeFn_add (dx1ValCLM.compLpL 2 (timeMeasure T) Uv)
        (dx1Dx4CLM.compLpL 2 (timeMeasure T) U4),
      dx1ValCLM.coeFn_compLpL Uv, dx1Dx4CLM.coeFn_compLpL U4,
      coeFn_nonlocalReactionBochner_ae T G hF (parabolicValSlice T v),
      coeFn_tauValBochner_ae hT ha b G hF u₀ v, coeFn_tauDx4Bochner_ae hT ha b G hF u₀ v]
      with t hadd hlin h1add hcv hcd hnl hv hd
    change (-U4 + b • U1 + a • Uv + nonlocalReactionBochner T G hF (parabolicValSlice T v)) t = _
    rw [hadd, Pi.add_apply, hlin, h1add, Pi.add_apply, hcv, hcd, hnl, hv, hd]; rfl
  filter_upwards [coeFn_tauValBochner_ae hT ha b G hF u₀ v,
    ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
  have hivl : ∫ r in (0 : ℝ)..t, Ut r = ∫ r in (0 : ℝ)..t, tauDtCurve ha b G hF u₀ v r := by
    rw [intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioc_subset_Ioc_right ht_mem.2) hdt_ae)
  rw [ht, hivl]; exact tauValCurve_ftc hT.le ha b G hF u₀ v ⟨ht_mem.1.le, ht_mem.2⟩

private lemma tauDx4Bochner_four {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (tauDx4Bochner hT ha b G hF u₀ v t) p =
        (p : ℂ) ^ 4 * realFourierLp (tauValBochner hT ha b G hF u₀ v t) p := by
  filter_upwards [coeFn_tauValBochner_ae hT ha b G hF u₀ v,
    coeFn_tauDx4Bochner_ae hT ha b G hF u₀ v, ae_restrict_mem measurableSet_Ioc]
    with t ht0 ht4 ht_mem
  rw [ht0, ht4]
  exact realFourierLp_tauDx4Curve_eq_ae hT.le ha b G hF u₀ v ⟨ht_mem.1.le, ht_mem.2⟩

/-- Duhamel fixed-point operator `τ_{a,b} : W^{1,(4,2)}(ℝ × [0, T]) → W^{1,(4,2)}(ℝ × [0, T])`
(`\label{aux}`). -/
def tauMap {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) : ParabolicW142 T :=
  parabolicW142OfBochner hT (h4ValueLp u₀)
    (tauValBochner hT ha b G hF u₀ v) (tauDx4Bochner hT ha b G hF u₀ v)
    (tauDtBochner hT ha b G hF u₀ v)
    (tauValBochner_ftc hT ha b G hF u₀ v) (tauDx4Bochner_four hT ha b G hF u₀ v)

/-- Almost-everywhere slice formula for `parabolicValSlice T (tauMap ...)`. -/
theorem parabolicValSlice_tauMap_ae {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    (parabolicValSlice T (tauMap hT ha b G hF u₀ v) :
      ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[timeMeasure T]
      tauValCurve ha b G hF u₀ v := by
  unfold tauMap; rw [parabolicValSlice_parabolicW142OfBochner]
  exact coeFn_tauValBochner_ae hT ha b G hF u₀ v

/-- Almost-everywhere slice formula for `parabolicDx4Slice T (tauMap ...)`. -/
theorem parabolicDx4Slice_tauMap_ae {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    (parabolicDx4Slice T (tauMap hT ha b G hF u₀ v) :
      ℝ → MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) =ᵐ[timeMeasure T]
      tauDx4Curve ha b G hF u₀ v := by
  unfold tauMap; rw [parabolicDx4Slice_parabolicW142OfBochner]
  exact coeFn_tauDx4Bochner_ae hT ha b G hF u₀ v

/-- Continuous `L²(ℝ)` trace identity for `tauMap`: for every `t ∈ [0, T]`,
`parabolicTrace T hT (tauMap hT ha b G hF u₀ v) t = tauValCurve ha b G hF u₀ v t`. -/
theorem parabolicTrace_tauMap_eq {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    parabolicTrace T hT (tauMap hT ha b G hF u₀ v) t = tauValCurve ha b G hF u₀ v t :=
  parabolicTrace_eqOn_of_continuousOn hT _
    (continuousOn_tauValCurve hT.le ha b G hF u₀ v)
    (parabolicValSlice_tauMap_ae hT ha b G hF u₀ v) ht

/-- Auxiliary PDE identity satisfied by `u = tauMap hT ha b G hF u₀ v`:
`u.dt = -u.dx4 + b • ∂_x u + a • u.val + nonlocalReactionSpaceTime T G hF v`. -/
theorem tauMap_aux_pde {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    (tauMap hT ha b G hF u₀ v).dt =
      -(tauMap hT ha b G hF u₀ v).dx4 +
        b • parabolicDx1 T (tauMap hT ha b G hF u₀ v) +
        a • (tauMap hT ha b G hF u₀ v).val +
        nonlocalReactionSpaceTime T G hF v := by
  apply (bochnerSpaceTimeEquiv T).symm.injective
  simp only [map_add, map_neg, map_smul, symm_parabolicDx1, symm_nonlocalReactionSpaceTime,
    ← parabolicDtSlice_def, ← parabolicDx4Slice_def, ← parabolicValSlice_def]
  let u := tauMap hT ha b G hF u₀ v
  have hdx1 : parabolicDx1Slice T u =
      dx1ValCLM.compLpL 2 (timeMeasure T) (parabolicValSlice T u) +
        dx1Dx4CLM.compLpL 2 (timeMeasure T) (parabolicDx4Slice T u) := by
    apply MeasureTheory.Lp.ext
    filter_upwards [ae_fourier_parabolicDx1Slice T u, ae_fourier_parabolicDx4Slice T u,
      MeasureTheory.Lp.coeFn_add (dx1ValCLM.compLpL 2 (timeMeasure T) (parabolicValSlice T u))
        (dx1Dx4CLM.compLpL 2 (timeMeasure T) (parabolicDx4Slice T u)),
      dx1ValCLM.coeFn_compLpL (parabolicValSlice T u),
      dx1Dx4CLM.coeFn_compLpL (parabolicDx4Slice T u)] with t h1 h4 hadd hv hd
    rw [hadd, Pi.add_apply, hv, hd]; apply realFourierLp.injective; apply MeasureTheory.Lp.ext
    filter_upwards [h1, realFourierLp_dx1Split_ae h4] with p hp1 hp2
    exact hp1.trans hp2.symm
  change parabolicDtSlice T u =
    -parabolicDx4Slice T u + b • parabolicDx1Slice T u + a • parabolicValSlice T u +
      nonlocalReactionBochner T G hF (parabolicValSlice T v)
  rw [hdx1]; unfold u tauMap
  rw [parabolicDtSlice_parabolicW142OfBochner, parabolicDx4Slice_parabolicW142OfBochner,
    parabolicValSlice_parabolicW142OfBochner]; rfl

/-- `tauMap hT ha b G hF u₀ v` satisfies the initial condition `u(·, 0) = u₀`. -/
theorem hasInitialCondition_tauMap {T : ℝ} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (u₀ : SpaceH4) (v : ParabolicW142 T) :
    HasInitialCondition hT (tauMap hT ha b G hF u₀ v) (h4ValueLp u₀) := by
  unfold tauMap; exact hasInitialCondition_parabolicW142OfBochner hT _ _ _ _ _ _

end Papers.arxiv_2503_06811
