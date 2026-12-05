module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Leblé,
"The hexagonal lattice is universally locally optimal", arXiv:2511.03353 (v1),
https://arxiv.org/abs/2511.03353. Original paper copyright (c) 2025 Thomas Leblé,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2511_03353.LatticeSumSmallAlpha
public import Papers.arxiv_2511_03353.SpectralMeasure
public import Papers.arxiv_2511_03353.GaussianMixture

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Small-`α` Coercivity, Taylor, and High-Layer Bounds (Section 3.2)

Formalization of Steps 1, 4, and 5 of Section 3.2 of `arXiv:2511.03353v1`
(`localopt_with_CM_all.tex`):
- Coercivity of `mainLow` (`exists_mainLow_coercive`, Step 4 `MainLowLowerbound`).
- Reverse comparison between `spectralSize` and `firstShellSize`
  (`spectralSize_le_firstShellSize`, used in Section 3.3).
- Third-order Taylor error bound for `gaussianFn` (`gaussianFn_taylor3_abs_le`, Step 1).
- High-layer lower bound (`highLayers_lb`, Claim 3.8 `claim:highLayers`, `eq:LBHighLayers`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_03353

open MeasureTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal Matrix

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Part 1: Coercivity of `mainLow` and Reverse `SM(p)` vs `FS(p)` Bound -/

section CoercivityAndReverseBound

private lemma integrable_norm_sq_traceMeasure (Cs : PosSemidefMatrixMeasure) :
    Integrable (fun ω : R2 ↦ ‖ω‖ ^ 2) Cs.traceMeasure := by
  refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable
    ((rStar / Real.sqrt 3) ^ 2) ?_
  filter_upwards [ae_iff.mpr Cs.traceMeasure_compl_dualVoronoiCell] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem_dualVoronoiCell hω) 2

private lemma psiDualSum_le_const_of_mem_dualVoronoiCell {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : R2, ‖v‖ = 1 → ∀ ω ∈ dualVoronoiCell,
      psiDualSum α v ω ≤ B := by
  have hc : 0 < Real.pi / (2 * α) := by positivity [Real.pi_pos]
  let c0 : ℝ := Real.pi / (2 * α)
  let R0 : ℝ := rStar / Real.sqrt 3
  have hsum_k : Summable fun k : dualHexSubmodule ↦
      (2 * ‖(k : R2)‖ ^ 2 + 2 * R0 ^ 2) * Real.exp (-c0 * ‖(k : R2)‖ ^ 2) := by
    have h1 : Summable fun k : dualHexSubmodule ↦
        ‖(k : R2)‖ ^ 2 * Real.exp (-c0 * ‖(k : R2)‖ ^ 2) := by
      have hs := ZLattice.summable_exp_neg_mul_norm_add_sq (L := dualHexSubmodule)
        (c := c0 / 2) (by positivity) (0 : R2)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hs.mul_left (2 / c0))
      have hmul := mul_le_mul_of_nonneg_left (show (c0 / 2) * ‖(k : R2)‖ ^ 2 ≤
          Real.exp ((c0 / 2) * ‖(k : R2)‖ ^ 2) by
        linarith [Real.add_one_le_exp ((c0 / 2) * ‖(k : R2)‖ ^ 2)])
        (Real.exp_pos (-c0 * ‖(k : R2)‖ ^ 2)).le
      rw [← Real.exp_add, show -c0 * ‖(k : R2)‖ ^ 2 + (c0 / 2) * ‖(k : R2)‖ ^ 2 =
        -(c0 / 2) * ‖(k : R2)‖ ^ 2 by ring] at hmul
      simpa [zero_add] using show ‖(k : R2)‖ ^ 2 * Real.exp (-c0 * ‖(k : R2)‖ ^ 2) ≤
        (2 / c0) * Real.exp (-(c0 / 2) * ‖(k : R2)‖ ^ 2) by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    have h2 : Summable fun k : dualHexSubmodule ↦ Real.exp (-c0 * ‖(k : R2)‖ ^ 2) := by
      simpa [zero_add] using ZLattice.summable_exp_neg_mul_norm_add_sq
        (L := dualHexSubmodule) (c := c0) hc (0 : R2)
    exact ((h1.mul_left 2).add (h2.mul_left (2 * R0 ^ 2))).congr fun k ↦ by ring
  refine ⟨Real.exp ((Real.pi / α) * R0 ^ 2) * ∑' k : dualHexSubmodule,
      (2 * ‖(k : R2)‖ ^ 2 + 2 * R0 ^ 2) * Real.exp (-c0 * ‖(k : R2)‖ ^ 2),
    mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ ↦ by positivity), fun v hv ω hω ↦ ?_⟩
  rw [psiDualSum_def, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_psiDualSum_term hα v ω) (hsum_k.mul_left _)
  have hω_sq : ‖ω‖ ^ 2 ≤ R0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_mem_dualVoronoiCell hω) 2
  have hnorm_hi : ‖(k : R2) + ω‖ ^ 2 ≤ 2 * ‖(k : R2)‖ ^ 2 + 2 * R0 ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (k : R2) ω) 2
    nlinarith [sq_nonneg (‖(k : R2)‖ - ‖ω‖)]
  have hnorm_lo : (1 / 2 : ℝ) * ‖(k : R2)‖ ^ 2 - R0 ^ 2 ≤ ‖(k : R2) + ω‖ ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (show ‖(k : R2)‖ ≤ ‖(k : R2) + ω‖ + ‖ω‖ by
      simpa [add_sub_cancel_right] using norm_sub_le ((k : R2) + ω) ω) 2
    nlinarith [sq_nonneg (‖(k : R2) + ω‖ - ‖ω‖)]
  have hcs : ⟪(k : R2) + ω, v⟫_ℝ ^ 2 ≤ ‖(k : R2) + ω‖ ^ 2 := by
    have h := abs_real_inner_le_norm ((k : R2) + ω) v
    rw [hv, mul_one] at h; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hexp_le : Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2) ≤
      Real.exp ((Real.pi / α) * R0 ^ 2) * Real.exp (-c0 * ‖(k : R2)‖ ^ 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hpa : 0 < Real.pi / α := by positivity [Real.pi_pos]
    rw [show c0 = (1 / 2 : ℝ) * (Real.pi / α) by dsimp only [c0]; ring]; nlinarith
  linarith [mul_le_mul (hcs.trans hnorm_hi) hexp_le (Real.exp_pos _).le (by positivity)]

private noncomputable def dualHexEquivNat : ℕ ≃ dualHexSubmodule :=
  (Denumerable.eqv (ℤ × ℤ)).symm.trans
    { toFun := fun q ↦ ⟨planarRot90 (hexPoint q.1 q.2 : R2), mem_dualHexSubmodule_iff.mpr (by
        rw [planarRot90.symm_apply_apply]; exact (hexPoint q.1 q.2).2)⟩
      invFun := fun k ↦ hexCoord ⟨planarRot90.symm (k : R2), mem_dualHexSubmodule_iff.mp k.2⟩
      left_inv := fun q ↦ by
        simp only [planarRot90.symm_apply_apply, Subtype.coe_eta, hexCoord_hexPoint]
      right_inv := fun k ↦ Subtype.ext (by
        dsimp only; rw [hexPoint_hexCoord, planarRot90.apply_symm_apply]) }

private lemma integrable_mainLow_integrand {α : ℝ} (hα : 0 < α)
    (Cs : PosSemidefMatrixMeasure) :
    Integrable (fun ω : R2 ↦
      eigVal1 (Cs.traceDeriv ω) *
        (psiDualSum α (eigVec1 (Cs.traceDeriv ω)) ω - psiDualSum α (eigVec1 (Cs.traceDeriv ω)) 0) +
      eigVal2 (Cs.traceDeriv ω) *
        (psiDualSum α (eigVec2 (Cs.traceDeriv ω)) ω - psiDualSum α (eigVec2 (Cs.traceDeriv ω)) 0))
      Cs.traceMeasure := by
  let D := Cs.traceDeriv
  let gTerm : dualHexSubmodule → R2 → ℝ := fun k ω ↦
    Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2) *
      (∑ a : Fin 2, ∑ b : Fin 2, ((k : R2) + ω) a * ((k : R2) + ω) b * D ω a b) -
    Real.exp (-(Real.pi / α) * ‖(k : R2)‖ ^ 2) *
      (∑ a : Fin 2, ∑ b : Fin 2, (k : R2) a * (k : R2) b * D ω a b)
  let G : R2 → ℝ := fun ω ↦ ∑' k : dualHexSubmodule, gTerm k ω
  have hmeas_D : ∀ a b : Fin 2, Measurable (fun ω : R2 ↦ D ω a b) := fun a b ↦ by
    simpa only [D, PosSemidefMatrixMeasure.traceDeriv_apply] using
      (Cs.entry a b).measurable_rnDeriv Cs.traceMeasure
  have hmeas_gTerm : ∀ k : dualHexSubmodule, Measurable (gTerm k) := fun k ↦ by
    have hcoord : ∀ a : Fin 2, Measurable (fun ω : R2 ↦ ((k : R2) + ω) a) := fun a ↦
      (EuclideanSpace.proj a).continuous.measurable.comp
        (continuous_const.add continuous_id).measurable
    have hexp : Measurable (fun ω : R2 ↦ Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_const.add continuous_id).norm.pow 2))).measurable
    exact (hexp.mul (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      ((hcoord a).mul (hcoord b)).mul (hmeas_D a b))).sub (measurable_const.mul
        (Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
          measurable_const.mul (hmeas_D a b)))
  have hterm_eq : ∀ ω : R2, (D ω).PosSemidef → (D ω).trace = 1 → ∀ k : dualHexSubmodule,
      gTerm k ω =
        eigVal1 (D ω) *
          (⟪(k : R2) + ω, eigVec1 (D ω)⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2) -
            ⟪(k : R2) + 0, eigVec1 (D ω)⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + 0‖ ^ 2)) +
        eigVal2 (D ω) *
          (⟪(k : R2) + ω, eigVec2 (D ω)⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2) -
            ⟪(k : R2) + 0, eigVec2 (D ω)⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + 0‖ ^ 2)) :=
    fun ω hpsd htr k ↦ by
      dsimp only [gTerm]
      rw [sum_mul_posSemidef_trace_one hpsd htr ((k : R2) + ω),
        sum_mul_posSemidef_trace_one hpsd htr (k : R2), add_zero]; ring
  have hs_ev : ∀ (ω : R2) (c : ℝ) (v : R2), Summable fun k : dualHexSubmodule ↦ c *
      (⟪(k : R2) + ω, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2) -
        ⟪(k : R2) + 0, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + 0‖ ^ 2)) :=
    fun ω c v ↦ ((summable_psiDualSum_term hα v ω).sub (summable_psiDualSum_term hα v 0)).mul_left c
  have hsum_gTerm : ∀ ω : R2, (D ω).PosSemidef → (D ω).trace = 1 →
      Summable (fun k : dualHexSubmodule ↦ gTerm k ω) := fun ω hpsd htr ↦
    ((hs_ev ω _ _).add (hs_ev ω _ _)).congr fun k ↦ (hterm_eq ω hpsd htr k).symm
  have hae_eq : (fun ω : R2 ↦
      eigVal1 (D ω) * (psiDualSum α (eigVec1 (D ω)) ω - psiDualSum α (eigVec1 (D ω)) 0) +
      eigVal2 (D ω) * (psiDualSum α (eigVec2 (D ω)) ω - psiDualSum α (eigVec2 (D ω)) 0)) =ᵐ[
        Cs.traceMeasure] G := by
    filter_upwards [ae_posSemidef_and_trace_one_traceDeriv Cs] with ω ⟨hpsd, htr⟩
    have h1 : ∀ v : R2, psiDualSum α v ω - psiDualSum α v 0 = ∑' k : dualHexSubmodule,
        (⟪(k : R2) + ω, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + ω‖ ^ 2) -
          ⟪(k : R2) + 0, v⟫_ℝ ^ 2 * Real.exp (-(Real.pi / α) * ‖(k : R2) + 0‖ ^ 2)) := fun v ↦ by
      rw [psiDualSum_def, psiDualSum_def,
        ← Summable.tsum_sub (summable_psiDualSum_term hα v ω) (summable_psiDualSum_term hα v 0)]
    rw [h1, h1, ← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs_ev ω _ _) (hs_ev ω _ _)]
    exact tsum_congr fun k ↦ (hterm_eq ω hpsd htr k).symm
  have hmeas_G : AEStronglyMeasurable G Cs.traceMeasure := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ω ↦ ∑ i ∈ Finset.range n, gTerm (dualHexEquivNat i) ω)
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦
        hmeas_gTerm (dualHexEquivNat i)).aestronglyMeasurable) ?_
    filter_upwards [ae_posSemidef_and_trace_one_traceDeriv Cs] with ω ⟨hpsd, htr⟩
    dsimp only [G]; rw [← dualHexEquivNat.tsum_eq (fun k ↦ gTerm k ω)]
    exact ((dualHexEquivNat.summable_iff).mpr (hsum_gTerm ω hpsd htr)).hasSum.tendsto_sum_nat
  obtain ⟨B, _, hB⟩ := psiDualSum_le_const_of_mem_dualVoronoiCell hα
  have h0_mem : (0 : R2) ∈ dualVoronoiCell :=
    ZLattice.mem_voronoiCell_iff.mpr fun _ _ ↦ by simp
  refine Integrable.of_bound (hmeas_G.congr hae_eq.symm) (2 * B) ?_
  filter_upwards [ae_posSemidef_and_trace_one_traceDeriv Cs,
    ae_iff.mpr Cs.traceMeasure_compl_dualVoronoiCell] with ω ⟨hpsd, htr⟩ hω
  have hl1 : 0 ≤ eigVal1 (D ω) := eigVal1_nonneg _
  have hl2 : 0 ≤ eigVal2 (D ω) := eigVal2_nonneg_of_posSemidef_trace_one hpsd htr
  have hsum : eigVal1 (D ω) + eigVal2 (D ω) = 1 := eigVal1_add_eigVal2 _
  have hb : ∀ v : R2, ‖v‖ = 1 → |psiDualSum α v ω - psiDualSum α v 0| ≤ 2 * B := fun v hv ↦
    abs_le.mpr ⟨by linarith [hB v hv 0 h0_mem, psiDualSum_nonneg α v ω],
      by linarith [hB v hv ω hω, psiDualSum_nonneg α v 0]⟩
  have hb1 := hb _ (norm_eigVec1 (D ω)); have hb2 := hb _ (norm_eigVec2 (D ω))
  rw [Real.norm_eq_abs]
  calc |eigVal1 (D ω) * (psiDualSum α (eigVec1 (D ω)) ω - psiDualSum α (eigVec1 (D ω)) 0) +
          eigVal2 (D ω) * (psiDualSum α (eigVec2 (D ω)) ω - psiDualSum α (eigVec2 (D ω)) 0)|
      ≤ eigVal1 (D ω) * |psiDualSum α (eigVec1 (D ω)) ω - psiDualSum α (eigVec1 (D ω)) 0| +
        eigVal2 (D ω) * |psiDualSum α (eigVec2 (D ω)) ω - psiDualSum α (eigVec2 (D ω)) 0| := by
        simpa [abs_mul, abs_of_nonneg hl1, abs_of_nonneg hl2] using abs_add_le
          (eigVal1 (D ω) * (psiDualSum α (eigVec1 (D ω)) ω - psiDualSum α (eigVec1 (D ω)) 0))
          (eigVal2 (D ω) * (psiDualSum α (eigVec2 (D ω)) ω - psiDualSum α (eigVec2 (D ω)) 0))
    _ ≤ 2 * B := by nlinarith

/-- Step 4 (`MainLowLowerbound`): coercivity of `mainLow α N p` uniformly for `0 < α ≤ αL`. -/
theorem exists_mainLow_coercive (αL : ℝ) (hαL : 1 ≤ αL) :
    ∃ c > 0, ∀ α, 0 < α → α ≤ αL → ∀ {N : ℕ}, 0 < N →
      ∀ {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}, IsLatticePeriodic N p →
        c * Real.exp (-(Real.pi / α) * rStar ^ 2) * spectralSize N p ≤ mainLow α N p := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := psiDualSum_sub_zero_ge αL
  have hαL_pos : 0 < αL := by linarith
  refine ⟨4 * Real.pi ^ 2 * αL⁻¹ * c₀, by positivity [Real.pi_pos], fun α hα hα_le N hN p hp ↦ ?_⟩
  rw [mainLow_eq_integral_psiDualSum hα hN hp]
  set Cs := periodicSpectralMeasure N p
  set D := Cs.traceDeriv
  have hmono : ∫ ω, (c₀ * Real.exp (-(Real.pi / α) * rStar ^ 2) * ‖ω‖ ^ 2) ∂Cs.traceMeasure ≤
      ∫ ω, (eigVal1 (D ω) * (psiDualSum α (eigVec1 (D ω)) ω - psiDualSum α (eigVec1 (D ω)) 0) +
            eigVal2 (D ω) * (psiDualSum α (eigVec2 (D ω)) ω - psiDualSum α (eigVec2 (D ω)) 0))
        ∂Cs.traceMeasure := by
    refine integral_mono_ae ((integrable_norm_sq_traceMeasure Cs).const_mul _)
      (integrable_mainLow_integrand hα Cs) ?_
    filter_upwards [ae_posSemidef_and_trace_one_traceDeriv Cs,
      ae_iff.mpr Cs.traceMeasure_compl_dualVoronoiCell] with ω ⟨hpsd, htr⟩ hω
    have hsum : eigVal1 (D ω) + eigVal2 (D ω) = 1 := eigVal1_add_eigVal2 _
    have h1' := mul_le_mul_of_nonneg_left
      (hc₀ α hα hα_le (eigVec1 (D ω)) (norm_eigVec1 _) ω hω) (eigVal1_nonneg (D ω))
    have h2' := mul_le_mul_of_nonneg_left
      (hc₀ α hα hα_le (eigVec2 (D ω)) (norm_eigVec2 _) ω hω)
      (eigVal2_nonneg_of_posSemidef_trace_one hpsd htr)
    have heq : (eigVal1 (D ω) + eigVal2 (D ω)) *
        (c₀ * ‖ω‖ ^ 2 * Real.exp (-(Real.pi / α) * rStar ^ 2)) =
        c₀ * Real.exp (-(Real.pi / α) * rStar ^ 2) * ‖ω‖ ^ 2 := by rw [hsum]; ring
    linarith
  rw [integral_const_mul, ← spectralSize_def] at hmono
  have h4pi : 4 * Real.pi ^ 2 * αL⁻¹ ≤ 4 * Real.pi ^ 2 * α⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ hα hα_le) (by positivity)
  have h1 := mul_le_mul_of_nonneg_right h4pi
    (mul_nonneg (mul_nonneg hc₀_pos.le (Real.exp_pos (-(Real.pi / α) * rStar ^ 2)).le)
      (spectralSize_nonneg N p))
  have h2 := mul_le_mul_of_nonneg_left hmono
    (by positivity [Real.pi_pos] : 0 ≤ 4 * Real.pi ^ 2 * α⁻¹)
  linarith

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Reverse comparison between `spectralSize N p` and `firstShellSize N p` (used in Section 3.3):
`SM(p) ≤ (4 / (81 * r_*²)) * FS(p)`. -/
theorem spectralSize_le_firstShellSize {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p) :
    spectralSize N p ≤ (4 / (81 * rStar ^ 2)) * firstShellSize N p := by
  set Cs := periodicSpectralMeasure N p
  have hint_cos : ∀ (s : hexSubmodule) (μ : Measure R2) [IsFiniteMeasure μ],
      Integrable (fun ω : R2 ↦ Real.cos (2 * Real.pi * ⟪(s : R2), ω⟫_ℝ)) μ := fun s μ _ ↦
    integrable_of_measurable_bdd (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).measurable
      ⟨1, fun ω ↦ Real.abs_cos_le_one _⟩
  have hint_w : ∀ (s : hexSubmodule) (μ : Measure R2) [IsFiniteMeasure μ],
      Integrable (fun ω : R2 ↦ 1 - Real.cos (2 * Real.pi * ⟪(s : R2), ω⟫_ℝ)) μ := fun s μ _ ↦
    (integrable_const (1 : ℝ)).sub (hint_cos s μ)
  have hint_sw : ∀ s : hexSubmodule,
      Integrable (fun ω : R2 ↦ shellCosWeight (s : R2) ω) Cs.traceMeasure := fun s ↦
    ((hint_w s Cs.traceMeasure).const_mul 2).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [shellCosWeight_def, real_inner_comm])
  have hshell_eq : ∀ s : hexSubmodule,
      ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p s) = ∫ ω, shellCosWeight (s : R2) ω ∂Cs.traceMeasure :=
    fun s ↦ by
      have h2 : ∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p s) =
          2 * ∫ ω, (1 - Real.cos (2 * Real.pi * ⟪(s : R2), ω⟫_ℝ)) ∂Cs.traceMeasure := by
        rw [← trace_covMatrix_eq_integral, covMatrix_eq_two_sub_autocorr hN hp, Matrix.trace_smul,
          Matrix.trace_sub, smul_eq_mul]; congr 1
        simp only [Matrix.trace_fin_two,
          autocorrMatrix_eq_signedIntegral_periodicSpectralMeasure hN hp,
          PosSemidefMatrixMeasure.signedIntegral_diag, Submodule.coe_zero, inner_zero_left,
          mul_zero, Real.cos_zero]
        rw [PosSemidefMatrixMeasure.traceMeasure_def,
          integral_add_measure (hint_w s _) (hint_w s _),
          integral_sub (integrable_const 1) (hint_cos s _),
          integral_sub (integrable_const 1) (hint_cos s _)]; ring
      rw [h2, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [shellCosWeight_def, real_inner_comm])
  have hfs_ge : (81 / 2 : ℝ) * rStar ^ 2 * spectralSize N p ≤ firstShellSize N p := by
    rw [firstShellSize_def]; simp_rw [hshell_eq]
    rw [← integral_finset_sum_real _ fun s _ ↦ hint_sw s, spectralSize_def, ← integral_const_mul]
    refine integral_mono_ae ((integrable_norm_sq_traceMeasure Cs).const_mul _)
      (integrable_finset_sum_real _ fun s _ ↦ hint_sw s) ?_
    filter_upwards [ae_iff.mpr Cs.traceMeasure_compl_dualVoronoiCell] with ω hω
    have hsum_eq : ∑ s ∈ firstShellSubmodule, shellCosWeight (s : R2) ω =
        ∑ s' ∈ firstDualShell, shellCosWeight s' (planarRot90.symm ω) := by
      have h1 : ∑ s ∈ firstShellSubmodule, shellCosWeight (s : R2) ω =
          ∑ v ∈ firstHexShell, shellCosWeight v ω :=
        Finset.sum_bij (fun s _ ↦ (s : R2)) (fun _ hs ↦ mem_firstShellSubmodule_iff.mp hs)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦
            ⟨⟨v, (mem_firstHexShell_iff.mp hv).1⟩, mem_firstShellSubmodule_iff.mpr hv, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h1, firstDualShell_eq_image_planarRot90,
        Finset.sum_image (fun _ _ _ _ h ↦ planarRot90.injective h)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [shellCosWeight_def, shellCosWeight_def,
        show ⟪planarRot90.symm ω, planarRot90 v⟫_ℝ = -⟪ω, v⟫_ℝ by
          rw [real_inner_comm, inner_planarRot90_left, planarRot90.apply_symm_apply,
            real_inner_comm], mul_neg, Real.cos_neg]
    rw [hsum_eq]
    have hge := sum_firstDualShell_shellCosWeight_ge (mem_dualVoronoiCell_iff.mp hω)
    rwa [planarRot90.symm.norm_map] at hge
  have h81 : 0 < 81 * rStar ^ 2 := by positivity [rStar_pos]
  exact (show spectralSize N p ≤ (2 / (81 * rStar ^ 2)) * firstShellSize N p by
      rw [div_mul_eq_mul_div, le_div_iff₀ h81]; linarith).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) h81.le)
      (firstShellSize_nonneg N p))

end CoercivityAndReverseBound

/-! ### Part 2: Directional Derivatives and Taylor Bounds for `gaussianFn` -/

section GaussianTaylor

private lemma hasDerivAt_norm_sq_line (x u : R2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖x + s • u‖ ^ 2) (2 * ⟪x + t • u, u⟫_ℝ) t := by
  have hpoly : (fun s : ℝ ↦ ‖x + s • u‖ ^ 2) =
      fun s : ℝ ↦ (‖x‖ ^ 2 + 2 * ⟪x, u⟫_ℝ * s) + ‖u‖ ^ 2 * s ^ 2 := funext fun s ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
  rw [hpoly]
  have hd : HasDerivAt (fun s : ℝ ↦ (‖x‖ ^ 2 + 2 * ⟪x, u⟫_ℝ * s) + ‖u‖ ^ 2 * s ^ 2)
      ((2 * ⟪x, u⟫_ℝ * 1) + ‖u‖ ^ 2 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (((hasDerivAt_id t).const_mul (2 * ⟪x, u⟫_ℝ)).const_add (‖x‖ ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (‖u‖ ^ 2))
  convert hd using 1
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

private lemma hasDerivAt_inner_line (x u : R2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪x + s • u, u⟫_ℝ) (‖u‖ ^ 2) t := by
  rw [show (fun s : ℝ ↦ ⟪x + s • u, u⟫_ℝ) = fun s : ℝ ↦ ⟪x, u⟫_ℝ + ‖u‖ ^ 2 * s from
    funext fun s ↦ by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring]
  simpa using ((hasDerivAt_id t).const_mul (‖u‖ ^ 2)).const_add ⟪x, u⟫_ℝ

private lemma hasDerivAt_gaussianFn_line (α : ℝ) (x u : R2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ gaussianFn α (x + s • u))
      (-2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ * gaussianFn α (x + t • u)) t := by
  rw [show (fun s : ℝ ↦ gaussianFn α (x + s • u)) =
      fun s : ℝ ↦ Real.exp (-Real.pi * α * ‖x + s • u‖ ^ 2) from funext fun s ↦ gaussianFn_def α _]
  convert ((hasDerivAt_norm_sq_line x u t).const_mul (-Real.pi * α)).exp using 1
  rw [gaussianFn_def]; ring

private lemma hasDerivAt_gaussianFn_line_deriv1 (α : ℝ) (x u : R2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -2 * Real.pi * α * ⟪x + s • u, u⟫_ℝ * gaussianFn α (x + s • u))
      (2 * Real.pi * α * (2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
        gaussianFn α (x + t • u)) t := by
  convert ((hasDerivAt_inner_line x u t).const_mul (-2 * Real.pi * α)).mul
    (hasDerivAt_gaussianFn_line α x u t) using 1
  ring

private lemma hasDerivAt_gaussianFn_line_deriv2 (α : ℝ) (x u : R2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        2 * Real.pi * α * (2 * Real.pi * α * ⟪x + s • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
          gaussianFn α (x + s • u))
      (4 * Real.pi ^ 2 * α ^ 2 * ⟪x + t • u, u⟫_ℝ *
        (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2) *
          gaussianFn α (x + t • u)) t := by
  have hfac : HasDerivAt (fun s : ℝ ↦
      2 * Real.pi * α * (2 * Real.pi * α * ⟪x + s • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2))
      (2 * Real.pi * α * (2 * Real.pi * α * (2 * ⟪x + t • u, u⟫_ℝ * ‖u‖ ^ 2))) t := by
    convert ((((hasDerivAt_inner_line x u t).pow 2).const_mul (2 * Real.pi * α)).sub_const
      (‖u‖ ^ 2)).const_mul (2 * Real.pi * α) using 1
    ring
  convert hfac.mul (hasDerivAt_gaussianFn_line α x u t) using 1
  ring

private lemma continuous_gaussianFn_line (α : ℝ) (x u : R2) :
    Continuous fun t : ℝ ↦ gaussianFn α (x + t • u) := by
  rw [show (fun t : ℝ ↦ gaussianFn α (x + t • u)) =
      fun t : ℝ ↦ Real.exp (-Real.pi * α * ‖x + t • u‖ ^ 2) from funext fun t ↦ gaussianFn_def α _]
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.add (continuous_id.smul continuous_const)).norm.pow 2))

private lemma continuous_g2_line (α : ℝ) (x u : R2) :
    Continuous fun t : ℝ ↦ (1 - t) *
      (2 * Real.pi * α * (2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
        gaussianFn α (x + t • u)) := by
  have hl : Continuous fun t : ℝ ↦ x + t • u :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (continuous_const.sub continuous_id).mul ((continuous_const.mul
    ((continuous_const.mul ((hl.inner continuous_const).pow 2)).sub continuous_const)).mul
      (continuous_gaussianFn_line α x u))

private lemma continuous_g3_line (α : ℝ) (x u : R2) :
    Continuous fun t : ℝ ↦ ((1 - t) ^ 2 / 2) *
      (4 * Real.pi ^ 2 * α ^ 2 * ⟪x + t • u, u⟫_ℝ *
        (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2) *
          gaussianFn α (x + t • u)) := by
  have hl : Continuous fun t : ℝ ↦ x + t • u :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact (((continuous_const.sub continuous_id).pow 2).div_const 2).mul
    (((continuous_const.mul (hl.inner continuous_const)).mul
      (continuous_const.sub (continuous_const.mul ((hl.inner continuous_const).pow 2)))).mul
        (continuous_gaussianFn_line α x u))

private lemma gaussianFn_taylor2_integral (α : ℝ) (x u : R2) :
    gaussianFn α (x + u) - gaussianFn α x - (-2 * Real.pi * α * ⟪x, u⟫_ℝ * gaussianFn α x) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (2 * Real.pi * α * (2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
          gaussianFn α (x + t • u)) := by
  let F : ℝ → ℝ := fun s ↦ gaussianFn α (x + s • u) +
    (1 - s) * (-2 * Real.pi * α * ⟪x + s • u, u⟫_ℝ * gaussianFn α (x + s • u))
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) *
      (2 * Real.pi * α * (2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
        gaussianFn α (x + t • u))) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert (hasDerivAt_gaussianFn_line α x u t).add
      (h2.mul (hasDerivAt_gaussianFn_line_deriv1 α x u t)) using 1; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_g2_line α x u).intervalIntegrable 0 1)
  have hF1 : F 1 = gaussianFn α (x + u) := by simp [F]
  have hF0 : F 0 = gaussianFn α x + (-2 * Real.pi * α * ⟪x, u⟫_ℝ * gaussianFn α x) := by simp [F]
  linarith

private lemma gaussianFn_taylor3_integral (α : ℝ) (x u : R2) :
    gaussianFn α (x + u) - gaussianFn α x - (-2 * Real.pi * α * ⟪x, u⟫_ℝ * gaussianFn α x) -
      (1 / 2 : ℝ) * (∑ a : Fin 2, ∑ b : Fin 2, hessGaussianEntry α a b x * u a * u b) =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) *
        (4 * Real.pi ^ 2 * α ^ 2 * ⟪x + t • u, u⟫_ℝ *
          (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2) *
            gaussianFn α (x + t • u)) := by
  let F : ℝ → ℝ := fun s ↦ gaussianFn α (x + s • u) +
    (1 - s) * (-2 * Real.pi * α * ⟪x + s • u, u⟫_ℝ * gaussianFn α (x + s • u)) +
    ((1 - s) ^ 2 / 2) * (2 * Real.pi * α * (2 * Real.pi * α * ⟪x + s • u, u⟫_ℝ ^ 2 - ‖u‖ ^ 2) *
      gaussianFn α (x + s • u))
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (((1 - t) ^ 2 / 2) *
      (4 * Real.pi ^ 2 * α ^ 2 * ⟪x + t • u, u⟫_ℝ *
        (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2) *
          gaussianFn α (x + t • u))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2) (-(1 - t)) t := by
      convert (hlin.pow 2).div_const 2 using 1; ring
    convert ((hasDerivAt_gaussianFn_line α x u t).add
      (hlin.mul (hasDerivAt_gaussianFn_line_deriv1 α x u t))).add
        (hq.mul (hasDerivAt_gaussianFn_line_deriv2 α x u t)) using 1; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_g3_line α x u).intervalIntegrable 0 1)
  have hF1 : F 1 = gaussianFn α (x + u) := by simp [F]
  have hF0 : F 0 = gaussianFn α x + (-2 * Real.pi * α * ⟪x, u⟫_ℝ * gaussianFn α x) +
      (1 / 2 : ℝ) * (∑ a : Fin 2, ∑ b : Fin 2, hessGaussianEntry α a b x * u a * u b) := by
    simp only [F, zero_smul, add_zero, sub_zero, one_mul, one_pow, sum_hessGaussianEntry_mul]
  linarith

/-- Step 1 third-order Taylor remainder bound for `gaussianFn α`:
`|G_α(x + u) - G_α(x) - ∇G_α(x)·u - (1/2) ∇²G_α(x)(u, u)| ≤ 7 π² α^(3/2) ‖u‖³`. -/
theorem gaussianFn_taylor3_abs_le {α : ℝ} (hα : 0 < α) (x u : EuclideanSpace ℝ (Fin 2)) :
    |gaussianFn α (x + u) - gaussianFn α x -
      (-2 * Real.pi * α * ⟪x, u⟫_ℝ * gaussianFn α x) -
      (1 / 2 : ℝ) * (∑ a : Fin 2, ∑ b : Fin 2, hessGaussianEntry α a b x * u a * u b)| ≤
      7 * Real.pi ^ 2 * α ^ (3 / 2 : ℝ) * ‖u‖ ^ 3 := by
  rw [gaussianFn_taylor3_integral α x u]
  have hrpow : α ^ (3 / 2 : ℝ) = α * Real.sqrt α := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hα, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hderiv3_le : ∀ w : R2,
      |4 * Real.pi ^ 2 * α ^ 2 * ⟪w, u⟫_ℝ *
        (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪w, u⟫_ℝ ^ 2) * gaussianFn α w| ≤
        40 * Real.pi ^ 2 * (α * Real.sqrt α) * ‖u‖ ^ 3 := fun w ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hpa_pos : 0 < Real.pi * α := mul_pos Real.pi_pos hα
      set y : ℝ := Real.sqrt (Real.pi * α) * |⟪w, u⟫_ℝ| / ‖u‖
      have hy0 : 0 ≤ y := by positivity
      have hy_sq : y ^ 2 = Real.pi * α * ⟪w, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
        dsimp only [y]; rw [div_pow, mul_pow, Real.sq_sqrt hpa_pos.le, sq_abs]
      have hy_le : y ^ 2 ≤ Real.pi * α * ‖w‖ ^ 2 := by
        rw [hy_sq, div_le_iff₀ (sq_pos_of_pos hu_pos)]
        have hcs : ⟪w, u⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w u) 2
        nlinarith
      have hexp_le : gaussianFn α w ≤ Real.exp (-y ^ 2) := by
        rw [gaussianFn_def]; exact Real.exp_le_exp.mpr (by linarith)
      have hpoly_mul : (3 * y + 2 * y ^ 3) * Real.exp (-y ^ 2) ≤ 10 := by
        have hcub := cubic_taylor_le_exp (y ^ 2)
        have h := mul_le_mul_of_nonneg_right (show 3 * y + 2 * y ^ 3 ≤ 10 * Real.exp (y ^ 2) by
          nlinarith [sq_nonneg (y - 1), sq_nonneg (y ^ 2 - 1), sq_nonneg (y ^ 3), pow_nonneg hy0 3])
          (Real.exp_pos (-y ^ 2)).le
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h
      have hinner_abs : |⟪w, u⟫_ℝ| = y * ‖u‖ / Real.sqrt (Real.pi * α) := by
        dsimp only [y]; field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hpa_pos).ne']
      have habs_fac : |3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪w, u⟫_ℝ ^ 2| ≤
          (3 + 2 * y ^ 2) * ‖u‖ ^ 2 := by
        have hsq : Real.pi * α * ⟪w, u⟫_ℝ ^ 2 = y ^ 2 * ‖u‖ ^ 2 := by
          rw [hy_sq]; field_simp [hu_pos.ne']
        rw [show 2 * Real.pi * α * ⟪w, u⟫_ℝ ^ 2 = 2 * (Real.pi * α * ⟪w, u⟫_ℝ ^ 2) by ring, hsq]
        have htri := abs_sub (3 * ‖u‖ ^ 2) (2 * (y ^ 2 * ‖u‖ ^ 2))
        rw [abs_of_nonneg (by positivity : 0 ≤ 3 * ‖u‖ ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 2 * (y ^ 2 * ‖u‖ ^ 2))] at htri; linarith
      have hpi_le : Real.sqrt Real.pi ≤ Real.pi := by
        have h1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi]
      have hg_pos : 0 ≤ gaussianFn α w := by rw [gaussianFn_def]; positivity
      have hprod_eq : 4 * Real.pi ^ 2 * α ^ 2 * (y * ‖u‖ / Real.sqrt (Real.pi * α)) *
          ((3 + 2 * y ^ 2) * ‖u‖ ^ 2) =
          4 * (Real.pi * Real.sqrt Real.pi) * (α * Real.sqrt α) *
            ‖u‖ ^ 3 * (3 * y + 2 * y ^ 3) := by
        rw [Real.sqrt_mul Real.pi_pos.le α]
        have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hsa : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        field_simp [hsp, hsa]; rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hα.le]; ring
      calc |4 * Real.pi ^ 2 * α ^ 2 * ⟪w, u⟫_ℝ *
              (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪w, u⟫_ℝ ^ 2) * gaussianFn α w|
          = (4 * Real.pi ^ 2 * α ^ 2 * |⟪w, u⟫_ℝ|) *
              |3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪w, u⟫_ℝ ^ 2| * gaussianFn α w := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hg_pos,
              abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * α ^ 2)]
        _ ≤ (4 * Real.pi ^ 2 * α ^ 2 * (y * ‖u‖ / Real.sqrt (Real.pi * α))) *
              ((3 + 2 * y ^ 2) * ‖u‖ ^ 2) * Real.exp (-y ^ 2) := by
            rw [← hinner_abs]
            exact mul_le_mul (mul_le_mul_of_nonneg_left habs_fac (by positivity))
              hexp_le hg_pos (by positivity)
        _ = 4 * (Real.pi * Real.sqrt Real.pi) * (α * Real.sqrt α) * ‖u‖ ^ 3 *
              ((3 * y + 2 * y ^ 3) * Real.exp (-y ^ 2)) := by rw [hprod_eq]; ring
        _ ≤ 4 * (Real.pi * Real.sqrt Real.pi) * (α * Real.sqrt α) * ‖u‖ ^ 3 * 10 :=
            mul_le_mul_of_nonneg_left hpoly_mul (by positivity [Real.pi_pos])
        _ ≤ 40 * Real.pi ^ 2 * (α * Real.sqrt α) * ‖u‖ ^ 3 := by
            have hpi_sq : Real.pi * Real.sqrt Real.pi ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos]
            nlinarith [show (0 : ℝ) ≤ 40 * (α * Real.sqrt α) * ‖u‖ ^ 3 by positivity]
  let M : ℝ := 40 * Real.pi ^ 2 * (α * Real.sqrt α) * ‖u‖ ^ 3
  have hcont_w : Continuous fun t : ℝ ↦ ((1 - t) ^ 2 / 2) * M :=
    (((continuous_const.sub continuous_id).pow 2).div_const 2).mul continuous_const
  have hint_weight : ∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) * M = M / 6 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 6 * M) (((1 - t) ^ 2 / 2) * M) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert (((hlin.pow 3).neg).div_const 6).mul_const M using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_w.intervalIntegrable 0 1)]; ring
  have habs_int : |∫ t in (0 : ℝ)..1, ((1 - t) ^ 2 / 2) *
        (4 * Real.pi ^ 2 * α ^ 2 * ⟪x + t • u, u⟫_ℝ *
          (3 * ‖u‖ ^ 2 - 2 * Real.pi * α * ⟪x + t • u, u⟫_ℝ ^ 2) *
            gaussianFn α (x + t • u))| ≤ M / 6 := by
    rw [← hint_weight]
    refine (intervalIntegral.abs_integral_le_integral_abs (a := (0 : ℝ)) (b := 1) (μ := volume)
      (by norm_num)).trans (intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_g3_line α x u).abs.intervalIntegrable 0 1) (hcont_w.intervalIntegrable 0 1)
      fun t _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]
    exact mul_le_mul_of_nonneg_left (hderiv3_le (x + t • u)) (by positivity)
  rw [hrpow]
  have hnn : 0 ≤ Real.pi ^ 2 * (α * Real.sqrt α) * ‖u‖ ^ 3 := by positivity
  exact habs_int.trans (by dsimp only [M]; linarith)

end GaussianTaylor

/-! ### Part 3: High-Layer Lower Bound (Claim 3.7 `claim:highLayers`) -/

section HighLayers

private lemma gaussianFn_diff_lb_of_norm_le {α : ℝ} (hα : 0 < α) {x u : R2}
    (hu : ‖u‖ ≤ ‖x‖ / 10) :
    -Real.pi * α * ‖u‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖x‖ ^ 2) ≤
      gaussianFn α (x + u) - gaussianFn α x - (-2 * Real.pi * α * ⟪x, u⟫_ℝ * gaussianFn α x) := by
  rw [gaussianFn_taylor2_integral α x u]
  set C := -2 * Real.pi * α * ‖u‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖x‖ ^ 2)
  have hcont_c : Continuous fun t : ℝ ↦ (1 - t) * C :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hint_c : ∫ t in (0 : ℝ)..1, (1 - t) * C = C / 2 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ 2 / 2) * C) ((1 - t) * C) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert (((hlin.pow 2).div_const 2).neg).mul_const C using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_c.intervalIntegrable 0 1)]; ring
  rw [show -Real.pi * α * ‖u‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖x‖ ^ 2) = C / 2 by
    dsimp only [C]; ring, ← hint_c]
  refine intervalIntegral.integral_mono_on (by norm_num) (hcont_c.intervalIntegrable 0 1)
    ((continuous_g2_line α x u).intervalIntegrable 0 1) fun t ht ↦
    mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
  have hnorm_lo : (9 / 10 : ℝ) * ‖x‖ ≤ ‖x + t • u‖ := by
    have htri : ‖x‖ ≤ ‖x + t • u‖ + ‖t • u‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (x + t • u) (t • u)
    have htu : ‖t • u‖ ≤ ‖x‖ / 10 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]
    linarith
  have hnorm_sq : (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ‖x + t • u‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ (9 / 10 : ℝ) * ‖x‖) hnorm_lo 2
    nlinarith [sq_nonneg ‖x‖]
  have hexp_le : gaussianFn α (x + t • u) ≤ Real.exp (-(Real.pi * α / 2) * ‖x‖ ^ 2) := by
    rw [gaussianFn_def]; exact Real.exp_le_exp.mpr (by nlinarith [mul_pos Real.pi_pos hα])
  have hg_pos : 0 ≤ gaussianFn α (x + t • u) := by rw [gaussianFn_def]; positivity
  have hpos_term : 0 ≤ 4 * Real.pi ^ 2 * α ^ 2 * ⟪x + t • u, u⟫_ℝ ^ 2 *
      gaussianFn α (x + t • u) := by positivity
  have hfac : 0 ≤ 2 * Real.pi * α * ‖u‖ ^ 2 := by positivity [Real.pi_pos]
  dsimp only [C]; nlinarith

/-- First-order gradient term integrates to zero against the centered measure `Q_x`. -/
theorem integral_grad_relDispMeasure_eq_zero (α : ℝ) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp : IsLatticePeriodic N p)
    (x : hexSubmodule) :
    ∫ u, (-2 * Real.pi * α * ⟪(x : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ *
      gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x) = 0 := by
  rw [show (fun u : R2 ↦ -2 * Real.pi * α * ⟪(x : R2), u⟫_ℝ * gaussianFn α (x : R2)) =
      fun u : R2 ↦ (-2 * Real.pi * α * gaussianFn α (x : R2)) * ⟪(x : R2), u⟫_ℝ from
    funext fun _ ↦ by ring, integral_const_mul, integral_relDispMeasure, smul_eq_mul,
    ← inner_sum, sum_periodFundDomain_sub_eq_zero hN hp x, inner_zero_right, mul_zero, mul_zero]

/-- Summability of `‖x‖² exp (-c ‖x‖²)` over `hexSubmodule` for `c > 0`. -/
theorem summable_norm_sq_exp_hexSubmodule {c : ℝ} (hc : 0 < c) :
    Summable fun x : hexSubmodule ↦
      ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        Real.exp (-c * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2) := by
  have hs := ZLattice.summable_exp_neg_mul_norm_add_sq (L := hexSubmodule)
    (c := c / 2) (by positivity) (0 : R2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (hs.mul_left (2 / c))
  have hexp : (c / 2) * ‖(x : R2)‖ ^ 2 ≤ Real.exp ((c / 2) * ‖(x : R2)‖ ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * ‖(x : R2)‖ ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-c * ‖(x : R2)‖ ^ 2)).le
  rw [← Real.exp_add, show -c * ‖(x : R2)‖ ^ 2 + (c / 2) * ‖(x : R2)‖ ^ 2 =
    -(c / 2) * ‖(x : R2)‖ ^ 2 by ring] at hmul
  simpa [zero_add] using show ‖(x : R2)‖ ^ 2 * Real.exp (-c * ‖(x : R2)‖ ^ 2) ≤
    (2 / c) * Real.exp (-(c / 2) * ‖(x : R2)‖ ^ 2) by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

/-- Summability of perturbed and unperturbed Gaussian lattice terms for `‖p‖ ≤ r_* / 20`. -/
theorem summable_relDispMeasure_gaussianPot {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    Summable (fun x : {x : hexSubmodule // x ≠ 0} ↦
      ∫ u, gaussianPot α ‖(x.1 : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x.1)) ∧
    Summable (fun x : {x : hexSubmodule // x ≠ 0} ↦
      gaussianPot α ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖) := by
  have hM : rStar / 20 < rStar / 2 := by linarith [rStar_pos]
  have hc_pos : 0 < 1 - 2 * (rStar / 20) / rStar := by
    rw [sub_pos, div_lt_one rStar_pos]; linarith [rStar_pos]
  refine ⟨summable_integral_relDispMeasure_of_periodic hN hM hp
    (fun r _ ↦ by rw [gaussianPot_def]; positivity)
    (fun r₁ hr₁ r₂ hr₂ hle ↦ by
      rw [gaussianPot_def, gaussianPot_def]
      exact Real.exp_le_exp.mpr (by
        have := sq_le_sq' (by linarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂]) hle
        nlinarith [mul_pos Real.pi_pos hα]))
    ((summable_gaussianPot_hexSubmodule hα hc_pos).subtype _),
    ((summable_gaussianPot_hexSubmodule hα one_pos).subtype _).congr fun _ ↦ by simp⟩

/-- Expresses `∫ Φ_α(‖x + u‖) dQ_x - Φ_α(‖x‖)` as `∫ (G_α(x + u) - G_α(x)) dQ_x`. -/
theorem integral_gaussianFn_diff_eq_sub {α : ℝ} {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (x : hexSubmodule) :
    (∫ u, gaussianPot α ‖(x : EuclideanSpace ℝ (Fin 2)) + u‖ ∂(relDispMeasure N p x)) -
        gaussianPot α ‖(x : EuclideanSpace ℝ (Fin 2))‖ =
      ∫ u, (gaussianFn α ((x : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x) := by
  rw [integral_relDispMeasure, integral_relDispMeasure, smul_eq_mul, smul_eq_mul]
  simp only [gaussianFn_eq_gaussianPot]
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_periodFundDomain, nsmul_eq_mul, mul_sub]
  have hNne : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hNne]; push_cast; ring

/-- Summability of `x ↦ ∫ (G_α(x + u) - G_α(x)) dQ_x` over `hexSubmodule`. -/
theorem summable_integral_gaussianFn_diff_hexSubmodule {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 0 < N) {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) :
    Summable fun x : hexSubmodule ↦
      ∫ u, (gaussianFn α ((x : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x) := by
  obtain ⟨hs1, hs2⟩ := summable_relDispMeasure_gaussianPot hα hN hp
  let f : hexSubmodule → ℝ := fun x ↦
    ∫ u, (gaussianFn α ((x : R2) + u) - gaussianFn α (x : R2)) ∂(relDispMeasure N p x)
  have hf0 : f 0 = 0 := by dsimp only [f]; rw [relDispMeasure_zero hN p, integral_dirac]; simp
  change Summable f
  rw [show f = Set.indicator {x : hexSubmodule | x ≠ 0} f from funext fun x ↦ by
    by_cases hx : x = 0 <;> simp [hx, hf0], ← summable_subtype_iff_indicator]
  exact (hs1.sub hs2).congr fun x ↦ integral_gaussianFn_diff_eq_sub hN x.1

/-- Claim 3.8 (`claim:highLayers`, `eq:LBHighLayers`): rough lower bound on the high-layer
contribution `∑'_{‖x‖ > R} ∫ (G_α(x + u) - G_α(x)) dQ_x(u)`. -/
theorem highLayers_lb {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 0 < N)
    {p : hexSubmodule → EuclideanSpace ℝ (Fin 2)} (hp_per : IsLatticePeriodic N p)
    (hp : ∀ x : hexSubmodule, ‖p x‖ ≤ rStar / 20) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun x : {x : hexSubmodule // R < ‖(x : EuclideanSpace ℝ (Fin 2))‖} ↦
      ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        Real.exp (-(Real.pi * α / 2) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)) ∧
    Summable (fun x : {x : hexSubmodule // R < ‖(x : EuclideanSpace ℝ (Fin 2))‖} ↦
      ∫ u, (gaussianFn α ((x.1 : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x.1 : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x.1)) ∧
    -(8 * Real.pi ^ 3 * α *
      (∑' x : {x : hexSubmodule // R < ‖(x : EuclideanSpace ℝ (Fin 2))‖},
        ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
          Real.exp (-(Real.pi * α / 2) * ‖(x.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2)) *
      spectralSize N p) ≤
    ∑' x : {x : hexSubmodule // R < ‖(x : EuclideanSpace ℝ (Fin 2))‖},
      ∫ u, (gaussianFn α ((x.1 : EuclideanSpace ℝ (Fin 2)) + u) -
        gaussianFn α (x.1 : EuclideanSpace ℝ (Fin 2))) ∂(relDispMeasure N p x.1) := by
  have hs_w : Summable fun x : {x : hexSubmodule // R < ‖(x : R2)‖} ↦
      ‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) :=
    (summable_norm_sq_exp_hexSubmodule (by positivity [Real.pi_pos])).subtype _
  have hs_int : Summable fun x : {x : hexSubmodule // R < ‖(x : R2)‖} ↦
      ∫ u, (gaussianFn α ((x.1 : R2) + u) - gaussianFn α (x.1 : R2))
        ∂(relDispMeasure N p x.1) :=
    (summable_integral_gaussianFn_diff_hexSubmodule hα hN hp).subtype _
  refine ⟨hs_w, hs_int, ?_⟩
  rw [show -(8 * Real.pi ^ 3 * α *
        (∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
          ‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) *
        spectralSize N p) =
      ∑' x : {x : hexSubmodule // R < ‖(x : R2)‖},
        (-(8 * Real.pi ^ 3 * α * spectralSize N p)) *
          (‖(x.1 : R2)‖ ^ 2 * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) by
    rw [tsum_mul_left]; ring]
  refine Summable.tsum_le_tsum (fun x ↦ ?_) (hs_w.mul_left _) hs_int
  have hx0 : (x.1 : R2) ≠ 0 := fun h0 ↦ by have := x.2; rw [h0, norm_zero] at this; linarith
  have hxr : rStar ≤ ‖(x.1 : R2)‖ := rStar_le_norm_of_mem_hexSubmodule x.1.2 hx0
  have hpoint : ∀ x' : hexSubmodule,
      -Real.pi * α * ‖p (x' + x.1) - p x'‖ ^ 2 *
        Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) ≤
      gaussianFn α ((x.1 : R2) + (p (x' + x.1) - p x')) - gaussianFn α (x.1 : R2) -
        (-2 * Real.pi * α * ⟪(x.1 : R2), p (x' + x.1) - p x'⟫_ℝ * gaussianFn α (x.1 : R2)) :=
    fun x' ↦ gaussianFn_diff_lb_of_norm_le hα
      ((norm_sub_le _ _).trans (by linarith [hp (x' + x.1), hp x']))
  have havg : -Real.pi * α * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) *
      (∫ u, ‖u‖ ^ 2 ∂(relDispMeasure N p x.1)) ≤
      ∫ u, (gaussianFn α ((x.1 : R2) + u) - gaussianFn α (x.1 : R2))
        ∂(relDispMeasure N p x.1) := by
    rw [← sub_zero (∫ u, (gaussianFn α ((x.1 : R2) + u) - gaussianFn α (x.1 : R2))
      ∂(relDispMeasure N p x.1)), ← integral_grad_relDispMeasure_eq_zero α hN hp_per x.1,
      integral_relDispMeasure, integral_relDispMeasure, integral_relDispMeasure,
      smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show -Real.pi * α * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) *
          (((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N, ‖p (x' + x.1) - p x'‖ ^ 2) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ x' ∈ periodFundDomain N,
          (-Real.pi * α * ‖p (x' + x.1) - p x'‖ ^ 2 *
            Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2)) by
        rw [← mul_assoc, mul_comm (-Real.pi * α * Real.exp _), mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← mul_sub, ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x' _ ↦ hpoint x') (by positivity)
  have hsm := integral_norm_sq_relDispMeasure_le_spectralSize hN hp_per x.1
  have hfac : 0 ≤ Real.pi * α * Real.exp (-(Real.pi * α / 2) * ‖(x.1 : R2)‖ ^ 2) := by
    positivity [Real.pi_pos]
  nlinarith

end HighLayers

end Papers.arxiv_2511_03353
