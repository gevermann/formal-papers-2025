module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, T. Kucherenko, A. Quas,
   "Freezing Phase Transitions for Lattice Systems and Higher-Dimensional Subshifts",
   arXiv:2504.20881, https://arxiv.org/abs/2504.20881v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20881.NoGoTheoremB

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# No Freezing Phase Transitions for Summable Interactions (Theorem B')

This module formalizes Theorem B' (`thm:full_support_Gibbs`, Section 2.1 and Section 4.2) of
Chazottes--Kucherenko--Quas (`arXiv:2504.20881`): no shift-invariant interaction `Φ ∈ 𝒮`
(satisfying `∑_{Λ ∋ 0} ‖Φ_Λ‖_∞ < ∞`) can exhibit a freezing phase transition.

The proof is completely self-contained under standard Lean axioms and parallels the
ergodic-theoretic proof of Theorem B in `NoGo.lean` and `NoGoTheoremB.lean`:
1. Every equilibrium state `μ ∈ ES(φ)` for `φ = potentialOfInteraction Φ` (`Φ ∈ 𝒮`) has full
   support (`hasFullSupport_of_mem_zdEquilibriumStates_of_isInSpaceS`), proved via the Bernoulli
   thinning and box-editing entropy lower bound `zdMeasureEntropy_edit_ge` coupled with an energy
   perturbation estimate in terms of `normS Φ`.
2. When `∫ φ` is not constant across shift-invariant measures, some finite box cylinder is null
   for every maximizing measure `η ∈ MM(φ)`
   (`exists_boxCylinder_null_on_zdMaximizingMeasures_of_isInSpaceS`), proved by decomposing the
   Birkhoff-sum difference over `Λ ∋ 0` into a finite-range core and a small tail and applying
   `boxCylinder_null_on_zdMaximizingMeasures_of_gain`.
3. Combining (1), (2), and `not_hasFreezingPhaseTransition_of_const_integral` yields Theorem B'
   (`thm_full_support_Gibbs`).

## Main declarations

* `hasFullSupport_of_mem_zdEquilibriumStates_of_isInSpaceS`: every equilibrium state of an
  interaction in `𝒮` has full support.
* `exists_boxCylinder_null_on_zdMaximizingMeasures_of_isInSpaceS`: for a non-constant-integral
  interaction in `𝒮`, some box cylinder has measure zero under every maximizing measure.
* `thm_full_support_Gibbs`: Theorem B' — no interaction `Φ ∈ 𝒮` has a freezing phase transition.

## Source correspondence

* Theorem B' (`thm:full_support_Gibbs`) in Section 2.1 and Section 4.2 of `arXiv:2504.20881`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift Dynamics
open scoped Topology ENNReal BigOperators

namespace Papers.arxiv_2504_20881

/-! ### Part 1: Full Support of Equilibrium States for Interactions in `𝒮` -/

section FullSupportSpaceS

variable {A : Type*} {d : ℕ}

private lemma summable_eval_div_card [Finite A] {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (x : (Fin d → ℤ) → A) :
    Summable fun Λ : ZeroFinset d ↦ (Λ.1.card : ℝ)⁻¹ * Φ.eval Λ.1 x := by
  refine Summable.of_norm_bounded
    ((isInSpaceB_def Φ).mp (isInSpaceB_of_isInSpaceS hΦ)) fun Λ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_eval_le_interactionSupNorm Φ Λ.1 x)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma abs_integral_edit_sub_le_of_isInSpaceS [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {n : ℕ} {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (μ : Measure ((Fin d → ℤ) → A)) [IsProbabilityMeasure μ]
    (W : ergBox d n → A) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    |∫ x, potentialOfInteraction Φ x ∂((μ.prod (zdBernMeasure d δ)).map (editConfig W)) -
        ∫ x, potentialOfInteraction Φ x ∂μ| ≤
      2 * (n ^ d : ℝ) * normS Φ * δ := by
  have hΦS : Summable fun Λ : ZeroFinset d ↦ interactionSupNorm Φ Λ.1 :=
    (isInSpaceS_def Φ).mp hΦ
  have hΦB : Summable fun Λ : ZeroFinset d ↦ (Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1 :=
    (isInSpaceB_def Φ).mp (isInSpaceB_of_isInSpaceS hΦ)
  have := isProbabilityMeasure_zdBernMeasure (d := d) h0 h1
  set ν₀ := zdBernMeasure d δ
  set ρ := μ.prod ν₀
  have hφ : Continuous (potentialOfInteraction Φ) :=
    continuous_potentialOfInteraction (isInSpaceB_of_isInSpaceS hΦ)
  let Mφ : ℝ := ‖BoundedContinuousFunction.mkOfCompact ⟨potentialOfInteraction Φ, hφ⟩‖
  have hφ_bdd : ∀ x, |potentialOfInteraction Φ x| ≤ Mφ := fun x ↦ by
    simpa [Mφ, Real.norm_eq_abs] using
      BoundedContinuousFunction.norm_coe_le_norm
        (BoundedContinuousFunction.mkOfCompact ⟨potentialOfInteraction Φ, hφ⟩) x
  have hint_Z : Integrable (fun p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool) ↦
      potentialOfInteraction Φ (editConfig W p)) ρ :=
    Integrable.of_bound (hφ.measurable.comp (measurable_editConfig W)).aestronglyMeasurable Mφ
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd _)
  have hint_X : Integrable (fun p : ((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool) ↦
      potentialOfInteraction Φ p.1) ρ :=
    Integrable.of_bound (hφ.measurable.comp measurable_fst).aestronglyMeasurable Mφ
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd _)
  let f : ZeroFinset d → (((Fin d → ℤ) → A) × ((Fin d → ℤ) → Bool)) → ℝ :=
    fun Λ p ↦ (Λ.1.card : ℝ)⁻¹ * (Φ.eval Λ.1 (editConfig W p) - Φ.eval Λ.1 p.1)
  have hf_meas : ∀ Λ, AEStronglyMeasurable (f Λ) ρ := fun Λ ↦
    ((((continuous_eval_interaction Φ Λ.1).measurable.comp (measurable_editConfig W)).sub
      ((continuous_eval_interaction Φ Λ.1).measurable.comp measurable_fst)).const_mul
      _).aestronglyMeasurable
  have hf_bdd : ∀ Λ p, |f Λ p| ≤ 2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1) := fun Λ p ↦ by
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    have hdiff : |Φ.eval Λ.1 (editConfig W p) - Φ.eval Λ.1 p.1| ≤ 2 * interactionSupNorm Φ Λ.1 := by
      calc |Φ.eval Λ.1 (editConfig W p) - Φ.eval Λ.1 p.1|
          ≤ |Φ.eval Λ.1 (editConfig W p)| + |Φ.eval Λ.1 p.1| := abs_sub _ _
        _ ≤ interactionSupNorm Φ Λ.1 + interactionSupNorm Φ Λ.1 :=
            add_le_add (abs_eval_le_interactionSupNorm Φ Λ.1 _)
              (abs_eval_le_interactionSupNorm Φ Λ.1 _)
        _ = 2 * interactionSupNorm Φ Λ.1 := by ring
    have hinv : 0 ≤ (Λ.1.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    nlinarith
  have hf_int : ∀ Λ, Integrable (f Λ) ρ := fun Λ ↦
    Integrable.of_bound (hf_meas Λ) (2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1))
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hf_bdd Λ p)
  have hf_tsum : ∀ p, potentialOfInteraction Φ (editConfig W p) - potentialOfInteraction Φ p.1 =
      ∑' Λ : ZeroFinset d, f Λ p := fun p ↦ by
    rw [potentialOfInteraction_def, potentialOfInteraction_def,
      ← (summable_eval_div_card hΦ (editConfig W p)).tsum_sub (summable_eval_div_card hΦ p.1)]
    congr 1; ext Λ; dsimp only [f]; ring
  have hlint_ne_top : (∑' Λ : ZeroFinset d, ∫⁻ p, ‖f Λ p‖ₑ ∂ρ) ≠ ∞ := by
    have hle : ∀ Λ : ZeroFinset d, ∫⁻ p, ‖f Λ p‖ₑ ∂ρ ≤
        ENNReal.ofReal (2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1)) := fun Λ ↦ by
      calc ∫⁻ p, ‖f Λ p‖ₑ ∂ρ
          ≤ ∫⁻ _p, ENNReal.ofReal (2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1)) ∂ρ :=
            lintegral_mono fun p ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal (hf_bdd Λ p)
        _ = ENNReal.ofReal (2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1)) := by
            simp [MeasureTheory.lintegral_const]
    have hsum_fin : (∑' Λ : ZeroFinset d,
        ENNReal.ofReal (2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1))) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun Λ : ZeroFinset d ↦ mul_nonneg (by norm_num)
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (interactionSupNorm_nonneg Φ Λ.1)))
        (hΦB.mul_left 2)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hsum_fin (tsum_le_tsum hle)
  have hswap : ∫ x, potentialOfInteraction Φ x ∂(ρ.map (editConfig W)) -
        ∫ x, potentialOfInteraction Φ x ∂μ =
      ∑' Λ : ZeroFinset d, ∫ p, f Λ p ∂ρ := by
    rw [integral_map (measurable_editConfig W).aemeasurable hφ.measurable.aestronglyMeasurable,
      show ∫ x, potentialOfInteraction Φ x ∂μ = ∫ p, potentialOfInteraction Φ p.1 ∂ρ by
        rw [← integral_map measurable_fst.aemeasurable hφ.measurable.aestronglyMeasurable,
          MeasureTheory.measurePreserving_fst.map_eq],
      ← integral_sub hint_Z hint_X]
    simp_rw [hf_tsum]
    exact MeasureTheory.integral_tsum hf_meas hlint_ne_top
  have hterm : ∀ Λ : ZeroFinset d, |∫ p, f Λ p ∂ρ| ≤
      2 * (n ^ d : ℝ) * δ * interactionSupNorm Φ Λ.1 := fun Λ ↦ by
    classical
    let SΛ : Finset (Fin d → ℤ) := Λ.1.biUnion fun v ↦ (ergBox d n).image fun j ↦ v - j
    have hSΛ_card : SΛ.card ≤ Λ.1.card * n ^ d := by
      calc SΛ.card
          ≤ ∑ v ∈ Λ.1, ((ergBox d n).image fun j ↦ v - j).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Λ.1, (ergBox d n).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = Λ.1.card * n ^ d := by rw [Finset.sum_const, smul_eq_mul, card_ergBox]
    let EΛ : Set ((Fin d → ℤ) → Bool) := {y | ∃ u ∈ SΛ, y u = true}
    have hEΛ_meas : MeasurableSet EΛ := by
      rw [show EΛ = ⋃ u ∈ SΛ, (fun y : (Fin d → ℤ) → Bool ↦ y u) ⁻¹' {true} by ext y; simp [EΛ]]
      exact Finset.measurableSet_biUnion _ fun u _ ↦ (measurable_pi_apply u) .of_discrete
    let cΛ : ℝ := 2 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1)
    have hcΛ_nn : 0 ≤ cΛ :=
      mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (interactionSupNorm_nonneg Φ Λ.1))
    have hpt : ∀ p, |f Λ p| ≤ (Set.univ ×ˢ EΛ).indicator (fun _ ↦ cΛ) p := fun ⟨x, y⟩ ↦ by
      by_cases hy : y ∈ EΛ
      · rw [Set.indicator_of_mem (Set.mk_mem_prod trivial hy)]
        exact hf_bdd Λ (x, y)
      · rw [Set.indicator_of_notMem (by simp [hy])]
        have heq_on : ∀ v ∈ Λ.1, editConfig W (x, y) v = x v := fun v hv ↦
          editConfig_eq_orig fun j ↦ Bool.eq_false_iff.mpr fun ht ↦
            hy ⟨v - j.1, Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ j.2⟩,
              (thinBool_eq_true_iff.mp ht).1⟩
        have heval : Φ.eval Λ.1 (editConfig W (x, y)) = Φ.eval Λ.1 x :=
          Φ.depends_on Λ.1 _ _ heq_on
        simp [f, heval]
    have hEΛ_real : ν₀.real EΛ ≤ (Λ.1.card : ℝ) * (n ^ d : ℝ) * δ := by
      have hm := zdBernMeasure_exists_true_le (d := d) h0 h1 SΛ
      have hr := ENNReal.toReal_mono (by finiteness) hm
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal h0] at hr
      have hcast : (SΛ.card : ℝ) ≤ (Λ.1.card : ℝ) * (n ^ d : ℝ) := by exact_mod_cast hSΛ_card
      exact hr.trans (mul_le_mul_of_nonneg_right hcast h0)
    have hcard_pos : (0 : ℝ) < Λ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Λ.2⟩)
    calc |∫ p, f Λ p ∂ρ|
        ≤ ∫ p, |f Λ p| ∂ρ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f Λ) (μ := ρ)
      _ ≤ ∫ p, (Set.univ ×ˢ EΛ).indicator (fun _ ↦ cΛ) p ∂ρ :=
          integral_mono (hf_int Λ).abs ((integrable_const cΛ).indicator (MeasurableSet.univ.prod
            hEΛ_meas)) hpt
      _ = ν₀.real EΛ * cΛ := by
          rw [integral_indicator_const cΛ (MeasurableSet.univ.prod hEΛ_meas), smul_eq_mul,
            measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
      _ ≤ ((Λ.1.card : ℝ) * (n ^ d : ℝ) * δ) * cΛ :=
          mul_le_mul_of_nonneg_right hEΛ_real hcΛ_nn
      _ = 2 * (n ^ d : ℝ) * δ * interactionSupNorm Φ Λ.1 := by
          dsimp only [cΛ]
          field_simp [hcard_pos.ne']
  have hsum_abs : Summable fun Λ : ZeroFinset d ↦ |∫ p, f Λ p ∂ρ| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm (hΦS.mul_left _)
  rw [hswap]
  calc |∑' Λ : ZeroFinset d, ∫ p, f Λ p ∂ρ|
      ≤ ∑' Λ : ZeroFinset d, |∫ p, f Λ p ∂ρ| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun Λ ↦ ∫ p, f Λ p ∂ρ)
          (by simpa [Real.norm_eq_abs] using hsum_abs)
    _ ≤ ∑' Λ : ZeroFinset d, (2 * (n ^ d : ℝ) * δ) * interactionSupNorm Φ Λ.1 :=
        hsum_abs.tsum_le_tsum hterm (hΦS.mul_left _)
    _ = 2 * (n ^ d : ℝ) * normS Φ * δ := by
        rw [tsum_mul_left, ← normS_def]; ring

/-- Every equilibrium state of the potential associated with an interaction `Φ ∈ 𝒮` has full
support (every finite box cylinder has strictly positive measure). -/
theorem hasFullSupport_of_mem_zdEquilibriumStates_of_isInSpaceS {A : Type*} [Fintype A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    {μ : ProbabilityMeasure ((Fin d → ℤ) → A)}
    (hμ : μ ∈ zdEquilibriumStates (potentialOfInteraction Φ)) :
    HasFullSupport (μ : Measure ((Fin d → ℤ) → A)) := by
  have hφ : Continuous (potentialOfInteraction Φ) :=
    continuous_potentialOfInteraction (isInSpaceB_of_isInSpaceS hΦ)
  have hμ_inv : IsZdShiftInvariant (μ : Measure ((Fin d → ℤ) → A)) :=
    mem_zdInvariantProb_iff.mp (mem_zdEquilibriumStates_iff.mp hμ).1
  rw [hasFullSupport_iff]; intro Λ w; by_contra hnotpos
  have hzero : (μ : Measure _) (boxCylinder Λ w) = 0 := le_antisymm (le_of_not_gt hnotpos) zero_le
  let M : ℕ := max 1 (Λ.sup fun v ↦ Finset.univ.sup fun i : Fin d ↦ (v i).natAbs)
  let n : ℕ := 2 * M + 1; have hn : 1 ≤ n := by omega
  let sVec : Fin d → ℤ := fun _ ↦ (M : ℤ)
  have hΛ_sub : ∀ v ∈ Λ, v + sVec ∈ ergBox d n := fun v hv ↦ mem_ergBox.mpr fun i ↦ by
    have h1 : (v i).natAbs ≤ M :=
      ((Finset.le_sup (f := fun j : Fin d ↦ (v j).natAbs) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun u ↦ Finset.univ.sup fun j : Fin d ↦ (u j).natAbs) hv)).trans
        (le_max_right _ _)
    have habs : |v i| = ((v i).natAbs : ℤ) := Int.abs_eq_natAbs (v i)
    simp only [sVec, Pi.add_apply, n]; omega
  classical
  let W : ergBox d n → A := fun j ↦
    if h : j.1 - sVec ∈ Λ then w ⟨j.1 - sVec, h⟩ else Classical.arbitrary A
  have hW_null : (μ : Measure _) (boxCylinder (ergBox d n) W) = 0 := by
    have hpre : shift (-sVec) ⁻¹' boxCylinder (ergBox d n) W ⊆ boxCylinder Λ w := fun x hx ↦
      mem_boxCylinder.mpr fun v ↦ by
        have h1 := mem_boxCylinder.mp hx ⟨v.1 + sVec, hΛ_sub v.1 v.2⟩
        simp only [shift_apply, show (-sVec) + (v.1 + sVec) = v.1 by abel, W,
          add_sub_cancel_right, v.2, ↓reduceDIte] at h1; exact h1
    rw [← ((isZdShiftInvariant_iff.mp hμ_inv) (-sVec)).measure_preimage
      (measurableSet_boxCylinder (ergBox d n) W).nullMeasurableSet]
    exact measure_mono_null hpre hzero
  let K : ℝ := ((2 * n : ℕ) ^ d : ℝ); have hK0 : 0 ≤ K := by positivity
  let C_ent : ℝ := ((Real.exp 1)⁻¹ + K) + K * Real.log 2 + (n ^ d : ℝ) * Real.log (Fintype.card A)
  let C_pot : ℝ := 2 * (n ^ d : ℝ) * normS Φ
  let C_tot : ℝ := max 0 (C_ent + C_pot)
  let δ : ℝ := min (1 / (2 * K + 2)) (Real.exp (-(2 * C_tot + 2)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.exp_pos _)
  have hδ_half : K * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0).trans
    (by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  have hlog_δ : 2 * C_tot + 2 ≤ -Real.log δ := by
    have := Real.log_le_log hδ_pos (min_le_right _ _); rw [Real.log_exp] at this; linarith
  obtain ⟨hprob_μt, hinv_μt, hent_ge⟩ := zdMeasureEntropy_edit_ge hn hμ_inv hW_null hδ_pos hδ_one
  have hpot_le := abs_integral_edit_sub_le_of_isInSpaceS hΦ (μ : Measure _) W hδ_pos.le hδ_one
  let μt : ProbabilityMeasure ((Fin d → ℤ) → A) :=
    ⟨((μ : Measure _).prod (zdBernMeasure d δ)).map (editConfig W), hprob_μt⟩
  have hμt_mem : μt ∈ zdInvariantProb A d := mem_zdInvariantProb_iff.mpr hinv_μt
  have hle_P := le_zdPressure hφ hμt_mem
  have heq_P := (mem_zdEquilibriumStates_iff.mp hμ).2
  have hnml_ge : δ * (C_tot + 1) ≤ (1 - K * δ) * Real.negMulLog δ := by
    have h1 : δ * (2 * C_tot + 2) ≤ Real.negMulLog δ := by
      rw [Real.negMulLog_def]
      exact (mul_le_mul_of_nonneg_left hlog_δ hδ_pos.le).trans_eq (by ring)
    have h2 : (1 / 2 : ℝ) * (δ * (2 * C_tot + 2)) ≤ (1 - K * δ) * Real.negMulLog δ :=
      (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.negMulLog_nonneg hδ_pos.le hδ_one))
    linarith
  have hent_ge' : zdMeasureEntropy (μ : Measure ((Fin d → ℤ) → A)) +
      (1 - K * δ) * Real.negMulLog δ - C_ent * δ ≤
      zdMeasureEntropy (μt : Measure ((Fin d → ℤ) → A)) := by
    simpa only [C_ent, K, μt, ProbabilityMeasure.coe_mk] using hent_ge
  have hpot_ge : ∫ x, potentialOfInteraction Φ x ∂(μ : Measure _) - C_pot * δ ≤
      ∫ x, potentialOfInteraction Φ x ∂(μt : Measure _) := by
    have h1 := (abs_le.mp hpot_le).1
    have h2 : -C_pot * δ ≤ ∫ x, potentialOfInteraction Φ x ∂(μt : Measure _) -
        ∫ x, potentialOfInteraction Φ x ∂(μ : Measure _) := by
      simpa only [C_pot, μt, ProbabilityMeasure.coe_mk, neg_mul] using h1
    linarith
  have hC_mul : (C_ent + C_pot) * δ ≤ C_tot * δ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_pos.le
  linarith

end FullSupportSpaceS

/-! ### Part 2: Null Cylinder on Maximizing Measures for Interactions in `𝒮` -/

section MaximizingSpaceS

variable {A : Type*} {d : ℕ}

private def finsetDiam (Λ : Finset (Fin d → ℤ)) : ℕ :=
  Λ.sup fun w₁ ↦ Λ.sup fun w₂ ↦ Finset.univ.sup fun i : Fin d ↦ (w₂ i - w₁ i).natAbs

private lemma natAbs_sub_le_finsetDiam {Λ : Finset (Fin d → ℤ)} {w₁ w₂ : Fin d → ℤ}
    (h1 : w₁ ∈ Λ) (h2 : w₂ ∈ Λ) (i : Fin d) :
    (w₂ i - w₁ i).natAbs ≤ finsetDiam Λ := by
  let f₃ : Fin d → ℕ := fun k ↦ (w₂ k - w₁ k).natAbs
  let f₂ : (Fin d → ℤ) → ℕ := fun u ↦ Finset.univ.sup fun k : Fin d ↦ (u k - w₁ k).natAbs
  let f₁ : (Fin d → ℤ) → ℕ :=
    fun v ↦ Λ.sup fun u ↦ Finset.univ.sup fun k : Fin d ↦ (u k - v k).natAbs
  have hi : f₃ i ≤ Finset.univ.sup f₃ := Finset.le_sup (Finset.mem_univ i)
  have hw2 : f₂ w₂ ≤ Λ.sup f₂ := Finset.le_sup h2
  have hw1 : f₁ w₁ ≤ Λ.sup f₁ := Finset.le_sup h1
  exact (hi.trans hw2).trans hw1

private def ergBoxBdry (d ℓ r : ℕ) : Finset (Fin d → ℤ) :=
  (ergBox d ℓ).filter fun v ↦ ∃ i : Fin d, v i < (r : ℤ) ∨ (ℓ : ℤ) - (r : ℤ) ≤ v i

private lemma card_ergBoxBdry_le_pow (d ℓ r : ℕ) : (ergBoxBdry d ℓ r).card ≤ ℓ ^ d :=
  (Finset.card_filter_le _ _).trans_eq (card_ergBox d ℓ)

private lemma card_ergBoxBdry_le_bdry (d ℓ r : ℕ) :
    (ergBoxBdry d ℓ r).card ≤ 2 * d * r * ℓ ^ (d - 1) := by
  classical
  let slab : Fin d → Bool → Finset (Fin d → ℤ) := fun i flag ↦
    Fintype.piFinset fun k : Fin d ↦
      if k = i then (if flag then Finset.Ico (0 : ℤ) r else Finset.Ico ((ℓ : ℤ) - r) ℓ)
      else Finset.Ico (0 : ℤ) ℓ
  have hsub : ergBoxBdry d ℓ r ⊆
      Finset.univ.biUnion fun p : Fin d × Bool ↦ slab p.1 p.2 := fun v hv ↦ by
    obtain ⟨hv_box, i, hi⟩ := Finset.mem_filter.mp hv
    have hv_coord := mem_ergBox.mp hv_box
    rcases hi with hlt | hge
    · refine Finset.mem_biUnion.mpr
        ⟨(i, true), Finset.mem_univ _, Fintype.mem_piFinset.mpr fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, Finset.mem_Ico]; exact ⟨(hv_coord k).1, hlt⟩
      · simp only [hki, ↓reduceIte, Finset.mem_Ico]; exact hv_coord k
    · refine Finset.mem_biUnion.mpr
        ⟨(i, false), Finset.mem_univ _, Fintype.mem_piFinset.mpr fun k ↦ ?_⟩
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, Bool.false_eq_true, Finset.mem_Ico]
        exact ⟨hge, (hv_coord k).2⟩
      · simp only [hki, ↓reduceIte, Finset.mem_Ico]; exact hv_coord k
  have hslab_card : ∀ (i : Fin d) (flag : Bool), (slab i flag).card = r * ℓ ^ (d - 1) :=
    fun i flag ↦ by
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hfst : (if flag then Finset.Ico (0 : ℤ) r else Finset.Ico ((ℓ : ℤ) - r) ℓ).card = r := by
        cases flag <;> simp [Int.card_Ico]
      have hsnd : ∏ k ∈ Finset.univ.erase i,
          (if k = i then (if flag then Finset.Ico (0 : ℤ) r else Finset.Ico ((ℓ : ℤ) - r) ℓ)
            else Finset.Ico (0 : ℤ) ℓ).card = ℓ ^ (d - 1) := by
        have hcongr : ∏ k ∈ Finset.univ.erase i,
            (if k = i then (if flag then Finset.Ico (0 : ℤ) r else Finset.Ico ((ℓ : ℤ) - r) ℓ)
              else Finset.Ico (0 : ℤ) ℓ).card =
            ∏ _k ∈ Finset.univ.erase i, ℓ :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hne : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [hne, Int.card_Ico]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      simp [hfst, hsnd]
  calc (ergBoxBdry d ℓ r).card
      ≤ (Finset.univ.biUnion fun p : Fin d × Bool ↦ slab p.1 p.2).card := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin d × Bool, (slab p.1 p.2).card := Finset.card_biUnion_le
    _ = ∑ _p : Fin d × Bool, r * ℓ ^ (d - 1) :=
        Finset.sum_congr rfl fun p _ ↦ hslab_card p.1 p.2
    _ = 2 * d * r * ℓ ^ (d - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul]; ring

private lemma abs_sum_potentialOfInteraction_sub_le [Finite A]
    {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (ℓ : ℕ) (F : Finset (ZeroFinset d))
    {S : Finset (Fin d → ℤ)} (hS : ergBox d ℓ ⊆ S)
    {x x' u u' : (Fin d → ℤ) → A}
    (hout : ∀ v ∉ ergBox d ℓ, x' v = x v)
    (hxu : ∀ v ∈ ergBox d ℓ, x v = u v)
    (hx'u' : ∀ v ∈ ergBox d ℓ, x' v = u' v) :
    let D : ℕ := F.sup fun Λ ↦ finsetDiam Λ.1
    |(∑ j ∈ S, (potentialOfInteraction Φ (shift j x') - potentialOfInteraction Φ (shift j x))) -
        (∑ j ∈ ergBox d ℓ,
          (potentialOfInteraction Φ (shift j u') - potentialOfInteraction Φ (shift j u)))| ≤
      8 * (d : ℝ) * (D : ℝ) * normS Φ * (ℓ : ℝ) ^ (d - 1) +
        4 * (ℓ : ℝ) ^ d * ∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, interactionSupNorm Φ Λ.1.1 := by
  classical
  intro D
  have hΦS : Summable fun Λ : ZeroFinset d ↦ interactionSupNorm Φ Λ.1 :=
    (isInSpaceS_def Φ).mp hΦ
  let g : ((Fin d → ℤ) → A) → (Fin d → ℤ) → ZeroFinset d → ℝ :=
    fun y j Λ ↦ (Λ.1.card : ℝ)⁻¹ * Φ.eval (Λ.1.image (· + j)) y
  have hg_sum : ∀ y j, Summable (g y j) := fun y j ↦
    (summable_eval_div_card hΦ (shift j y)).congr fun Λ ↦ by simp [g, Φ.shift_inv]
  have hφ_shift : ∀ y j, potentialOfInteraction Φ (shift j y) = ∑' Λ : ZeroFinset d, g y j Λ :=
    fun y j ↦ by simp only [potentialOfInteraction_def, g, Φ.shift_inv]
  have hsum_swap : ∀ (T : Finset (Fin d → ℤ)) (y₁ y₂ : (Fin d → ℤ) → A),
      ∑ j ∈ T, (potentialOfInteraction Φ (shift j y₁) - potentialOfInteraction Φ (shift j y₂)) =
        ∑' Λ : ZeroFinset d, ∑ j ∈ T, (g y₁ j Λ - g y₂ j Λ) := fun T y₁ y₂ ↦ by
    have h1 : ∀ j ∈ T, potentialOfInteraction Φ (shift j y₁) -
        potentialOfInteraction Φ (shift j y₂) = ∑' Λ : ZeroFinset d, (g y₁ j Λ - g y₂ j Λ) :=
      fun j _ ↦ by rw [hφ_shift y₁ j, hφ_shift y₂ j, ← (hg_sum y₁ j).tsum_sub (hg_sum y₂ j)]
    rw [Finset.sum_congr rfl h1, Summable.tsum_finsetSum fun j _ ↦ (hg_sum y₁ j).sub (hg_sum y₂ j)]
  let term : ZeroFinset d → ℝ := fun Λ ↦
    (∑ j ∈ S, (g x' j Λ - g x j Λ)) - (∑ j ∈ ergBox d ℓ, (g u' j Λ - g u j Λ))
  have htsum_eq :
      (∑ j ∈ S, (potentialOfInteraction Φ (shift j x') - potentialOfInteraction Φ (shift j x))) -
          (∑ j ∈ ergBox d ℓ,
            (potentialOfInteraction Φ (shift j u') - potentialOfInteraction Φ (shift j u))) =
        ∑' Λ : ZeroFinset d, term Λ := by
    rw [hsum_swap S x' x, hsum_swap (ergBox d ℓ) u' u,
      ← (summable_sum fun j (_ : j ∈ S) ↦ (hg_sum x' j).sub (hg_sum x j)).tsum_sub
        (summable_sum fun j (_ : j ∈ ergBox d ℓ) ↦ (hg_sum u' j).sub (hg_sum u j))]
  have hterm_le : ∀ Λ : ZeroFinset d,
      |term Λ| ≤ 4 * ((ergBoxBdry d ℓ (finsetDiam Λ.1)).card : ℝ) * interactionSupNorm Φ Λ.1 := by
    intro Λ
    let cross : (Fin d → ℤ) → Prop := fun j ↦
      (∃ v ∈ Λ.1.image (· + j), v ∈ ergBox d ℓ) ∧ (∃ v ∈ Λ.1.image (· + j), v ∉ ergBox d ℓ)
    have hS_split : term Λ =
        (∑ j ∈ S \ ergBox d ℓ, (g x' j Λ - g x j Λ)) +
          (∑ j ∈ ergBox d ℓ, ((g x' j Λ - g x j Λ) - (g u' j Λ - g u j Λ))) := by
      dsimp only [term]
      rw [← Finset.sum_sdiff hS, add_sub_assoc, ← Finset.sum_sub_distrib]
    have heval_le : ∀ y j, |Φ.eval (Λ.1.image (· + j)) y| ≤ interactionSupNorm Φ Λ.1 :=
      fun y j ↦ by
        rw [← Φ.shift_inv j Λ.1 y]
        exact abs_eval_le_interactionSupNorm Φ Λ.1 (shift j y)
    have hinv_nn : 0 ≤ (Λ.1.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have h1 : ∀ j ∈ S \ ergBox d ℓ, |g x' j Λ - g x j Λ| ≤
        if cross j then 4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1) else 0 := fun j hj ↦ by
      by_cases hc : cross j
      · simp only [hc, ↓reduceIte, g, ← mul_sub, abs_mul, abs_of_nonneg hinv_nn]
        have hd1 : |Φ.eval (Λ.1.image (· + j)) x' - Φ.eval (Λ.1.image (· + j)) x| ≤
            2 * interactionSupNorm Φ Λ.1 :=
          (abs_sub _ _).trans (by linarith [heval_le x' j, heval_le x j])
        have hnn := interactionSupNorm_nonneg Φ Λ.1
        nlinarith
      · simp only [hc, ↓reduceIte]
        have hj_out : j ∉ ergBox d ℓ := (Finset.mem_sdiff.mp hj).2
        have hj_in_img : j ∈ Λ.1.image (· + j) :=
          Finset.mem_image.mpr ⟨0, Λ.2, zero_add j⟩
        have hall_out : ∀ v ∈ Λ.1.image (· + j), v ∉ ergBox d ℓ := fun v hv hv_box ↦
          hc ⟨⟨v, hv, hv_box⟩, ⟨j, hj_in_img, hj_out⟩⟩
        have heq : Φ.eval (Λ.1.image (· + j)) x' = Φ.eval (Λ.1.image (· + j)) x :=
          Φ.depends_on _ _ _ fun v hv ↦ hout v (hall_out v hv)
        simp only [g, heq, sub_self, abs_zero, le_refl]
    have h2 : ∀ j ∈ ergBox d ℓ, |(g x' j Λ - g x j Λ) - (g u' j Λ - g u j Λ)| ≤
        if cross j then 4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1) else 0 := fun j hj ↦ by
      by_cases hc : cross j
      · simp only [hc, ↓reduceIte, g]
        have hsub : ((Λ.1.card : ℝ)⁻¹ * Φ.eval (Λ.1.image (· + j)) x' -
            (Λ.1.card : ℝ)⁻¹ * Φ.eval (Λ.1.image (· + j)) x) -
            ((Λ.1.card : ℝ)⁻¹ * Φ.eval (Λ.1.image (· + j)) u' -
            (Λ.1.card : ℝ)⁻¹ * Φ.eval (Λ.1.image (· + j)) u) =
            (Λ.1.card : ℝ)⁻¹ * ((Φ.eval (Λ.1.image (· + j)) x' - Φ.eval (Λ.1.image (· + j)) x) -
              (Φ.eval (Λ.1.image (· + j)) u' - Φ.eval (Λ.1.image (· + j)) u)) := by ring
        rw [hsub, abs_mul, abs_of_nonneg hinv_nn]
        have hd2 : |(Φ.eval (Λ.1.image (· + j)) x' - Φ.eval (Λ.1.image (· + j)) x) -
            (Φ.eval (Λ.1.image (· + j)) u' - Φ.eval (Λ.1.image (· + j)) u)| ≤
            4 * interactionSupNorm Φ Λ.1 := by
          have ha := (abs_sub _ _).trans (add_le_add (heval_le x' j) (heval_le x j))
          have hb := (abs_sub _ _).trans (add_le_add (heval_le u' j) (heval_le u j))
          linarith [abs_sub (Φ.eval (Λ.1.image (· + j)) x' - Φ.eval (Λ.1.image (· + j)) x)
            (Φ.eval (Λ.1.image (· + j)) u' - Φ.eval (Λ.1.image (· + j)) u)]
        nlinarith
      · simp only [hc, ↓reduceIte]
        have hj_in_img : j ∈ Λ.1.image (· + j) :=
          Finset.mem_image.mpr ⟨0, Λ.2, zero_add j⟩
        have hall_in : ∀ v ∈ Λ.1.image (· + j), v ∈ ergBox d ℓ := fun v hv ↦ by
          by_contra hv_out
          exact hc ⟨⟨j, hj_in_img, hj⟩, ⟨v, hv, hv_out⟩⟩
        have heq1 : Φ.eval (Λ.1.image (· + j)) x' = Φ.eval (Λ.1.image (· + j)) u' :=
          Φ.depends_on _ _ _ fun v hv ↦ hx'u' v (hall_in v hv)
        have heq2 : Φ.eval (Λ.1.image (· + j)) x = Φ.eval (Λ.1.image (· + j)) u :=
          Φ.depends_on _ _ _ fun v hv ↦ hxu v (hall_in v hv)
        simp only [g, heq1, heq2, sub_self, abs_zero, le_refl]
    have hB_card : (S.filter cross).card ≤ Λ.1.card * (ergBoxBdry d ℓ (finsetDiam Λ.1)).card := by
      have hsub : S.filter cross ⊆
          Λ.1.biUnion fun w₁ ↦ (ergBoxBdry d ℓ (finsetDiam Λ.1)).image fun v ↦ v - w₁ := by
        intro j hj
        obtain ⟨-, ⟨v₁, hv₁_img, hv₁_box⟩, ⟨v₂, hv₂_img, hv₂_out⟩⟩ := Finset.mem_filter.mp hj
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hv₁_img
        obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hv₂_img
        have hv₁_bdry : w₁ + j ∈ ergBoxBdry d ℓ (finsetDiam Λ.1) := by
          refine Finset.mem_filter.mpr ⟨hv₁_box, ?_⟩
          rw [mem_ergBox] at hv₂_out; push Not at hv₂_out
          obtain ⟨i, hi⟩ := hv₂_out
          refine ⟨i, ?_⟩
          have hd_le : (w₂ i - w₁ i).natAbs ≤ finsetDiam Λ.1 :=
            natAbs_sub_le_finsetDiam hw₁ hw₂ i
          have habs : |w₂ i - w₁ i| = ((w₂ i - w₁ i).natAbs : ℤ) := Int.abs_eq_natAbs _
          have h1i := (mem_ergBox.mp hv₁_box) i
          simp only [Pi.add_apply] at h1i hi ⊢
          by_cases hneg : 0 ≤ w₂ i + j i
          · right; have := hi hneg; omega
          · left; omega
        exact Finset.mem_biUnion.mpr ⟨w₁, hw₁, Finset.mem_image.mpr ⟨w₁ + j, hv₁_bdry, by abel⟩⟩
      calc (S.filter cross).card
          ≤ (Λ.1.biUnion fun w₁ ↦
              (ergBoxBdry d ℓ (finsetDiam Λ.1)).image fun v ↦ v - w₁).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ w₁ ∈ Λ.1, ((ergBoxBdry d ℓ (finsetDiam Λ.1)).image fun v ↦ v - w₁).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _w₁ ∈ Λ.1, (ergBoxBdry d ℓ (finsetDiam Λ.1)).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ = Λ.1.card * (ergBoxBdry d ℓ (finsetDiam Λ.1)).card := by
            rw [Finset.sum_const, smul_eq_mul]
    have hcard_pos : (0 : ℝ) < Λ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Λ.2⟩)
    calc |term Λ|
        ≤ |∑ j ∈ S \ ergBox d ℓ, (g x' j Λ - g x j Λ)| +
            |∑ j ∈ ergBox d ℓ, ((g x' j Λ - g x j Λ) - (g u' j Λ - g u j Λ))| := by
          rw [hS_split]; exact abs_add_le _ _
      _ ≤ (∑ j ∈ S \ ergBox d ℓ, |g x' j Λ - g x j Λ|) +
            (∑ j ∈ ergBox d ℓ, |(g x' j Λ - g x j Λ) - (g u' j Λ - g u j Λ)|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ j ∈ S \ ergBox d ℓ,
            if cross j then 4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1) else 0) +
          (∑ j ∈ ergBox d ℓ,
            if cross j then 4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1) else 0) :=
          add_le_add (Finset.sum_le_sum h1) (Finset.sum_le_sum h2)
      _ = ∑ j ∈ S, if cross j then 4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1) else 0 :=
          Finset.sum_sdiff hS
      _ = ((S.filter cross).card : ℝ) * (4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1)) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Λ.1.card : ℝ) * ((ergBoxBdry d ℓ (finsetDiam Λ.1)).card : ℝ)) *
            (4 * ((Λ.1.card : ℝ)⁻¹ * interactionSupNorm Φ Λ.1)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card)
            (mul_nonneg (by norm_num) (mul_nonneg hinv_nn (interactionSupNorm_nonneg Φ Λ.1)))
      _ = 4 * ((ergBoxBdry d ℓ (finsetDiam Λ.1)).card : ℝ) * interactionSupNorm Φ Λ.1 := by
          field_simp [hcard_pos.ne']
  let maj : ZeroFinset d → ℝ :=
    fun Λ ↦ 4 * ((ergBoxBdry d ℓ (finsetDiam Λ.1)).card : ℝ) * interactionSupNorm Φ Λ.1
  have hmaj_sum : Summable maj :=
    Summable.of_nonneg_of_le
      (fun Λ ↦ mul_nonneg (by positivity) (interactionSupNorm_nonneg Φ Λ.1))
      (fun Λ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast card_ergBoxBdry_le_pow d ℓ (finsetDiam Λ.1))
          (by norm_num))
        (interactionSupNorm_nonneg Φ Λ.1))
      (hΦS.mul_left (4 * (ℓ : ℝ) ^ d))
  have hterm_sum : Summable fun Λ ↦ |term Λ| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hmaj_sum
  have hF_part : ∑ Λ ∈ F, maj Λ ≤ 8 * (d : ℝ) * (D : ℝ) * normS Φ * (ℓ : ℝ) ^ (d - 1) := by
    calc ∑ Λ ∈ F, maj Λ
        ≤ ∑ Λ ∈ F, (8 * (d : ℝ) * (D : ℝ) * (ℓ : ℝ) ^ (d - 1)) * interactionSupNorm Φ Λ.1 := by
          refine Finset.sum_le_sum fun Λ hΛ ↦ ?_
          dsimp only [maj]
          have hdiam : finsetDiam Λ.1 ≤ D :=
            Finset.le_sup (f := fun U : ZeroFinset d ↦ finsetDiam U.1) hΛ
          have hbd : ((ergBoxBdry d ℓ (finsetDiam Λ.1)).card : ℝ) ≤
              2 * (d : ℝ) * (D : ℝ) * (ℓ : ℝ) ^ (d - 1) := by
            have h1 := card_ergBoxBdry_le_bdry d ℓ (finsetDiam Λ.1)
            have h2 : 2 * d * finsetDiam Λ.1 * ℓ ^ (d - 1) ≤ 2 * d * D * ℓ ^ (d - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdiam)
            exact_mod_cast h1.trans h2
          have hnn := interactionSupNorm_nonneg Φ Λ.1
          nlinarith
      _ = (8 * (d : ℝ) * (D : ℝ) * (ℓ : ℝ) ^ (d - 1)) * ∑ Λ ∈ F, interactionSupNorm Φ Λ.1 := by
          rw [← Finset.mul_sum]
      _ ≤ (8 * (d : ℝ) * (D : ℝ) * (ℓ : ℝ) ^ (d - 1)) * normS Φ := by
          rw [normS_def]
          exact mul_le_mul_of_nonneg_left
            (hΦS.sum_le_tsum F fun Λ _ ↦ interactionSupNorm_nonneg Φ Λ.1) (by positivity)
      _ = 8 * (d : ℝ) * (D : ℝ) * normS Φ * (ℓ : ℝ) ^ (d - 1) := by ring
  have hcompl_part : ∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, maj Λ.1 ≤
      4 * (ℓ : ℝ) ^ d * ∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, interactionSupNorm Φ Λ.1.1 := by
    rw [← tsum_mul_left]
    refine (hmaj_sum.subtype _).tsum_le_tsum (fun Λ ↦ ?_) ((hΦS.subtype _).mul_left _)
    dsimp only [maj]
    refine mul_le_mul_of_nonneg_right ?_ (interactionSupNorm_nonneg Φ Λ.1.1)
    have hpow : ((ergBoxBdry d ℓ (finsetDiam Λ.1.1)).card : ℝ) ≤ (ℓ : ℝ) ^ d := by
      exact_mod_cast card_ergBoxBdry_le_pow d ℓ (finsetDiam Λ.1.1)
    linarith
  rw [htsum_eq]
  calc |∑' Λ : ZeroFinset d, term Λ|
      ≤ ∑' Λ : ZeroFinset d, |term Λ| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := term)
          (by simpa [Real.norm_eq_abs] using hterm_sum)
    _ ≤ ∑' Λ : ZeroFinset d, maj Λ := hterm_sum.tsum_le_tsum hterm_le hmaj_sum
    _ = (∑ Λ ∈ F, maj Λ) + ∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, maj Λ.1 :=
        (hmaj_sum.sum_add_tsum_compl (s := F)).symm
    _ ≤ _ := add_le_add hF_part hcompl_part

/-- If `d ≥ 1`, `Φ ∈ 𝒮`, and `∫ potentialOfInteraction Φ` is not constant across shift-invariant
probability measures, then some finite box cylinder has measure `0` under every maximizing measure
`μ ∈ MM(potentialOfInteraction Φ)`. -/
theorem exists_boxCylinder_null_on_zdMaximizingMeasures_of_isInSpaceS {A : Type*} [Finite A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} (hd : 0 < d) {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (hnonconst : ∃ μ₁ ∈ zdInvariantProb A d, ∃ μ₂ ∈ zdInvariantProb A d,
      ∫ x, potentialOfInteraction Φ x ∂(μ₁ : Measure _) ≠
        ∫ x, potentialOfInteraction Φ x ∂(μ₂ : Measure _)) :
    ∃ (Λ : Finset (Fin d → ℤ)) (w : Λ → A),
      ∀ μ ∈ zdMaximizingMeasures (potentialOfInteraction Φ),
        (μ : Measure ((Fin d → ℤ) → A)) (boxCylinder Λ w) = 0 := by
  have hΦS : Summable fun Λ : ZeroFinset d ↦ interactionSupNorm Φ Λ.1 :=
    (isInSpaceS_def Φ).mp hΦ
  have hφ : Continuous (potentialOfInteraction Φ) :=
    continuous_potentialOfInteraction (isInSpaceB_of_isInSpaceS hΦ)
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hne⟩ := hnonconst
  have ⟨ν₁, hν₁, ν₂, hν₂, hlt⟩ : ∃ ν₁ ∈ zdInvariantProb A d, ∃ ν₂ ∈ zdInvariantProb A d,
      ∫ x, potentialOfInteraction Φ x ∂(ν₁ : Measure _) <
        ∫ x, potentialOfInteraction Φ x ∂(ν₂ : Measure _) :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨μ₁, hμ₁, μ₂, hμ₂, h⟩) (fun h ↦ ⟨μ₂, hμ₂, μ₁, hμ₁, h⟩)
  set δ : ℝ := ∫ x, potentialOfInteraction Φ x ∂(ν₂ : Measure _) -
    ∫ x, potentialOfInteraction Φ x ∂(ν₁ : Measure _)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hhasSum : HasSum (fun Λ : ZeroFinset d ↦ interactionSupNorm Φ Λ.1) (normS Φ) := by
    rw [normS_def]
    exact hΦS.hasSum
  have hlt_norm : normS Φ - δ / 16 < normS Φ := by linarith
  obtain ⟨F, hF⟩ := ((tendsto_order.mp hhasSum).1 (normS Φ - δ / 16) hlt_norm).exists
  have htail : ∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, interactionSupNorm Φ Λ.1.1 < δ / 16 := by
    have hsplit := hΦS.sum_add_tsum_compl (s := F)
    rw [← normS_def] at hsplit
    have heq_sub : (∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, interactionSupNorm Φ Λ.1.1) =
        ∑' Λ : ↥((F : Set (ZeroFinset d))ᶜ), interactionSupNorm Φ Λ.1.1 :=
      Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
        (fun Λ : ↥((F : Set (ZeroFinset d))ᶜ) ↦ interactionSupNorm Φ Λ.1.1)
    linarith
  let D : ℕ := F.sup fun Λ ↦ finsetDiam Λ.1
  let C : ℝ := 8 * (d : ℝ) * (D : ℝ) * normS Φ
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt ((C + 1) / ((3 / 4) * δ))
  let ℓ : ℕ := max 1 ℓ₀; have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hℓ_ineq : 1 ≤ (3 / 4) * δ * (ℓ : ℝ) ^ d - C * (ℓ : ℝ) ^ (d - 1) := by
    have h34 : 0 < (3 / 4 : ℝ) * δ := by positivity
    have h1 : C + 1 < (ℓ : ℝ) * ((3 / 4) * δ) :=
      (div_lt_iff₀ h34).mp (lt_of_lt_of_le hℓ₀ (by exact_mod_cast le_max_right 1 ℓ₀))
    have hpow : (ℓ : ℝ) ^ d = (ℓ : ℝ) * (ℓ : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    have hge1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (d - 1) := one_le_pow₀ (by exact_mod_cast hℓ)
    rw [hpow]; nlinarith
  have hsum_cont : Continuous fun x : (Fin d → ℤ) → A ↦
      ∑ j ∈ ergBox d ℓ, potentialOfInteraction Φ (shift j x) :=
    continuous_finsetSum _ fun j _ ↦ hφ.comp (continuous_zdShift j)
  obtain ⟨u, hu⟩ := exists_le_integral_of_continuous hsum_cont (ν₁ : Measure _)
  obtain ⟨u', hu'⟩ := exists_le_integral_of_continuous hsum_cont.neg (ν₂ : Measure _)
  rw [integral_sum_shift_ergBox hφ hν₁ ℓ] at hu; dsimp only [Pi.neg_apply] at hu'
  rw [integral_neg, integral_sum_shift_ergBox hφ hν₂ ℓ] at hu'
  refine ⟨ergBox d ℓ, fun j ↦ u j.1, boxCylinder_null_on_zdMaximizingMeasures_of_gain hφ hℓ
    (fun j ↦ u j.1) (fun j ↦ u' j.1) zero_lt_one fun S hS x x' hout hxW hx'W' ↦ ?_⟩
  have hdiff := abs_sum_potentialOfInteraction_sub_le hΦ ℓ F hS hout
    (fun v hv ↦ hxW ⟨v, hv⟩) (fun v hv ↦ hx'W' ⟨v, hv⟩)
  have hdiff_lo := (abs_le.mp hdiff).1
  have hgain_uu' : δ * (ℓ : ℝ) ^ d ≤ ∑ j ∈ ergBox d ℓ,
      (potentialOfInteraction Φ (shift j u') - potentialOfInteraction Φ (shift j u)) := by
    rw [Finset.sum_sub_distrib]; dsimp only [δ]; linarith
  have hpow_nn : (0 : ℝ) ≤ (ℓ : ℝ) ^ d := by positivity
  have htail_mul : 4 * (ℓ : ℝ) ^ d *
      (∑' Λ : {Λ : ZeroFinset d // Λ ∉ F}, interactionSupNorm Φ Λ.1.1) ≤
      (δ / 4) * (ℓ : ℝ) ^ d := by nlinarith
  dsimp only [C, D] at hℓ_ineq hdiff_lo ⊢
  linarith

end MaximizingSpaceS

/-! ### Part 3: Theorem B' (`thm:full_support_Gibbs`) -/

section TheoremBPrime

/-- **Theorem B'**: for any `d ≥ 1`, finite alphabet `A`, and shift-invariant interaction `Φ ∈ 𝒮`
(satisfying `∑_{Λ ∋ 0} ‖Φ_Λ‖_∞ < ∞`), the associated continuous potential
`potentialOfInteraction Φ` cannot exhibit a freezing phase transition at any `βc : ℝ`. -/
theorem thm_full_support_Gibbs {A : Type*} [Fintype A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} (hd : 0 < d) {Φ : ZdInteraction A d} (hΦ : IsInSpaceS Φ)
    (βc : ℝ) :
    ¬ HasFreezingPhaseTransition (potentialOfInteraction Φ) βc := by
  have hφ : Continuous (potentialOfInteraction Φ) :=
    continuous_potentialOfInteraction (isInSpaceB_of_isInSpaceS hΦ)
  by_cases hnonconst : ∃ μ₁ ∈ zdInvariantProb A d, ∃ μ₂ ∈ zdInvariantProb A d,
      ∫ x, potentialOfInteraction Φ x ∂(μ₁ : Measure _) ≠
        ∫ x, potentialOfInteraction Φ x ∂(μ₂ : Measure _)
  · intro hfreeze
    obtain ⟨Λ, w, hnull⟩ :=
      exists_boxCylinder_null_on_zdMaximizingMeasures_of_isInSpaceS hd hΦ hnonconst
    obtain ⟨μ, hμ_zta⟩ := zdZeroTempAccum_nonempty hφ
    have hμ_zero := hnull μ (zdZeroTempAccum_subset_zdMaximizingMeasures hφ hμ_zta)
    have hμ_es : μ ∈ zdEquilibriumStates (fun x ↦ (βc + 1) * potentialOfInteraction Φ x) := by
      rw [zdEquilibriumStates_eq_zdZeroTempAccum_of_eq_above hφ
        (hasFreezingPhaseTransition_iff.mp hfreeze).1 (by linarith)]
      exact hμ_zta
    have hpot_eq : (fun x ↦ (βc + 1) * potentialOfInteraction Φ x) =
        potentialOfInteraction (smulInteraction (βc + 1) Φ) :=
      funext fun x ↦ (potentialOfInteraction_smul (βc + 1) Φ x).symm
    rw [hpot_eq] at hμ_es
    exact (hasFullSupport_iff.mp
      (hasFullSupport_of_mem_zdEquilibriumStates_of_isInSpaceS
        (isInSpaceS_smul (βc + 1) hΦ) hμ_es) Λ w).ne' hμ_zero
  · push Not at hnonconst
    exact not_hasFreezingPhaseTransition_of_const_integral hφ hnonconst βc

end TheoremBPrime

end Papers.arxiv_2504_20881
