module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2506_07622.HistoryRegularity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ConditionalProbability

/-!
# Multi-Step Consistency Tail Bounds and Almost-Sure Parameter Concentration

This module establishes the finite-prefix product law, consistency tail decay, ball concentration,
and almost-sure parameter identification underlying Theorem IV.3 of Jaap Eising and Jorge Cortés,
*Set-valued regression and cautious suboptimization: From noisy data to optimality*
(`arXiv:2506.07622v1`), under standard Lean axioms:

1. **Finite-prefix product laws and interior measurability**: independent uniform disturbances on
   `quadSet P_mat` induce `Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])` on finite noise
   prefixes `(fun j : Fin m ↦ W (j.1 + 1) ω)`, giving full measure to `openHistorySet P_mat m` and
   Borel a.e.-strong measurability of every function continuous on `openHistorySet P_mat m`.
2. **Adaptive multi-step consistency tail decay**: under trajectory-wide smallest singular value
   excitation `a > 0`, any parameter `γ` at Euclidean distance `≥ ε > 0` from `γHat` survives `m`
   adaptive updates with probability at most `quadSetOverlapRatio P_mat (a * ε) ^ m → 0`.
3. **Uniform mean-width telescoping and parameter concentration**: telescoping expected `meanWidth`
   via `exists_good_event_meanWidth_drop` yields summability of bad-event probabilities,
   convergence in probability of ball containment `shiftedParamSet γHat Γ_m ⊆ closedBall 0 ε` and
   `Γ_m ⊆ closedBall γHat ε`, and almost-sure collapse `⋂ m, Γ_m = {γHat}`.

## Main declarations

- `Papers.arxiv_2506_07622.prob_mem_cumConsistentParams_le_pow`,
  `Papers.arxiv_2506_07622.prob_mem_cumConsistentParams_tendsto_zero`.
- `Papers.arxiv_2506_07622.prob_shiftedParamSet_subset_closedBall_tendsto_one`,
  `Papers.arxiv_2506_07622.prob_cumConsistentParams_subset_closedBall_tendsto_one`
  (and `prob_cumConsistentParams_subset_closedBall_tendsto_one_along_trajectory`).
- `Papers.arxiv_2506_07622.ae_shiftedParamSet_eventually_subset_closedBall`,
  `Papers.arxiv_2506_07622.ae_iInter_cumConsistentParams_eq_singleton`,
  `Papers.arxiv_2506_07622.ae_iInter_cumConsistentParams_eq_singleton_along_trajectory`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Section IV, lines 1220–1285 (multi-step consistency tail bound, convergence in probability of
  parameter-set containment, and parameter collapse in the proof of Theorem IV.3
  `\label{thm:stochastics}`): `prob_mem_cumConsistentParams_le_pow`,
  `prob_mem_cumConsistentParams_tendsto_zero`,
  `prob_cumConsistentParams_subset_closedBall_tendsto_one`,
  `ae_iInter_cumConsistentParams_eq_singleton`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Matrix MatrixOrder InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2506_07622

/-! ### Finite-Prefix Product Measures and Open-History Measurability -/

section PrefixProductMeasure

private lemma cond_quadSet_openQuadSet_eq_one {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) :
    (volume[|quadSet P_mat]) (openQuadSet P_mat) = 1 := by
  rw [← cond_congr_ae (openQuadSet_ae_eq_quadSet hT hP hs),
    cond_apply (measurableSet_openQuadSet P_mat), inter_self]
  exact ENNReal.inv_mul_cancel
    (by rw [measure_congr (openQuadSet_ae_eq_quadSet hT hP hs)]
        exact (volume_quadSet_pos hT hP hs).ne')
    ((measure_mono (openQuadSet_subset_quadSet P_mat)).trans_lt
      (volume_quadSet_lt_top hP)).ne

private lemma pi_openHistorySet_eq_one {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])) (openHistorySet P_mat m) = 1 := by
  have : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
    isProbabilityMeasure_cond_quadSet hT hP hs
  rw [show openHistorySet P_mat m = Set.pi Set.univ (fun _ : Fin m ↦ openQuadSet P_mat) by
      ext; simp,
    Measure.pi_pi, Finset.prod_eq_one fun _ _ ↦ cond_quadSet_openQuadSet_eq_one hT hP hs]

private lemma ae_mem_openHistorySet_pi {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) (m : ℕ) :
    ∀ᵐ w ∂(Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])), w ∈ openHistorySet P_mat m := by
  have : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
    isProbabilityMeasure_cond_quadSet hT hP hs
  rw [ae_iff, show {w : Fin m → Fin T → ℝ | w ∉ openHistorySet P_mat m} =
      (openHistorySet P_mat m)ᶜ from rfl,
    measure_compl (measurableSet_openHistorySet P_mat m) (measure_ne_top _ _),
    measure_univ, pi_openHistorySet_eq_one hT hP hs m, tsub_self]

private lemma aemeasurable_prefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {W : ℕ → Ω → Fin T → ℝ}
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (m : ℕ) :
    AEMeasurable (fun ω (j : Fin m) ↦ W (j.1 + 1) ω) P :=
  aemeasurable_pi_iff.2 fun j ↦ (hW_unif j.1).aemeasurable

private lemma map_prefix_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    {W : ℕ → Ω → Fin T → ℝ}
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) (m : ℕ) :
    P.map (fun ω (j : Fin m) ↦ W (j.1 + 1) ω) =
      Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat]) := by
  have hAEM : AEMeasurable (fun ω (j : ℕ) ↦ W (j + 1) ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hW_unif j).aemeasurable
  have hmap_inf : P.map (fun ω (j : ℕ) ↦ W (j + 1) ω) =
      Measure.infinitePi (fun _ : ℕ ↦ volume[|quadSet P_mat]) := by
    rw [hW_indep.map_fun_eq_infinitePi_map₀' (fun j ↦ (hW_unif j).aemeasurable)]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hW_unif j).map_eq)
  have hrest_meas : Measurable (fun (f : ℕ → Fin T → ℝ) (j : Fin m) ↦ f j.1) :=
    Measurable.of_eval fun (j : Fin m) ↦ measurable_pi_apply j.1
  have hProb_cond : IsProbabilityMeasure (volume[|quadSet P_mat] : Measure (Fin T → ℝ)) :=
    ⟨by rw [← (hW_unif 0).map_eq,
      Measure.map_apply_of_aemeasurable (hW_unif 0).aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have : ∀ _ : ℕ, IsProbabilityMeasure (volume[|quadSet P_mat] : Measure (Fin T → ℝ)) :=
    fun _ ↦ hProb_cond
  have : ∀ _ : Fin m, IsProbabilityMeasure (volume[|quadSet P_mat] : Measure (Fin T → ℝ)) :=
    fun _ ↦ hProb_cond
  rw [show (fun ω (j : Fin m) ↦ W (j.1 + 1) ω) =
      (fun (f : ℕ → Fin T → ℝ) (j : Fin m) ↦ f j.1) ∘ (fun ω j ↦ W (j + 1) ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hrest_meas.aemeasurable hAEM, hmap_inf,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

private lemma ae_mem_openHistorySet_P {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    {W : ℕ → Ω → Fin T → ℝ}
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) (m : ℕ) :
    ∀ᵐ ω ∂P, (fun j : Fin m ↦ W (j.1 + 1) ω) ∈ openHistorySet P_mat m := by
  have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
  have hmeas : MeasurableSet (openHistorySet P_mat m) := measurableSet_openHistorySet P_mat m
  have hp_aem := aemeasurable_prefix hW_unif m
  rw [ae_iff, show {ω : Ω | (fun j : Fin m ↦ W (j.1 + 1) ω) ∉ openHistorySet P_mat m} =
      (fun ω (j : Fin m) ↦ W (j.1 + 1) ω) ⁻¹' (openHistorySet P_mat m)ᶜ from rfl,
    ← Measure.map_apply_of_aemeasurable hp_aem hmeas.compl, map_prefix_eq_pi hW_unif hW_indep m]
  exact ae_iff.mp (ae_mem_openHistorySet_pi hT hP hs m)

private lemma aestronglyMeasurable_pi_of_continuousOn {T : ℕ} (hT : 0 < T)
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P_mat)
    (hs : 0 < schurComp P_mat) {m : ℕ}
    {f : (Fin m → Fin T → ℝ) → ℝ} (hf : ContinuousOn f (openHistorySet P_mat m)) :
    AEStronglyMeasurable f (Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_openHistorySet_pi hT hP hs m)]
  exact hf.aestronglyMeasurable (measurableSet_openHistorySet P_mat m)

/-- Any function continuous on `openHistorySet P_mat m` pulls back along the finite noise prefix
`(fun j : Fin m ↦ W (j.1 + 1) ω)` to an a.e. strongly measurable function on `Ω`. -/
theorem aestronglyMeasurable_comp_prefix_of_continuousOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : 0 < T) {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P_mat) {W : ℕ → Ω → Fin T → ℝ}
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {m : ℕ}
    {f : (Fin m → Fin T → ℝ) → ℝ} (hf : ContinuousOn f (openHistorySet P_mat m)) :
    AEStronglyMeasurable (fun ω ↦ f (fun j : Fin m ↦ W (j.1 + 1) ω)) P := by
  have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
  have hf_pi := aestronglyMeasurable_pi_of_continuousOn hT hP hs hf
  rw [← map_prefix_eq_pi hW_unif hW_indep m] at hf_pi
  exact hf_pi.comp_aemeasurable (aemeasurable_prefix hW_unif m)

private lemma integral_comp_prefix_eq_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : 0 < T) {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P_mat) {W : ℕ → Ω → Fin T → ℝ}
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {m : ℕ}
    {f : (Fin m → Fin T → ℝ) → ℝ} (hf : ContinuousOn f (openHistorySet P_mat m)) :
    (∫ ω, f (fun j : Fin m ↦ W (j.1 + 1) ω) ∂P) =
      ∫ w, f w ∂(Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])) := by
  have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
  have hf_pi := aestronglyMeasurable_pi_of_continuousOn hT hP hs hf
  have hm := map_prefix_eq_pi hW_unif hW_indep m
  rw [← hm] at hf_pi ⊢
  exact (integral_map (aemeasurable_prefix hW_unif m) hf_pi).symm

private lemma measurableSet_inter_preimage_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {U : Set α} (hU : MeasurableSet U) {g : α → β} (hg : ContinuousOn g U)
    (y₀ : β) {K : Set β} (hK : MeasurableSet K) :
    MeasurableSet (U ∩ g ⁻¹' K) := by
  classical
  have hm : Measurable (U.piecewise g (fun _ ↦ y₀)) :=
    hg.measurable_piecewise continuous_const.continuousOn hU
  have heq : U ∩ g ⁻¹' K = U ∩ (U.piecewise g (fun _ ↦ y₀)) ⁻¹' K := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor <;> rintro ⟨hw, hg_mem⟩
    · exact ⟨hw, (Set.piecewise_eq_of_mem U g _ hw).symm ▸ hg_mem⟩
    · exact ⟨hw, (Set.piecewise_eq_of_mem U g _ hw) ▸ hg_mem⟩
  rw [heq]; exact hU.inter (hm hK)

/-- When `W 0 = w₀ ∈ quadSet P_mat` and each `W (j + 1)` is uniformly distributed on
`quadSet P_mat`, almost surely `W j ω ∈ quadSet P_mat` for all `j : ℕ`. -/
theorem ae_all_mem_quadSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {w₀ : Fin T → ℝ}
    {W : ℕ → Ω → Fin T → ℝ} (hW0 : ∀ ω, W 0 ω = w₀) (hw₀ : w₀ ∈ quadSet P_mat)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, W j ω ∈ quadSet P_mat := by
  have hae : ∀ j : ℕ, ∀ᵐ ω ∂P, W (j + 1) ω ∈ quadSet P_mat :=
    fun j ↦ ae_mem_quadSet_of_isUniform (hW_unif j)
  filter_upwards [ae_all_iff.mpr hae] with ω hω j
  rcases j with _ | j
  · exact (hW0 ω).symm ▸ hw₀
  · exact hω j

private lemma rank_eq_of_smallestSingularValue_ge {n k T : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    (hkT : k ≤ T) {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin n)}
    (ha_le : a ≤ smallestSingularValue (localFeatureMatrix φ F z)) :
    (localFeatureMatrix φ F z).rank = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.eq_zero_of_le_zero (by simpa using (localFeatureMatrix φ F z).rank_le_height)
  · exact (smallestSingularValue_pos_iff_rank_eq hk hkT _).mp (ha.trans_le ha_le)

private lemma piFinSuccAbove_last_symm_eq_snoc {m T : ℕ}
    (w_last : Fin T → ℝ) (w_pref : Fin m → Fin T → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ (Fin T → ℝ)) (Fin.last m)).symm
      (w_last, w_pref) = Fin.snoc w_pref w_last := by
  ext j; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

end PrefixProductMeasure

/-! ### Adaptive Multi-Step Consistency Tail Bounds -/

section ConsistencyTails
variable {n k T : ℕ}

private lemma pi_cumParamsHist_mem_le_pow
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P_mat) (hT : 0 < T) (hk : 0 < k) (hkT : k ≤ T)
    (hw₀ : w₀ ∈ quadSet P_mat) (hs : 0 < schurComp P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {γ : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε) (hεγ : ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖) :
    ∀ m : ℕ,
      let μ_m := Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])
      let A_m := openHistorySet P_mat m ∩ {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w}
      MeasurableSet A_m ∧ (μ_m A_m).toReal ≤ quadSetOverlapRatio P_mat (a * ε) ^ m := by
  have hProb : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
    isProbabilityMeasure_cond_quadSet hT hP hs
  have hrank0 : (localFeatureMatrix φ F z₀).rank = k :=
    rank_eq_of_smallestSingularValue_ge hkT ha
      (by simpa only [onlineTrajectory_zero] using ha_traj (fun _ ↦ w₀) rfl (fun _ ↦ hw₀) 0)
  have hA_meas : ∀ m : ℕ,
      MeasurableSet (openHistorySet P_mat m ∩
        {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w}) := by
    intro m; classical
    let U := openHistorySet P_mat m
    have hU : MeasurableSet U := measurableSet_openHistorySet P_mat m
    have heq : U ∩ {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w} =
        if γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
            (localFeatureMatrix φ F z₀)
        then ⋂ j : Fin m, (U ∩
          (fun w : Fin m → Fin T → ℝ ↦
            (γHat - γ) ᵥ* localFeatureMatrix φ F (trajHist φ F P_mat γHat w₀ z₀ w (j.1 + 1)) +
              w j) ⁻¹' quadSet P_mat)
        else ∅ := by
      split_ifs with hγ0
      · ext w; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
          Set.mem_ofPred_eq, mem_cumParamsHist_iff]
        refine ⟨fun ⟨hwU, _, hj⟩ j ↦ ⟨hwU, hj j⟩, fun hall ↦ ?_⟩
        rcases m with _ | m
        · exact ⟨mem_openHistorySet_iff.mpr fun j ↦ Fin.elim0 j, hγ0, fun j ↦ Fin.elim0 j⟩
        · exact ⟨(hall ⟨0, Nat.zero_lt_succ m⟩).1, hγ0, fun j ↦ (hall j).2⟩
      · ext w; simp [mem_cumParamsHist_iff, hγ0]
    rw [heq]; split_ifs
    · refine MeasurableSet.iInter fun j ↦ ?_
      have htraj := continuousOn_trajHist hP hT hrank0 hw₀ hstrict0 hφ (Nat.le_succ_of_le j.isLt)
      have hres : ContinuousOn (fun w : Fin m → Fin T → ℝ ↦
          (γHat - γ) ᵥ* localFeatureMatrix φ F (trajHist φ F P_mat γHat w₀ z₀ w (j.1 + 1)) +
            w j) U := by
        have hmul : Continuous (fun Φ : Matrix (Fin k) (Fin T) ℝ ↦ (γHat - γ) ᵥ* Φ) := by
          refine continuous_pi fun r ↦ ?_; simp only [Matrix.vecMul, dotProduct]; fun_prop
        exact (hmul.comp (continuous_localFeatureMatrix hφ F)).continuousOn.comp htraj
          (fun _ _ ↦ Set.mem_univ _) |>.add (continuous_apply j).continuousOn
      exact measurableSet_inter_preimage_of_continuousOn hU hres 0 (measurableSet_quadSet P_mat)
    · exact MeasurableSet.empty
  intro m; induction m with
  | zero =>
    refine ⟨hA_meas 0, ?_⟩
    rw [pow_zero]
    let μ_zero : Measure (Fin 0 → Fin T → ℝ) := Measure.pi (fun _ : Fin 0 ↦ volume[|quadSet P_mat])
    have hle1 : μ_zero
        (openHistorySet P_mat 0 ∩ {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w}) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
  | succ m ih =>
    have hAm_meas := ih.1
    have hA_succ_meas := hA_meas (m + 1)
    refine ⟨hA_succ_meas, ?_⟩
    set ν₀ : Measure (Fin T → ℝ) := volume[|quadSet P_mat]
    set μ_m := Measure.pi (fun _ : Fin m ↦ ν₀)
    set A_m := openHistorySet P_mat m ∩ {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w}
    set A_succ := openHistorySet P_mat (m + 1) ∩
      {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ (Fin T → ℝ)) (Fin.last m)
    have hemp : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 1) ↦ ν₀)) (ν₀.prod μ_m) := by
      simpa [e, μ_m] using measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ ν₀) (Fin.last m)
    have hsymm : MeasurePreserving e.symm (ν₀.prod μ_m) (Measure.pi (fun _ : Fin (m + 1) ↦ ν₀)) :=
      hemp.symm
    have hmeas_symm : MeasurableSet (e.symm ⁻¹' A_succ) :=
      hA_succ_meas.preimage e.symm.measurable
    have hEq_lint : (Measure.pi (fun _ : Fin (m + 1) ↦ ν₀)) A_succ =
        ∫⁻ w_pref, ν₀ {w_last | (w_last, w_pref) ∈ e.symm ⁻¹' A_succ} ∂μ_m := by
      rw [← hsymm.measure_preimage hA_succ_meas.nullMeasurableSet]
      exact Measure.prod_apply_symm hmeas_symm
    set η : ℝ := quadSetOverlapRatio P_mat (a * ε)
    have hη_nn : 0 ≤ η := quadSetOverlapRatio_nonneg P_mat (a * ε)
    have hslice_le : ∀ w_pref : Fin m → Fin T → ℝ,
        ν₀ {w_last | (w_last, w_pref) ∈ e.symm ⁻¹' A_succ} ≤
          A_m.indicator (fun _ ↦ ENNReal.ofReal η) w_pref := by
      intro w_pref
      by_cases hw : w_pref ∈ A_m
      · rw [Set.indicator_of_mem hw]
        have hw_open : w_pref ∈ openHistorySet P_mat m := hw.1
        set z_next := trajHist φ F P_mat γHat w₀ z₀ w_pref (m + 1)
        set Φ_next := localFeatureMatrix φ F z_next
        have hW_ext : ∀ j, extendNoiseHistory w₀ w_pref j ∈ quadSet P_mat :=
          extendNoiseHistory_mem_quadSet hw₀ fun j ↦
            openQuadSet_subset_quadSet P_mat ((mem_openHistorySet_iff.mp hw_open) j)
        have haΦ : a ≤ smallestSingularValue Φ_next := by
          dsimp only [Φ_next, z_next]; rw [trajHist_def]
          exact ha_traj (extendNoiseHistory w₀ w_pref) (extendNoiseHistory_zero w₀ w_pref)
            hW_ext (m + 1)
        have hrank_next : Φ_next.rank = k := rank_eq_of_smallestSingularValue_ge hkT ha haΦ
        have hsub : {w_last | (w_last, w_pref) ∈ e.symm ⁻¹' A_succ} ⊆
            {w_last | γ ∈ consistentParams P_mat (γHat ᵥ* Φ_next + w_last) Φ_next} := by
          intro w_last hw_last
          rw [Set.mem_ofPred_eq, Set.mem_preimage, piFinSuccAbove_last_symm_eq_snoc] at hw_last
          have hsnoc_mem : γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ (Fin.snoc w_pref w_last) :=
            hw_last.2
          rw [cumParamsHist_succ, Fin.init_snoc, Fin.snoc_last] at hsnoc_mem
          exact hsnoc_mem.2
        have hprob_step := prob_mem_consistentParams_le_quadSetOverlapRatio
          (MeasureTheory.pdf.IsUniform.cond (μ := volume) (s := quadSet P_mat))
          hP hk hrank_next ha haΦ hε hεγ
        have hfin : ν₀ {w_last | γ ∈ consistentParams P_mat (γHat ᵥ* Φ_next + w_last) Φ_next} ≠ ⊤ :=
          measure_ne_top _ _
        exact (measure_mono hsub).trans
          ((ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hprob_step))
      · rw [Set.indicator_of_notMem hw]
        have hemp_slice : {w_last | (w_last, w_pref) ∈ e.symm ⁻¹' A_succ} = ∅ := by
          ext w_last
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Set.mem_preimage]
          change e.symm (w_last, w_pref) ∉ A_succ
          dsimp only [e]; rw [piFinSuccAbove_last_symm_eq_snoc]
          rintro ⟨hopen, hmem⟩
          rw [snoc_mem_openHistorySet_iff] at hopen
          rw [Set.mem_ofPred_eq, cumParamsHist_succ, Fin.init_snoc] at hmem
          exact hw ⟨hopen.1, hmem.1⟩
        rw [hemp_slice, measure_empty]
    have hle_lint : (Measure.pi (fun _ : Fin (m + 1) ↦ ν₀)) A_succ ≤
        ENNReal.ofReal η * μ_m A_m := by
      rw [hEq_lint]
      calc ∫⁻ w_pref, ν₀ {w_last | (w_last, w_pref) ∈ e.symm ⁻¹' A_succ} ∂μ_m
          ≤ ∫⁻ w_pref, A_m.indicator (fun _ ↦ ENNReal.ofReal η) w_pref ∂μ_m :=
            lintegral_mono hslice_le
        _ = ENNReal.ofReal η * μ_m A_m := lintegral_indicator_const hAm_meas _
    have htoReal : ((Measure.pi (fun _ : Fin (m + 1) ↦ ν₀)) A_succ).toReal ≤
        η * (μ_m A_m).toReal := by
      calc ((Measure.pi (fun _ : Fin (m + 1) ↦ ν₀)) A_succ).toReal
          ≤ (ENNReal.ofReal η * μ_m A_m).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
              hle_lint
        _ = η * (μ_m A_m).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη_nn]
    exact htoReal.trans (by
      calc η * (μ_m A_m).toReal ≤ η * η ^ m := mul_le_mul_of_nonneg_left ih.2 hη_nn
        _ = η ^ (m + 1) := (pow_succ' η m).symm)

/-- **Adaptive multi-step consistency tail bound**: along the causal online trajectory starting at
`z₀`, under independent uniform disturbances on `quadSet P_mat` and uniform trajectory-wide
excitation `a ≤ σ_-(Φ^F(z_m))` (`0 < a`), any parameter `γ` at Euclidean distance at least `ε > 0`
from `γHat` remains consistent through step `m` with probability at most
`quadSetOverlapRatio P_mat (a * ε) ^ m`. -/
theorem prob_mem_cumConsistentParams_le_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {γ : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε) (hεγ : ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖) (m : ℕ) :
    (P {ω | γ ∈ cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m}).toReal ≤
      quadSetOverlapRatio P_mat (a * ε) ^ m := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exfalso; have h0 : WithLp.toLp 2 (γ - γHat) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero] at hεγ; linarith
    · exact hk_pos
  have hkT : k ≤ T := by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width
  have hT : 0 < T := hk.trans_le hkT
  have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
  by_cases hs0 : 0 < schurComp (regressionMatrix P_mat
      (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀) (localFeatureMatrix φ F z₀))
  · have hφ : ∀ i, Continuous (φ i) := continuous_basis_of_schurComp_pos hP hrank0 hstrict0 hs0
    obtain ⟨hAm_meas, hAm_le⟩ := pi_cumParamsHist_mem_le_pow hP hT hk hkT hw₀ hs hstrict0 hφ ha
      ha_traj hε hεγ m
    let pref : Ω → Fin m → Fin T → ℝ := fun ω j ↦ W (j.1 + 1) ω
    let E_ev : Set Ω := {ω | γ ∈ cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m}
    let A_m := openHistorySet P_mat m ∩ {w | γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w}
    have hae_open := ae_mem_openHistorySet_P hT hP hW_unif hW_indep m
    have hnull : P {ω | pref ω ∉ openHistorySet P_mat m} = 0 := ae_iff.mp hae_open
    have hsub : E_ev ⊆ pref ⁻¹' A_m ∪ {ω | pref ω ∉ openHistorySet P_mat m} := by
      intro ω hω
      by_cases hopen : pref ω ∈ openHistorySet P_mat m
      · left; refine ⟨hopen, ?_⟩
        change γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ (fun j : Fin m ↦ W (j.1 + 1) ω)
        rw [cumParamsHist_eq_cumConsistentParams φ F P_mat γHat z₀ (W := fun j ↦ W j ω) (hW0 ω) m]
        exact hω
      · exact Or.inr hopen
    have hP_le : P E_ev ≤
        (Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])) A_m := by
      calc P E_ev ≤ P (pref ⁻¹' A_m) + P {ω | pref ω ∉ openHistorySet P_mat m} :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ = P (pref ⁻¹' A_m) := by rw [hnull, add_zero]
        _ = (P.map pref) A_m :=
            (Measure.map_apply_of_aemeasurable (aemeasurable_prefix hW_unif m) hAm_meas).symm
        _ = (Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])) A_m := by
            rw [map_prefix_eq_pi hW_unif hW_indep m]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hP_le).trans hAm_le
  · push Not at hs0
    have hsing : consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
        (localFeatureMatrix φ F z₀) = {γHat} :=
      consistentParams_eq_singleton_of_schurComp_nonpos hP hrank0 hw₀ hs0
    have hemp : {ω | γ ∈ cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hγ_mem
      have h0 : γ ∈ stepConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) 0 :=
        cumConsistentParams_subset_zero _ _ _ _ _ _ m hγ_mem
      rw [stepConsistentParams_def, stepMeasurement_def, onlineTrajectory_zero, hW0 ω, hsing,
        Set.mem_singleton_iff] at h0
      subst h0; simp at hεγ; linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero]
    exact pow_nonneg (quadSetOverlapRatio_nonneg _ _) m

/-- Geometric decay to `0` of the survival probability for any parameter `γ` with
`ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖` (`0 < ε`). -/
theorem prob_mem_cumConsistentParams_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {γ : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε) (hεγ : ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖) :
    Tendsto (fun m ↦ (P {ω | γ ∈ cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m}).toReal)
      atTop (𝓝 0) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exfalso; have h0 : WithLp.toLp 2 (γ - γHat) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero] at hεγ; linarith
    · exact hk_pos
  have hT : 0 < T := hk.trans_le (by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width)
  have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
  have hη_lt : quadSetOverlapRatio P_mat (a * ε) < 1 :=
    quadSetOverlapRatio_lt_one hT hP hs (mul_pos ha hε)
  have hη_nn : 0 ≤ quadSetOverlapRatio P_mat (a * ε) := quadSetOverlapRatio_nonneg P_mat (a * ε)
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (fun m ↦ prob_mem_cumConsistentParams_le_pow hP hrank0 hw₀ hstrict0 hW0 hW_unif hW_indep
      ha ha_traj hε hεγ m)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hη_nn hη_lt)

end ConsistencyTails

/-! ### Mean-Width Contraction, Ball Concentration, and Almost-Sure Parameter Collapse -/

section BallConcentrationAndCollapse
variable {n k T : ℕ}

private lemma summable_pi_bad_history_of_pos
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    (hP : IsNoiseMatrix P_mat) (hT : 0 < T) (hk : 0 < k) (hkT : k ≤ T)
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat) (hs : 0 < schurComp P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hφ : ∀ i, Continuous (φ i)) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {ε : ℝ} (hε : 0 < ε) :
    let ν₀ : Measure (Fin T → ℝ) := volume[|quadSet P_mat]
    let μ := fun m : ℕ ↦ Measure.pi (fun _ : Fin m ↦ ν₀)
    let Bad := fun m : ℕ ↦ openHistorySet P_mat m ∩
      {w | ∃ γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w, ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖}
    (∀ m, MeasurableSet (Bad m)) ∧ Summable (fun m ↦ ((μ m) (Bad m)).toReal) := by
  intro ν₀ μ Bad
  have : IsProbabilityMeasure ν₀ := isProbabilityMeasure_cond_quadSet hT hP hs
  have ha0 : a ≤ smallestSingularValue (localFeatureMatrix φ F z₀) := by
    simpa only [onlineTrajectory_zero] using ha_traj (fun _ ↦ w₀) rfl (fun _ ↦ hw₀) 0
  set R₀ : ℝ := paramRadiusBound P_mat a
  have hR₀ : 0 ≤ R₀ := paramRadiusBound_nonneg P_mat a
  have hR₀_bound : ∀ (m : ℕ) (w : Fin m → Fin T → ℝ) (γ : Fin k → ℝ),
      γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w → ‖WithLp.toLp 2 (γ - γHat)‖ ≤ R₀ := by
    intro m w γ hγ
    exact norm_sub_le_paramRadiusBound hP ha hrank0 ha0 hw₀ (mem_cumParamsHist_iff.mp hγ).1
  have hBad_eq : ∀ m : ℕ, Bad m = openHistorySet P_mat m ∩
      {w | ε ≤ sSup ((fun γ ↦ ‖WithLp.toLp 2 (γ - γHat)‖) ''
        cumParamsHist φ F P_mat γHat w₀ z₀ w)} := by
    intro m; ext w; simp only [Bad, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hw_open ↦ ?_
    have hK_ne : (cumParamsHist φ F P_mat γHat w₀ z₀ w).Nonempty :=
      cumParamsHist_nonempty γHat hw₀ z₀ hw_open
    have hK_comp : IsCompact (cumParamsHist φ F P_mat γHat w₀ z₀ w) :=
      isCompact_cumParamsHist γHat hP hw₀ hrank0 w
    have hg_cont : Continuous (fun γ : Fin k → ℝ ↦ ‖WithLp.toLp 2 (γ - γHat)‖) :=
      continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const))
    constructor
    · rintro ⟨γ, hγ, hγε⟩
      exact hγε.trans (le_csSup (hK_comp.image hg_cont).bddAbove ⟨γ, hγ, rfl⟩)
    · intro hs_le
      obtain ⟨γ, hγ, hγ_eq⟩ := (hK_comp.image hg_cont).sSup_mem (hK_ne.image _)
      dsimp only at hγ_eq
      exact ⟨γ, hγ, hγ_eq ▸ hs_le⟩
  have hBad_meas : ∀ m : ℕ, MeasurableSet (Bad m) := by
    intro m; rw [hBad_eq m]
    exact measurableSet_inter_preimage_of_continuousOn (measurableSet_openHistorySet P_mat m)
      (continuousOn_maxDist_cumParamsHist (m := m) hP hT hrank0 hw₀ hstrict0 hφ) 0
      isClosed_Ici.measurableSet
  obtain ⟨p₀, hp₀, d₀, hd₀, hdrop⟩ := exists_good_event_meanWidth_drop hk hP hs ha hR₀ hε
  let MW : (m : ℕ) → (Fin m → Fin T → ℝ) → ℝ :=
    fun m w ↦ meanWidth (shiftedParamSet γHat (cumParamsHist φ F P_mat γHat w₀ z₀ w))
  have hMW_cont : ∀ m, ContinuousOn (MW m) (openHistorySet P_mat m) :=
    fun m ↦ continuousOn_meanWidth_cumParamsHist hP hT hrank0 hw₀ hstrict0 hφ
  have hMW_bounds : ∀ m w, w ∈ openHistorySet P_mat m → 0 ≤ MW m w ∧ MW m w ≤ R₀ := by
    intro m w hw
    have hW_ext : ∀ r, extendNoiseHistory w₀ w r ∈ quadSet P_mat :=
      extendNoiseHistory_mem_quadSet hw₀ fun j ↦
        openQuadSet_subset_quadSet P_mat ((mem_openHistorySet_iff.mp hw) j)
    have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈
        shiftedParamSet γHat (cumParamsHist φ F P_mat γHat w₀ z₀ w) := by
      refine zero_mem_shiftedParamSet ?_
      rw [cumParamsHist_def]; exact trueParam_mem_cumConsistentParams γHat _ fun r _ ↦ hW_ext r
    have hball : shiftedParamSet γHat (cumParamsHist φ F P_mat γHat w₀ z₀ w) ⊆ closedBall 0 R₀ :=
      shiftedParamSet_subset_closedBall (hR₀_bound m w)
    exact ⟨meanWidth_nonneg h0 (Metric.isBounded_closedBall.subset hball),
      meanWidth_le_of_subset_closedBall h0 hball⟩
  have hMW_int : ∀ m, Integrable (MW m) (μ m) := fun m ↦ by
    refine Integrable.of_bound (aestronglyMeasurable_pi_of_continuousOn hT hP hs (hMW_cont m)) R₀ ?_
    filter_upwards [ae_mem_openHistorySet_pi hT hP hs m] with w hw
    rw [Real.norm_of_nonneg (hMW_bounds m w hw).1]
    exact (hMW_bounds m w hw).2
  have hstep : ∀ m, (d₀ * p₀) * ((μ m) (Bad m)).toReal ≤
      (∫ w, MW m w ∂(μ m)) - ∫ w, MW (m + 1) w ∂(μ (m + 1)) := by
    intro m
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ (Fin T → ℝ)) (Fin.last m)
    have hemp : MeasurePreserving e (μ (m + 1)) (ν₀.prod (μ m)) := by
      simpa [e, μ] using measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ ν₀) (Fin.last m)
    have hsymm : MeasurePreserving e.symm (ν₀.prod (μ m)) (μ (m + 1)) := hemp.symm
    have he_symm : ∀ p : (Fin T → ℝ) × (Fin m → Fin T → ℝ), e.symm p = Fin.snoc p.2 p.1 :=
      fun p ↦ piFinSuccAbove_last_symm_eq_snoc p.1 p.2
    have hint_prod : Integrable (fun p : (Fin T → ℝ) × (Fin m → Fin T → ℝ) ↦
        MW (m + 1) (e.symm p)) (ν₀.prod (μ m)) :=
      hsymm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr (hMW_int (m + 1))
    have hFubini : (∫ w, MW (m + 1) w ∂(μ (m + 1))) =
        ∫ w_pref, (∫ w_last, MW (m + 1) (Fin.snoc w_pref w_last) ∂ν₀) ∂(μ m) := by
      rw [← hsymm.integral_comp', integral_prod_symm _ hint_prod]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w_pref ↦
        integral_congr_ae (Filter.Eventually.of_forall fun w_last ↦
          congrArg (MW (m + 1)) (he_symm (w_last, w_pref))))
    have hae_open_last : ∀ᵐ w_last ∂ν₀, w_last ∈ openQuadSet P_mat := by
      have : IsProbabilityMeasure (volume[|quadSet P_mat]) :=
        isProbabilityMeasure_cond_quadSet hT hP hs
      exact ae_mem_openQuadSet_of_isUniform hT hP
        (MeasureTheory.pdf.IsUniform.cond (μ := volume) (s := quadSet P_mat))
    have hinner_int : ∀ w_pref ∈ openHistorySet P_mat m,
        Integrable (fun w_last ↦ MW (m + 1) (Fin.snoc w_pref w_last)) ν₀ := by
      intro w_pref hw_pref
      have hsnoc_cont : Continuous
          (fun w_last : Fin T → ℝ ↦ (Fin.snoc w_pref w_last : Fin (m + 1) → Fin T → ℝ)) :=
        continuous_pi fun j ↦ by
          rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
          · simpa only [Fin.snoc_castSucc] using continuous_const
          · simpa only [Fin.snoc_last] using continuous_id'
      have hcont_on : ContinuousOn (fun w_last ↦ MW (m + 1) (Fin.snoc w_pref w_last))
          (openQuadSet P_mat) :=
        (hMW_cont (m + 1)).comp hsnoc_cont.continuousOn
          fun w_last hw_last ↦ snoc_mem_openHistorySet_iff.mpr ⟨hw_pref, hw_last⟩
      have haes : AEStronglyMeasurable (fun w_last ↦ MW (m + 1) (Fin.snoc w_pref w_last)) ν₀ := by
        rw [← Measure.restrict_eq_self_of_ae_mem hae_open_last]
        exact hcont_on.aestronglyMeasurable (measurableSet_openQuadSet P_mat)
      refine Integrable.of_bound haes R₀ ?_
      filter_upwards [hae_open_last] with w_last hw_last
      have hbd := hMW_bounds (m + 1) (Fin.snoc w_pref w_last)
        (snoc_mem_openHistorySet_iff.mpr ⟨hw_pref, hw_last⟩)
      rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
    have hdrop_ae : ∀ᵐ w_pref ∂(μ m),
        (∫ w_last, MW (m + 1) (Fin.snoc w_pref w_last) ∂ν₀) ≤
          MW m w_pref - (d₀ * p₀) * ((Bad m).indicator (fun _ ↦ (1 : ℝ)) w_pref) := by
      filter_upwards [ae_mem_openHistorySet_pi hT hP hs m] with w_pref hw_pref
      have hW_ext : ∀ r, extendNoiseHistory w₀ w_pref r ∈ quadSet P_mat :=
        extendNoiseHistory_mem_quadSet hw₀ fun j ↦
          openQuadSet_subset_quadSet P_mat ((mem_openHistorySet_iff.mp hw_pref) j)
      have hΓ_comp : IsCompact (cumParamsHist φ F P_mat γHat w₀ z₀ w_pref) :=
        isCompact_cumParamsHist γHat hP hw₀ hrank0 w_pref
      have hΓ_conv : Convex ℝ (cumParamsHist φ F P_mat γHat w₀ z₀ w_pref) := by
        rw [cumParamsHist_def]
        exact convex_cumConsistentParams φ F hP γHat _ _ m
      have hγHat_mem : γHat ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w_pref := by
        rw [cumParamsHist_def]; exact trueParam_mem_cumConsistentParams γHat _ fun r _ ↦ hW_ext r
      have hbdd_pref : Bornology.IsBounded
          (shiftedParamSet γHat (cumParamsHist φ F P_mat γHat w₀ z₀ w_pref)) :=
        (isCompact_shiftedParamSet γHat hΓ_comp).isBounded
      have hmono_all : ∀ w_last ∈ openQuadSet P_mat,
          MW (m + 1) (Fin.snoc w_pref w_last) ≤ MW m w_pref := by
        intro w_last hw_last
        refine meanWidth_mono (zero_mem_shiftedParamSet ?_) ?_ hbdd_pref
        · rw [cumParamsHist_def]
          exact trueParam_mem_cumConsistentParams γHat _ fun r _ ↦
            extendNoiseHistory_mem_quadSet hw₀
              (fun j ↦ openQuadSet_subset_quadSet P_mat
                ((mem_openHistorySet_iff.mp (snoc_mem_openHistorySet_iff.mpr ⟨hw_pref, hw_last⟩))
                  j)) r
        · intro x hx; rw [mem_shiftedParamSet_iff] at hx ⊢
          have hsub : cumParamsHist φ F P_mat γHat w₀ z₀ (Fin.snoc w_pref w_last) ⊆
              cumParamsHist φ F P_mat γHat w₀ z₀ w_pref := by
            rw [cumParamsHist_succ, Fin.init_snoc]; exact Set.inter_subset_left
          exact hsub hx
      by_cases hbad : w_pref ∈ Bad m
      · rw [Set.indicator_of_mem hbad]
        have haΦ : a ≤ smallestSingularValue
            (localFeatureMatrix φ F (trajHist φ F P_mat γHat w₀ z₀ w_pref (m + 1))) := by
          rw [trajHist_def]
          exact ha_traj (extendNoiseHistory w₀ w_pref) (extendNoiseHistory_zero w₀ w_pref)
            hW_ext (m + 1)
        have hrank_next := rank_eq_of_smallestSingularValue_ge hkT ha haΦ
        obtain ⟨hnoninc, E_good, hE_sub, hE_meas, hpE, hdropE⟩ := hdrop γHat
          (cumParamsHist φ F P_mat γHat w₀ z₀ w_pref) hΓ_comp hΓ_conv hγHat_mem
          (hR₀_bound m w_pref) hbad.2
          (localFeatureMatrix φ F (trajHist φ F P_mat γHat w₀ z₀ w_pref (m + 1))) hrank_next haΦ
        have hint_rhs : Integrable
            (fun w_last ↦ MW m w_pref - E_good.indicator (fun _ ↦ d₀) w_last) ν₀ :=
          (integrable_const _).sub ((integrable_const d₀).indicator hE_meas)
        have hpt : ∀ᵐ w_last ∂ν₀,
            MW (m + 1) (Fin.snoc w_pref w_last) ≤
              MW m w_pref - E_good.indicator (fun _ ↦ d₀) w_last := by
          filter_upwards [hae_open_last] with w_last hw_last
          have hsnoc_eq : cumParamsHist φ F P_mat γHat w₀ z₀ (Fin.snoc w_pref w_last) =
              cumParamsHist φ F P_mat γHat w₀ z₀ w_pref ∩
                consistentParams P_mat
                  (γHat ᵥ* localFeatureMatrix φ F (trajHist φ F P_mat γHat w₀ z₀ w_pref (m + 1)) +
                    w_last)
                  (localFeatureMatrix φ F (trajHist φ F P_mat γHat w₀ z₀ w_pref (m + 1))) := by
            rw [cumParamsHist_succ, Fin.init_snoc, Fin.snoc_last]
          by_cases hw_good : w_last ∈ E_good
          · rw [Set.indicator_of_mem hw_good]
            have h1 := hdropE w_last hw_good
            dsimp only [MW]; rw [hsnoc_eq]; linarith
          · rw [Set.indicator_of_notMem hw_good, sub_zero]
            exact hmono_all w_last hw_last
        have hint_le := integral_mono_ae (hinner_int w_pref hw_pref) hint_rhs hpt
        rw [integral_sub (integrable_const _) ((integrable_const d₀).indicator hE_meas),
          integral_const, probReal_univ, one_smul, integral_indicator hE_meas,
          setIntegral_const, smul_eq_mul, measureReal_def, mul_comm _ d₀] at hint_le
        have hdp : d₀ * p₀ ≤ d₀ * (ν₀ E_good).toReal :=
          mul_le_mul_of_nonneg_left hpE hd₀.le
        linarith
      · rw [Set.indicator_of_notMem hbad, mul_zero, sub_zero]
        have hpt : ∀ᵐ w_last ∂ν₀, MW (m + 1) (Fin.snoc w_pref w_last) ≤ MW m w_pref := by
          filter_upwards [hae_open_last] with w_last hw_last; exact hmono_all w_last hw_last
        have hint_le := integral_mono_ae (hinner_int w_pref hw_pref) (integrable_const _) hpt
        simpa [probReal_univ] using hint_le
    have houter_int_lhs :
        Integrable (fun w_pref ↦ ∫ w_last, MW (m + 1) (Fin.snoc w_pref w_last) ∂ν₀) (μ m) := by
      have hint_snoc : Integrable (fun p : (Fin T → ℝ) × (Fin m → Fin T → ℝ) ↦
          MW (m + 1) (Fin.snoc p.2 p.1)) (ν₀.prod (μ m)) :=
        hint_prod.congr (Filter.Eventually.of_forall fun p ↦ congrArg (MW (m + 1)) (he_symm p))
      exact hint_snoc.integral_prod_right
    have hint_rhs :
        Integrable (fun w_pref ↦ MW m w_pref -
          (d₀ * p₀) * ((Bad m).indicator (fun _ ↦ (1 : ℝ)) w_pref)) (μ m) :=
      (hMW_int m).sub (((integrable_const (1 : ℝ)).indicator (hBad_meas m)).const_mul (d₀ * p₀))
    have hfin := integral_mono_ae houter_int_lhs hint_rhs hdrop_ae
    rw [← hFubini, integral_sub (hMW_int m)
        (((integrable_const (1 : ℝ)).indicator (hBad_meas m)).const_mul (d₀ * p₀)),
      integral_const_mul, integral_indicator (hBad_meas m), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def] at hfin
    linarith
  refine ⟨hBad_meas, ?_⟩
  have hsum_le : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((μ m) (Bad m)).toReal ≤ R₀ / (d₀ * p₀) := by
    intro M
    have hdp_pos : 0 < d₀ * p₀ := mul_pos hd₀ hp₀
    have hmul : (d₀ * p₀) * ∑ m ∈ Finset.range M, ((μ m) (Bad m)).toReal ≤ R₀ := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.range M, (d₀ * p₀) * ((μ m) (Bad m)).toReal
          ≤ ∑ m ∈ Finset.range M, ((∫ w, MW m w ∂(μ m)) - ∫ w, MW (m + 1) w ∂(μ (m + 1))) :=
            Finset.sum_le_sum fun m _ ↦ hstep m
        _ = (∫ w, MW 0 w ∂(μ 0)) - ∫ w, MW M w ∂(μ M) :=
            Finset.sum_range_sub' (fun m ↦ ∫ w, MW m w ∂(μ m)) M
        _ ≤ R₀ - 0 := by
            refine sub_le_sub ?_ ?_
            · have hle : ∀ᵐ w ∂(μ 0), MW 0 w ≤ R₀ := by
                filter_upwards [ae_mem_openHistorySet_pi hT hP hs 0] with w hw
                exact (hMW_bounds 0 w hw).2
              simpa [probReal_univ] using
                integral_mono_ae (hMW_int 0) (integrable_const R₀) hle
            · refine integral_nonneg_of_ae ?_
              filter_upwards [ae_mem_openHistorySet_pi hT hP hs M] with w hw
              exact (hMW_bounds M w hw).1
        _ = R₀ := sub_zero _
    exact (le_div_iff₀' hdp_pos).mpr hmul
  exact summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg) hsum_le

private lemma shiftedParamSet_subset_closedBall_of_mem_good
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Fin T → ℝ}
    (hW0 : W 0 = w₀) {ε : ℝ} {m : ℕ}
    (hmem : (fun j : Fin m ↦ W (j.1 + 1)) ∈ openHistorySet P_mat m \
      (openHistorySet P_mat m ∩
        {w | ∃ γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w, ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖})) :
    shiftedParamSet γHat
      (cumConsistentParams φ F P_mat γHat (onlineTrajectory φ F P_mat γHat W z₀) W m) ⊆
      closedBall 0 ε := by
  obtain ⟨hopen, hnot⟩ := hmem
  intro x hx
  rw [mem_closedBall_zero_iff]
  rw [mem_shiftedParamSet_iff] at hx
  set γ := x.ofLp + γHat
  have hx_eq : x = WithLp.toLp 2 (γ - γHat) := by ext i; simp [γ]
  rw [← cumParamsHist_eq_cumConsistentParams φ F P_mat γHat z₀ hW0 m] at hx
  by_contra hgt
  push Not at hgt
  exact hnot ⟨hopen, γ, hx, by rw [← hx_eq]; exact hgt.le⟩

/-- **Convergence in probability of shifted parameter-ball containment**: under persistent
trajectory-wide singular-value excitation, `P(shiftedParamSet γHat Γ_m ⊆ closedBall 0 ε) → 1` for
every `ε > 0`. -/
theorem prob_shiftedParamSet_subset_closedBall_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P {ω | shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
      closedBall 0 ε}).toReal) atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr fun m ↦ ?_
    have heq : {ω | shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 0)) ε} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rintro x _; rw [Subsingleton.elim x 0]; exact mem_closedBall_self hε.le
    rw [heq, measure_univ, ENNReal.toReal_one]
  · have hkT : k ≤ T := by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width
    have hT : 0 < T := hk.trans_le hkT
    have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
    by_cases hs0 : 0 < schurComp (regressionMatrix P_mat
        (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀) (localFeatureMatrix φ F z₀))
    · have hφ : ∀ i, Continuous (φ i) := continuous_basis_of_schurComp_pos hP hrank0 hstrict0 hs0
      obtain ⟨hBad_meas, hBad_sum⟩ := summable_pi_bad_history_of_pos hP hT hk hkT hrank0 hw₀ hs
        hstrict0 hφ ha ha_traj hε
      let μ := fun m : ℕ ↦ Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])
      let Bad := fun m : ℕ ↦ openHistorySet P_mat m ∩
        {w | ∃ γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w, ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖}
      have htend0 : Tendsto (fun m ↦ 1 - ((μ m) (Bad m)).toReal) atTop (𝓝 1) := by
        dsimp only [μ, Bad]
        simpa using tendsto_const_nhds.sub hBad_sum.tendsto_atTop_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend0 tendsto_const_nhds (fun m ↦ ?_)
        (fun m ↦ ?_)
      · let Good := openHistorySet P_mat m \ Bad m
        have hGood_meas : MeasurableSet Good :=
          (measurableSet_openHistorySet P_mat m).diff (hBad_meas m)
        let pref : Ω → Fin m → Fin T → ℝ := fun ω j ↦ W (j.1 + 1) ω
        have hGood_sub : pref ⁻¹' Good ⊆ {ω | shiftedParamSet γHat
            (cumConsistentParams φ F P_mat γHat
              (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
            closedBall 0 ε} := fun ω hω ↦
          shiftedParamSet_subset_closedBall_of_mem_good (hW0 ω) hω
        have hBad_sub : Bad m ⊆ openHistorySet P_mat m := Set.inter_subset_left
        have hGood_prob : 1 - ((μ m) (Bad m)).toReal = ((μ m) Good).toReal := by
          have hopen1 : ((μ m) (openHistorySet P_mat m)).toReal = 1 := by
            rw [pi_openHistorySet_eq_one hT hP hs m, ENNReal.toReal_one]
          rw [← hopen1, ← ENNReal.toReal_sub_of_le (measure_mono hBad_sub) (measure_ne_top _ _),
            measure_sdiff hBad_sub (hBad_meas m).nullMeasurableSet (measure_ne_top _ _)]
        have hmap_Good : (μ m) Good = P (pref ⁻¹' Good) := by
          dsimp only [μ]
          rw [← map_prefix_eq_pi hW_unif hW_indep m,
            Measure.map_apply_of_aemeasurable (aemeasurable_prefix hW_unif m) hGood_meas]
        rw [hGood_prob, hmap_Good]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hGood_sub)
      · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [measure_univ] using prob_le_one)
    · push Not at hs0
      have hsing : consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
          (localFeatureMatrix φ F z₀) = {γHat} :=
        consistentParams_eq_singleton_of_schurComp_nonpos hP hrank0 hw₀ hs0
      refine tendsto_const_nhds.congr fun m ↦ ?_
      have heq : {ω | shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
          closedBall 0 ε} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro x hx; rw [mem_shiftedParamSet_iff] at hx
        have h0 : x.ofLp + γHat ∈ stepConsistentParams φ F P_mat γHat
            (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) 0 :=
          cumConsistentParams_subset_zero _ _ _ _ _ _ m hx
        rw [stepConsistentParams_def, stepMeasurement_def, onlineTrajectory_zero, hW0 ω, hsing,
          Set.mem_singleton_iff] at h0
        have hx0 : x = 0 := by ext i; have := congrFun h0 i; simp at this; simp [this]
        rw [hx0]; exact mem_closedBall_self hε.le
      rw [heq, measure_univ, ENNReal.toReal_one]

/-- **Convergence in probability of parameter-set ball containment**: for every `ε > 0`,
`P(Γ₀ ∩ ⋯ ∩ Γ_m ⊆ closedBall γHat ε) → 1`. -/
theorem prob_cumConsistentParams_subset_closedBall_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P {ω | cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m ⊆
      closedBall γHat ε}).toReal) atTop (𝓝 1) := by
  have hshift := prob_shiftedParamSet_subset_closedBall_tendsto_one hP hrank0 hw₀ hstrict0 hW0
    hW_unif hW_indep ha ha_traj hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hshift tendsto_const_nhds (fun m ↦ ?_)
    (fun m ↦ ?_)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω γ hγ ↦ ?_)
    have hmem_shift : WithLp.toLp 2 (γ - γHat) ∈ shiftedParamSet γHat
        (cumConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) :=
      mem_shiftedParamSet_iff.mpr ((sub_add_cancel γ γHat).symm ▸ hγ)
    have hnorm := mem_closedBall_zero_iff.mp (hω hmem_shift)
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hε.le]
    intro i
    have hpi : |γ i - γHat i| ≤ ‖WithLp.toLp 2 (γ - γHat)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (γ - γHat)) i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hpi.trans hnorm
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [measure_univ] using prob_le_one)

/-- Arbitrary-run variant of `prob_cumConsistentParams_subset_closedBall_tendsto_one` for any
process `z` satisfying `IsOnlineOptimizationRun` when `0 ∈ interior (conv F)`. -/
theorem prob_cumConsistentParams_subset_closedBall_tendsto_one_along_trajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    (hrun : ∀ᵐ ω ∂P, IsOnlineOptimizationRun φ F P_mat γHat (fun j ↦ W j ω) z₀ (z ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (P {ω | cumConsistentParams φ F P_mat γHat
      (z ω) (fun j ↦ W j ω) m ⊆ closedBall γHat ε}).toReal) atTop (𝓝 1) := by
  have hae_eq : ∀ᵐ ω ∂P, z ω = onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀ := by
    filter_upwards [hrun, ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hω hW
    exact eq_onlineTrajectory_of_isOnlineOptimizationRun hP hF hrank0 hW
      (by simpa only [hW0 ω] using hstrict0) hω
  have hcongr : ∀ m : ℕ, P {ω | cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m ⊆
        closedBall γHat ε} =
      P {ω | cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m ⊆
        closedBall γHat ε} := by
    intro m; refine measure_congr ?_
    filter_upwards [hae_eq] with ω hω
    rw [hω]
  simp_rw [hcongr]
  exact prob_cumConsistentParams_subset_closedBall_tendsto_one hP hrank0 hw₀ hstrict0 hW0
    hW_unif hW_indep ha ha_traj hε

/-- **Almost-sure eventual ball concentration**: for every `ε > 0`, almost surely there exists a
step `m` at which `shiftedParamSet γHat Γ_m ⊆ closedBall 0 ε`. -/
theorem ae_shiftedParamSet_eventually_subset_closedBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ m, shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
      (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
      closedBall 0 ε := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · filter_upwards with ω; refine ⟨0, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0]; exact mem_closedBall_self hε.le
  · have hkT : k ≤ T := by simpa [hrank0] using (localFeatureMatrix φ F z₀).rank_le_width
    have hT : 0 < T := hk.trans_le hkT
    have hs : 0 < schurComp P_mat := schurComp_pos_of_isUniform_quadSet hT hP (hW_unif 0)
    by_cases hs0 : 0 < schurComp (regressionMatrix P_mat
        (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀) (localFeatureMatrix φ F z₀))
    · have hφ : ∀ i, Continuous (φ i) := continuous_basis_of_schurComp_pos hP hrank0 hstrict0 hs0
      obtain ⟨hBad_meas, hBad_sum⟩ := summable_pi_bad_history_of_pos hP hT hk hkT hrank0 hw₀ hs
        hstrict0 hφ ha ha_traj hε
      let μ := fun m : ℕ ↦ Measure.pi (fun _ : Fin m ↦ volume[|quadSet P_mat])
      let Bad := fun m : ℕ ↦ openHistorySet P_mat m ∩
        {w | ∃ γ ∈ cumParamsHist φ F P_mat γHat w₀ z₀ w, ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖}
      let pref : (m : ℕ) → Ω → Fin m → Fin T → ℝ := fun m ω j ↦ W (j.1 + 1) ω
      let Good := fun m : ℕ ↦ openHistorySet P_mat m \ Bad m
      have hGood_meas : ∀ m, MeasurableSet (Good m) :=
        fun m ↦ (measurableSet_openHistorySet P_mat m).diff (hBad_meas m)
      have hp_aem : ∀ m : ℕ, AEMeasurable (pref m) P := fun m ↦ aemeasurable_prefix hW_unif m
      let mk : (m : ℕ) → Ω → Fin m → Fin T → ℝ := fun m ↦ (hp_aem m).mk (pref m)
      have hmk_meas : ∀ m, Measurable (mk m) := fun m ↦ (hp_aem m).measurable_mk
      have hmk_ae : ∀ m, pref m =ᵐ[P] mk m := fun m ↦ (hp_aem m).ae_eq_mk
      have hP_mk : ∀ m, P (mk m ⁻¹' Good m) = (μ m) (Good m) := fun m ↦ by
        rw [← Measure.map_apply (hmk_meas m) (hGood_meas m),
          Measure.map_congr (hmk_ae m).symm, map_prefix_eq_pi hW_unif hW_indep m]
      have htend : Tendsto (fun m ↦ (P (mk m ⁻¹' Good m)).toReal) atTop (𝓝 1) := by
        have hBad_sub : ∀ m, Bad m ⊆ openHistorySet P_mat m := fun _ ↦ Set.inter_subset_left
        have heq : ∀ m, (P (mk m ⁻¹' Good m)).toReal = 1 - ((μ m) (Bad m)).toReal := fun m ↦ by
          rw [hP_mk m]
          have hopen1 : ((μ m) (openHistorySet P_mat m)).toReal = 1 := by
            rw [pi_openHistorySet_eq_one hT hP hs m, ENNReal.toReal_one]
          rw [← hopen1, ← ENNReal.toReal_sub_of_le (measure_mono (hBad_sub m))
              (measure_ne_top _ _),
            measure_sdiff (hBad_sub m) (hBad_meas m).nullMeasurableSet (measure_ne_top _ _)]
        simp_rw [heq]; dsimp only [μ, Bad]
        simpa using tendsto_const_nhds.sub hBad_sum.tendsto_atTop_zero
      let S : Set Ω := ⋃ m : ℕ, mk m ⁻¹' Good m
      have hS_meas : MeasurableSet S :=
        MeasurableSet.iUnion fun m ↦ (hGood_meas m).preimage (hmk_meas m)
      have hS_compl_le : ∀ m : ℕ, (P Sᶜ).toReal ≤ 1 - (P (mk m ⁻¹' Good m)).toReal := fun m ↦ by
        have hsub : Sᶜ ⊆ (mk m ⁻¹' Good m)ᶜ :=
          Set.compl_subset_compl.mpr (Set.subset_iUnion (fun r : ℕ ↦ mk r ⁻¹' Good r) m)
        have hle : (P Sᶜ).toReal ≤ (P (mk m ⁻¹' Good m)ᶜ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        have hc : (P (mk m ⁻¹' Good m)ᶜ).toReal = 1 - (P (mk m ⁻¹' Good m)).toReal := by
          rw [measure_compl ((hGood_meas m).preimage (hmk_meas m)) (measure_ne_top _ _),
            ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
            measure_univ, ENNReal.toReal_one]
        exact hle.trans_eq hc
      have htend_diff : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (P (mk m ⁻¹' Good m)).toReal)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend
      have hS_toReal_zero : (P Sᶜ).toReal = 0 :=
        le_antisymm (ge_of_tendsto' htend_diff hS_compl_le) ENNReal.toReal_nonneg
      have hS_zero : P Sᶜ = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hS_toReal_zero).resolve_right (measure_ne_top _ _)
      have hae_S : ∀ᵐ ω ∂P, ω ∈ S := ae_iff.mpr hS_zero
      filter_upwards [hae_S, ae_all_iff.mpr hmk_ae] with ω hS_ω heq_ω
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hS_ω
      have hm_pref : pref m ω ∈ Good m := by
        have hmk_mem : mk m ω ∈ Good m := hm
        rwa [← heq_ω m] at hmk_mem
      exact ⟨m, shiftedParamSet_subset_closedBall_of_mem_good (hW0 ω) hm_pref⟩
    · push Not at hs0
      have hsing : consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
          (localFeatureMatrix φ F z₀) = {γHat} :=
        consistentParams_eq_singleton_of_schurComp_nonpos hP hrank0 hw₀ hs0
      filter_upwards with ω; refine ⟨0, fun x hx ↦ ?_⟩
      rw [mem_shiftedParamSet_iff] at hx
      have h0 : x.ofLp + γHat ∈ stepConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) 0 :=
        cumConsistentParams_subset_zero _ _ _ _ _ _ 0 hx
      rw [stepConsistentParams_def, stepMeasurement_def, onlineTrajectory_zero, hW0 ω, hsing,
        Set.mem_singleton_iff] at h0
      have hx0 : x = 0 := by ext i; have := congrFun h0 i; simp at this; simp [this]
      rw [hx0]; exact mem_closedBall_self hε.le

/-- **Almost-sure parameter identification**: under persistent trajectory-wide singular-value
excitation, the cumulative consistent parameter intersection almost surely collapses to `{γHat}`. -/
theorem ae_iInter_cumConsistentParams_eq_singleton
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat) (hrank0 : (localFeatureMatrix φ F z₀).rank = k)
    (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m))) :
    ∀ᵐ ω ∂P,
      (⋂ m : ℕ, cumConsistentParams φ F P_mat γHat
        (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) = {γHat} := by
  have hae_quad := ae_all_mem_quadSet hW0 hw₀ hW_unif
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · filter_upwards [hae_quad] with ω hW_all
    ext γ; simp only [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ Subsingleton.elim γ γHat, fun h m ↦ ?_⟩
    rw [h]; exact trueParam_mem_cumConsistentParams γHat _ fun j _ ↦ hW_all j
  · have hae_balls : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ m : ℕ,
        shiftedParamSet γHat (cumConsistentParams φ F P_mat γHat
          (onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀) (fun j ↦ W j ω) m) ⊆
          closedBall 0 (1 / ((N : ℝ) + 1)) :=
      ae_all_iff.mpr fun N ↦ ae_shiftedParamSet_eventually_subset_closedBall hP hrank0 hw₀
        hstrict0 hW0 hW_unif hW_indep ha ha_traj (by positivity)
    filter_upwards [hae_quad, hae_balls] with ω hW_all hball_all
    ext γ; simp only [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun hγ ↦ ?_, fun h m ↦ by
      rw [h]; exact trueParam_mem_cumConsistentParams γHat _ fun j _ ↦ hW_all j⟩
    have hnorm_le : ∀ N : ℕ, ‖WithLp.toLp 2 (γ - γHat)‖ ≤ 1 / ((N : ℝ) + 1) := fun N ↦ by
      obtain ⟨m, hm⟩ := hball_all N
      exact mem_closedBall_zero_iff.mp
        (hm (mem_shiftedParamSet_iff.mpr ((sub_add_cancel γ γHat).symm ▸ hγ m)))
    have hnorm_zero : ‖WithLp.toLp 2 (γ - γHat)‖ = 0 :=
      le_antisymm
        (ge_of_tendsto'
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0))
          hnorm_le)
        (norm_nonneg _)
    have hsub : γ - γHat = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hnorm_zero)
    exact sub_eq_zero.mp hsub

/-- Arbitrary-run variant of `ae_iInter_cumConsistentParams_eq_singleton` for any process `z`
satisfying `IsOnlineOptimizationRun` when `0 ∈ interior (conv F)`. -/
theorem ae_iInter_cumConsistentParams_eq_singleton_along_trajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {F : Fin T → EuclideanSpace ℝ (Fin n)}
    {P_mat : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} {γHat : Fin k → ℝ}
    {w₀ : Fin T → ℝ} {z₀ : EuclideanSpace ℝ (Fin n)}
    {z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} {W : ℕ → Ω → Fin T → ℝ}
    (hP : IsNoiseMatrix P_mat)
    (hF : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (convexHull ℝ (Set.range F)))
    (hrank0 : (localFeatureMatrix φ F z₀).rank = k) (hw₀ : w₀ ∈ quadSet P_mat)
    (hstrict0 : ∀ γ ∈ consistentParams P_mat (γHat ᵥ* localFeatureMatrix φ F z₀ + w₀)
      (localFeatureMatrix φ F z₀), StrictConvexOn ℝ Set.univ (paramFun φ γ))
    (hW0 : ∀ ω, W 0 ω = w₀)
    (hW_unif : ∀ j : ℕ, MeasureTheory.pdf.IsUniform (W (j + 1)) (quadSet P_mat) P volume)
    (hW_indep : iIndepFun (fun j : ℕ ↦ W (j + 1)) P) {a : ℝ} (ha : 0 < a)
    (ha_traj : ∀ (W_seq : ℕ → Fin T → ℝ), W_seq 0 = w₀ →
      (∀ j, W_seq j ∈ quadSet P_mat) →
      ∀ m, a ≤ smallestSingularValue
        (localFeatureMatrix φ F (onlineTrajectory φ F P_mat γHat W_seq z₀ m)))
    (hrun : ∀ᵐ ω ∂P, IsOnlineOptimizationRun φ F P_mat γHat (fun j ↦ W j ω) z₀ (z ω)) :
    ∀ᵐ ω ∂P,
      (⋂ m : ℕ, cumConsistentParams φ F P_mat γHat (z ω) (fun j ↦ W j ω) m) = {γHat} := by
  have hae_eq : ∀ᵐ ω ∂P, z ω = onlineTrajectory φ F P_mat γHat (fun j ↦ W j ω) z₀ := by
    filter_upwards [hrun, ae_all_mem_quadSet hW0 hw₀ hW_unif] with ω hω hW
    exact eq_onlineTrajectory_of_isOnlineOptimizationRun hP hF hrank0 hW
      (by simpa only [hW0 ω] using hstrict0) hω
  filter_upwards [hae_eq, ae_iInter_cumConsistentParams_eq_singleton hP hrank0 hw₀ hstrict0
    hW0 hW_unif hW_indep ha ha_traj] with ω hω hsing
  simpa only [hω] using hsing

end BallConcentrationAndCollapse

end Papers.arxiv_2506_07622
