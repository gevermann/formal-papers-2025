module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.MeasureTheory.Group.TranslationOverlap
public import PaperLib.Probability.Moments.TvCovariance
public import Papers.arxiv_2511_06685.Design

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bias and Exponential Mixing Bounds for the Truncated Horvitz--Thompson Estimator

Formalization of the initial-state mixing bound, decaying temporal interference lemma, and bias
bound for the truncated Horvitz--Thompson estimator in Su Jia, Peter Frazier, Nathan Kallus, and
Christina Lee Yu, *"Experimentation Under Non-stationary Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.InterferenceModel.unitTransitionFromTo_comp`,
  `Papers.arxiv_2511_06685.InterferenceModel.unitTransitionFromTo_congr`,
  `Papers.arxiv_2511_06685.InterferenceModel.tvDist_unitTransitionFromTo_comp_le`:
  Chapman--Kolmogorov composition, neighborhood congruence, and multi-step exponential contraction
  under rapid mixing.
* `Papers.arxiv_2511_06685.InterferenceModel.map_outcome_jointMeasure_dirac`,
  `Papers.arxiv_2511_06685.InterferenceModel.jointMeasure_dirac`,
  `Papers.arxiv_2511_06685.InterferenceModel.integral_jointMeasure_eq_sum`: conditional outcome
  pushforward laws and finite-design disintegration identities on `SampleSpace N T S`.
* `Papers.arxiv_2511_06685.abs_ate_sub_ate_le_sum`,
  `Papers.arxiv_2511_06685.abs_ate_sub_ate_le_geometric`,
  `Papers.arxiv_2511_06685.abs_ate_sub_ate_le_linear`: initial-state insensitivity bounds for
  `InterferenceModel.ate`.
* `Papers.arxiv_2511_06685.probTvDist_outcome_dirac_le`,
  `Papers.arxiv_2511_06685.abs_integral_outcome_dirac_sub_le`: generalized decaying temporal
  interference bounds across arbitrary truncation radii `r : ℕ`.
* `Papers.arxiv_2511_06685.memLp_two_htUnitOutcome`,
  `Papers.arxiv_2511_06685.memLp_two_htTerm`,
  `Papers.arxiv_2511_06685.memLp_two_htEstimator`,
  `Papers.arxiv_2511_06685.abs_integral_htEstimator_sub_ate_le`,
  `Papers.arxiv_2511_06685.abs_integral_htEstimator_verticalDesign_sub_ate_le`: $L^2$ regularity
  and exponential bias bounds.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Section 2, Proposition *"Initial State Doesn't Matter Much"* (lines 203--205):
    `abs_ate_sub_ate_le_sum`, `abs_ate_sub_ate_le_geometric`, `abs_ate_sub_ate_le_linear`.
  - Section 3.1, Proposition `\label{prop:bias}` (lines 290--293) and Appendix A, Lemma
    `\label{prop:TVdecay}` (lines 854--859) & proof of `\label{prop:bias}` (lines 883--923):
    `probTvDist_outcome_dirac_le`, `abs_integral_outcome_dirac_sub_le`,
    `abs_integral_htEstimator_sub_ate_le`, `abs_integral_htEstimator_verticalDesign_sub_ate_le`.

## Formalization Notes

* Section 2, Proposition *"Initial State Doesn't Matter Much"* (`_main.tex:203--205`): the printed
  bound $(1 / (NT)) \sum_{t=1}^T \exp(-t / t_{\mathrm{mix}})$ omits cancellation of the $N$-unit
  sum against $1 / N$, the $t = 0$ initial round, and the factor $2$ from contrasting two arms;
  the sharp bound is $(2 / T) \sum_{t=0}^{T-1} \exp(-t / t_{\mathrm{mix}})$ (see
  `README.md#formalization-notes` and
  `exists_ate_initial_state_counterexample` in `Counterexamples.lean`).
* Section 3.1, Proposition `\label{prop:bias}` (`_main.tex:290--293`): writes
  $\mathbb{E}[|\widehat{\Delta}^r - \Delta|] \le \exp(-r / t_{\mathrm{mix}})$, whereas Appendix A
  (`_main.tex:883--923`) proves $|\mathbb{E}[\widehat{\Delta}^r] - \Delta| \le
  2 \exp(-r / t_{\mathrm{mix}})$ under positive exposure probabilities (automatic for vertical
  designs); see `README.md#formalization-notes` and `exists_htEstimator_mad_and_bias_counterexample`
  in
  `Counterexamples.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_06685

/-! ### Section 1: Product Data-Processing and Multi-Step Mixing Helpers -/

section KernelAndMeasureHelpers

private lemma tvDist_prod_const_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ρ : Measure β) [IsProbabilityMeasure ρ] :
    tvDist (μ₁.prod ρ) (μ₂.prod ρ) ≤ tvDist μ₁ μ₂ := by
  let κ : Kernel α (α × β) :=
    { toFun := fun a ↦ ρ.map (Prod.mk a)
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        have h : (fun a : α ↦ (ρ.map (Prod.mk a)) s) = fun a : α ↦ ρ (Prod.mk a ⁻¹' s) := by
          ext a; exact Measure.map_apply (measurable_prodMk_left) hs
        rw [h]; exact measurable_measure_prodMk_left hs }
  have : IsMarkovKernel κ := ⟨fun a ↦
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).mpr inferInstance⟩
  have hprod (μ : Measure α) [SFinite μ] : μ.prod ρ = μ.bind κ := by
    ext s hs
    rw [Measure.prod_apply hs, Measure.bind_apply hs κ.aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    change ρ (Prod.mk a ⁻¹' s) = (ρ.map (Prod.mk a)) s
    exact (Measure.map_apply measurable_prodMk_left hs).symm
  by_cases hfin : IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂
  · obtain ⟨_, _⟩ := hfin
    rw [hprod μ₁, hprod μ₂]
    exact tvDist_bind_le κ μ₁ μ₂
  · have hnp : ¬ (IsFiniteMeasure (μ₁.prod ρ) ∧ IsFiniteMeasure (μ₂.prod ρ)) := fun ⟨h1, h2⟩ ↦ by
      refine hfin ⟨⟨?_⟩, ⟨?_⟩⟩
      · simpa [Measure.prod_apply MeasurableSet.univ, measure_univ] using h1.measure_univ_lt_top
      · simpa [Measure.prod_apply MeasurableSet.univ, measure_univ] using h2.measure_univ_lt_top
    rw [tvDist_of_not_isFiniteMeasure hnp, tvDist_of_not_isFiniteMeasure hfin]

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

/-- Chapman--Kolmogorov semigroup composition for `InterferenceModel.unitTransitionFromTo`. -/
theorem InterferenceModel.unitTransitionFromTo_comp (M : InterferenceModel N T S)
    (w : TreatmentMatrix N T) (i : Fin N) {t₁ t₂ t₃ : ℕ}
    (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) (ht₃ : t₃ ≤ T) :
    M.unitTransitionFromTo w i t₂ t₃ ∘ₖ M.unitTransitionFromTo w i t₁ t₂ =
      M.unitTransitionFromTo w i t₁ t₃ := by
  induction t₃, h₂₃ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) ht₃
    rw [M.unitTransitionFromTo_succ_of_le w i hk hkT, Kernel.comp_assoc, ih hkT.le,
      ← M.unitTransitionFromTo_succ_of_le w i (h₁₂.trans hk) hkT]

/-- `M.unitTransitionFromTo w i t₁ t₂` depends only on `w` at `(j, τ)` with `t₁ ≤ τ < t₂` and
`j ∈ neighborhood M.graph τ i`. -/
theorem InterferenceModel.unitTransitionFromTo_congr (M : InterferenceModel N T S)
    {w₁ w₂ : TreatmentMatrix N T} (i : Fin N) {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    (hagree : ∀ τ : Fin T, t₁ ≤ τ.val → τ.val < t₂ →
      ∀ j ∈ neighborhood M.graph τ i, w₁ j τ = w₂ j τ) :
    M.unitTransitionFromTo w₁ i t₁ t₂ = M.unitTransitionFromTo w₂ i t₁ t₂ := by
  induction t₂, h₁₂ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) ht₂
    rw [M.unitTransitionFromTo_succ_of_le w₁ i hk hkT,
      M.unitTransitionFromTo_succ_of_le w₂ i hk hkT,
      localTreatment_congr (hagree ⟨k, hkT⟩ hk (Nat.lt_succ_self k)),
      ih hkT.le fun τ hlo hhi j hj ↦ hagree τ hlo (Nat.lt_succ_of_lt hhi) j hj]

/-- Multi-step exponential total-variation contraction for `M.unitTransitionFromTo`. -/
theorem InterferenceModel.tvDist_unitTransitionFromTo_comp_le (M : InterferenceModel N T S)
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (w : TreatmentMatrix N T) (i : Fin N)
    {t₁ t₂ : ℕ} (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist ((M.unitTransitionFromTo w i t₁ t₂) ∘ₘ μ₁) ((M.unitTransitionFromTo w i t₁ t₂) ∘ₘ μ₂) ≤
      Real.exp (-((t₂ - t₁ : ℕ) : ℝ) / tMix) * tvDist μ₁ μ₂ := by
  induction t₂, h₁₂ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) ht₂
    rw [M.unitTransitionFromTo_succ_of_le w i hk hkT, ← Measure.comp_assoc, ← Measure.comp_assoc]
    have hstep := (M.isRapidMixing_iff.mp hm).2 i ⟨k, hkT⟩
      (localTreatment M.graph w ⟨k, hkT⟩ i)
      ((M.unitTransitionFromTo w i t₁ k) ∘ₘ μ₁) ((M.unitTransitionFromTo w i t₁ k) ∘ₘ μ₂)
    have hsub : ((k + 1 - t₁ : ℕ) : ℝ) = ((k - t₁ : ℕ) : ℝ) + 1 := by
      have : k + 1 - t₁ = (k - t₁) + 1 := Nat.succ_sub hk
      rw [this, Nat.cast_add, Nat.cast_one]
    calc tvDist _ _
      _ ≤ Real.exp (-1 / tMix) *
            tvDist ((M.unitTransitionFromTo w i t₁ k) ∘ₘ μ₁)
              ((M.unitTransitionFromTo w i t₁ k) ∘ₘ μ₂) := hstep
      _ ≤ Real.exp (-1 / tMix) *
            (Real.exp (-((k - t₁ : ℕ) : ℝ) / tMix) * tvDist μ₁ μ₂) :=
          mul_le_mul_of_nonneg_left (ih hkT.le) (Real.exp_pos _).le
      _ = Real.exp (-((k + 1 - t₁ : ℕ) : ℝ) / tMix) * tvDist μ₁ μ₂ := by
          rw [← mul_assoc, ← Real.exp_add, hsub]
          congr 2; ring

/-- Almost everywhere under `M.jointMeasure f (Measure.dirac w)`, the treatment matrix equals `w`.
-/
theorem InterferenceModel.ae_fst_jointMeasure_dirac (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) :
    ∀ᵐ ω ∂(M.jointMeasure f (Measure.dirac w)), ω.1 = w := by
  have hfst : (M.jointMeasure f (Measure.dirac w)).map Prod.fst = Measure.dirac w := by
    rw [← Measure.fst, M.jointMeasure_def, Measure.fst_compProd]
  have hae : ∀ᵐ u ∂((M.jointMeasure f (Measure.dirac w)).map Prod.fst), u = w := by
    rw [hfst, ae_dirac_iff measurableSet_eq]
  exact (ae_map_iff measurable_fst.aemeasurable measurableSet_eq).mp hae

private lemma measurable_state_noise_proj (i : Fin N) (t : Fin T) :
    Measurable (fun ω : SampleSpace N T S ↦ (ω.2.1 i t.castSucc, ω.2.2 i t)) :=
  ((measurable_pi_apply t.castSucc).comp ((measurable_pi_apply i).comp
    (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      (measurable_snd.comp measurable_snd)))

/-- Joint marginal law of `(S_{it}, ε_{it})` under `M.jointMeasure f (Measure.dirac w)`. -/
theorem InterferenceModel.map_state_noise_jointMeasure_dirac (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N) (t : Fin T) :
    (M.jointMeasure f (Measure.dirac w)).map
        (fun ω : SampleSpace N T S ↦ (ω.2.1 i t.castSucc, ω.2.2 i t)) =
      ((M.unitTransitionFromTo w i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t) := by
  let g₁ : (Fin N → Fin (T + 1) → S) → S := fun x ↦ x i t.castSucc
  let g₂ : (Fin N → Fin T → ℝ) → ℝ := fun ε ↦ ε i t
  have hg₁ : Measurable g₁ := (measurable_pi_apply t.castSucc).comp (measurable_pi_apply i)
  have hg₂ : Measurable g₂ := (measurable_pi_apply t).comp (measurable_pi_apply i)
  have hcomp : (fun ω : SampleSpace N T S ↦ (ω.2.1 i t.castSucc, ω.2.2 i t)) =
      Prod.map g₁ g₂ ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (hg₁.prodMap hg₂) measurable_snd, ← Measure.snd,
    M.snd_jointMeasure_dirac]
  have hmap₁ : (M.condTrajMeasure f w).map g₁ = (M.unitTransitionFromTo w i 0 t.val) ∘ₘ f := by
    have hp1 : (M.condTrajMeasure f w).map (Function.eval i) = M.unitTrajMeasure f w i := by
      rw [M.condTrajMeasure_def]
      exact (measurePreserving_eval (fun i' ↦ M.unitTrajMeasure f w i') i).map_eq
    have hp2 := M.map_eval_unitTrajMeasure f w i t.castSucc
    rw [Fin.val_castSucc] at hp2
    have hg1eq : g₁ = (fun y : Fin (T + 1) → S ↦ y t.castSucc) ∘ Function.eval i := rfl
    rw [hg1eq, ← Measure.map_map (measurable_pi_apply t.castSucc) (measurable_pi_apply i), hp1, hp2]
  have hmap₂ : M.condNoiseMeasure.map g₂ = M.noiseLaw i t := by
    rw [M.condNoiseMeasure_def]
    have hp1 := (measurePreserving_eval (fun i' ↦ Measure.pi fun t' ↦ M.noiseLaw i' t') i).map_eq
    have hp2 := (measurePreserving_eval (fun t' ↦ M.noiseLaw i t') t).map_eq
    have hg2eq : g₂ = (fun ε : Fin T → ℝ ↦ ε t) ∘ Function.eval i := rfl
    rw [hg2eq, ← Measure.map_map (measurable_pi_apply t) (measurable_pi_apply i), hp1, hp2]
  rw [← Measure.map_prod_map _ _ hg₁ hg₂, hmap₁, hmap₂]

/-- Marginal law of `M.outcome i t` under `M.jointMeasure f (Measure.dirac w)`. -/
theorem InterferenceModel.map_outcome_jointMeasure_dirac (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N) (t : Fin T) :
    (M.jointMeasure f (Measure.dirac w)).map (M.outcome i t) =
      (((M.unitTransitionFromTo w i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t)).map
        (fun p : S × ℝ ↦ M.outcomeMean i t p.1 (localTreatment M.graph w t i) + p.2) := by
  let φ : S × ℝ → ℝ := fun p ↦ M.outcomeMean i t p.1 (localTreatment M.graph w t i) + p.2
  have hφ : Measurable φ :=
    ((M.measurable_outcomeMean i t (localTreatment M.graph w t i)).comp measurable_fst).add
      measurable_snd
  have hae : M.outcome i t =ᵐ[M.jointMeasure f (Measure.dirac w)]
      (φ ∘ fun ω : SampleSpace N T S ↦ (ω.2.1 i t.castSucc, ω.2.2 i t)) := by
    filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
    simp [φ, hω]
  rw [Measure.map_congr hae,
    ← Measure.map_map hφ (measurable_state_noise_proj i t),
    M.map_state_noise_jointMeasure_dirac]

/-- Under a Dirac design `Measure.dirac w`, `M.jointMeasure f (Measure.dirac w)` pushes forward
`M.condSampleKernel f w` via `Prod.mk w`. -/
theorem InterferenceModel.jointMeasure_dirac (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) :
    M.jointMeasure f (Measure.dirac w) = (M.condSampleKernel f w).map (Prod.mk w) := by
  ext s hs
  rw [M.jointMeasure_def, Measure.dirac_compProd_apply hs,
    Measure.map_apply measurable_prodMk_left hs]

/-- Finite-design expectation disintegration on `SampleSpace N T S`:
`∫ ω, F ω ∂(M.jointMeasure f D) = ∑ w, D.real {w} * ∫ ω, F ω ∂(M.jointMeasure f (dirac w))`. -/
theorem InterferenceModel.integral_jointMeasure_eq_sum (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T))
    [IsFiniteMeasure D] {F : SampleSpace N T S → ℝ}
    (hF : Integrable F (M.jointMeasure f D)) :
    ∫ ω, F ω ∂(M.jointMeasure f D) =
      ∑ w : TreatmentMatrix N T, D.real {w} * ∫ ω, F ω ∂(M.jointMeasure f (Measure.dirac w)) := by
  rw [M.jointMeasure_def, Measure.integral_compProd hF,
    integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hDw : D {w} = 0
  · simp [Measure.real, hDw]
  · have hac : M.jointMeasure f (Measure.dirac w) ≪ M.jointMeasure f D := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
      rw [M.jointMeasure_def, Measure.compProd_apply hs] at h0
      rw [M.jointMeasure_def, Measure.dirac_compProd_apply hs]
      by_contra hne
      have hpos : 0 < M.condSampleKernel f w (Prod.mk w ⁻¹' s) * D {w} :=
        ENNReal.mul_pos hne hDw
      have hpt : (fun w' ↦ ({w} : Set (TreatmentMatrix N T)).indicator
          (fun _ ↦ M.condSampleKernel f w (Prod.mk w ⁻¹' s)) w') ≤
          fun w' ↦ M.condSampleKernel f w' (Prod.mk w' ⁻¹' s) := by
        intro w'; by_cases hw' : w' = w
        · subst hw'; simp
        · simp [hw']
      have hle : M.condSampleKernel f w (Prod.mk w ⁻¹' s) * D {w} ≤
          ∫⁻ w', M.condSampleKernel f w' (Prod.mk w' ⁻¹' s) ∂D := by
        calc M.condSampleKernel f w (Prod.mk w ⁻¹' s) * D {w}
          _ = ∫⁻ w', ({w} : Set (TreatmentMatrix N T)).indicator
                (fun _ ↦ M.condSampleKernel f w (Prod.mk w ⁻¹' s)) w' ∂D := by
              rw [lintegral_indicator (measurableSet_singleton w), lintegral_const,
                Measure.restrict_apply_univ]
          _ ≤ ∫⁻ w', M.condSampleKernel f w' (Prod.mk w' ⁻¹' s) ∂D := lintegral_mono hpt
      rw [h0] at hle; exact hpos.ne' (nonpos_iff_eq_zero.mp hle)
    have hF_dir : AEStronglyMeasurable F ((M.condSampleKernel f w).map (Prod.mk w)) := by
      rw [← M.jointMeasure_dirac]
      exact hF.aestronglyMeasurable.mono_ac hac
    congr 1
    rw [M.jointMeasure_dirac, integral_map measurable_prodMk_left.aemeasurable hF_dir]

end KernelAndMeasureHelpers

/-! ### Section 2: Initial-State Insensitivity -/

section InitialStateInsensitivity

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

private lemma tvDist_le_two_of_isProb {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvDist μ₁ μ₂ ≤ 2 := by
  have h := tvDist_le_add (μ := μ₁) (ν := μ₂)
  rwa [probReal_univ, probReal_univ, one_add_one_eq_two] at h

/-- **Initial-state insensitivity of the global ATE (exact sum bound)**:
under `M.IsRapidMixing tMix`, changing the initial state distribution shifts `M.ate` by at most
`(2 / T) * ∑ t : Fin T, Real.exp (-t / tMix)`. -/
theorem abs_ate_sub_ate_le_sum (M : InterferenceModel N T S) {tMix : ℝ}
    (hm : M.IsRapidMixing tMix) (f₁ f₂ : Measure S)
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂] :
    |M.ate f₁ - M.ate f₂| ≤ (2 / (T : ℝ)) * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h1 : M.ate f₁ = 0 := by simp [InterferenceModel.ate_def]
    have h2 : M.ate f₂ = 0 := by simp [InterferenceModel.ate_def]
    rw [h1, h2, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  rcases eq_or_ne T 0 with rfl | hT
  · simp [InterferenceModel.ate_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
  have hterm (w : TreatmentMatrix N T) (i : Fin N) (t : Fin T) :
      |∫ ω, M.outcome i t ω ∂(M.jointMeasure f₁ (Measure.dirac w)) -
        ∫ ω, M.outcome i t ω ∂(M.jointMeasure f₂ (Measure.dirac w))| ≤
          Real.exp (-(t.val : ℝ) / tMix) := by
    rw [M.integral_outcome_dirac f₁, M.integral_outcome_dirac f₂]
    have hdiam := abs_integral_sub_le_half_diam_mul_tvDist
      (μ₁ := (M.unitTransitionFromTo w i 0 t.val) ∘ₘ f₁)
      (μ₂ := (M.unitTransitionFromTo w i 0 t.val) ∘ₘ f₂)
      (by simp) (M.measurable_outcomeMean i t (localTreatment M.graph w t i))
      (fun s ↦ M.outcomeMean_mem_Icc i t s (localTreatment M.graph w t i))
    have htv := M.tvDist_unitTransitionFromTo_comp_le hm w i (Nat.zero_le t.val) t.isLt.le f₁ f₂
    have h2 : tvDist f₁ f₂ ≤ 2 := tvDist_le_two_of_isProb f₁ f₂
    have htv2 : tvDist ((M.unitTransitionFromTo w i 0 t.val) ∘ₘ f₁)
        ((M.unitTransitionFromTo w i 0 t.val) ∘ₘ f₂) ≤
          2 * Real.exp (-(t.val : ℝ) / tMix) := by
      rw [Nat.sub_zero] at htv
      calc _ ≤ Real.exp (-(t.val : ℝ) / tMix) * tvDist f₁ f₂ := htv
        _ ≤ Real.exp (-(t.val : ℝ) / tMix) * 2 :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-(t.val : ℝ) / tMix) := by ring
    linarith
  rw [M.ate_def f₁, M.ate_def f₂, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * T))]
  have hsum :
      |∑ i : Fin N, ∑ t : Fin T,
          ((∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f₁ (Measure.dirac (allTreatmentMatrix N T true))) -
            ∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f₁ (Measure.dirac (allTreatmentMatrix N T false)))) -
          (∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f₂ (Measure.dirac (allTreatmentMatrix N T true))) -
            ∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f₂ (Measure.dirac (allTreatmentMatrix N T false)))))| ≤
        (N : ℝ) * (2 * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix)) := by
    calc |∑ i : Fin N, ∑ t : Fin T, _|
      _ ≤ ∑ i : Fin N, |∑ t : Fin T, _| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ t : Fin T,
            |(∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f₁ (Measure.dirac (allTreatmentMatrix N T true))) -
              ∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f₁ (Measure.dirac (allTreatmentMatrix N T false)))) -
            (∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f₂ (Measure.dirac (allTreatmentMatrix N T true))) -
              ∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f₂ (Measure.dirac (allTreatmentMatrix N T false))))| :=
          Finset.sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ∑ t : Fin T, (2 * Real.exp (-(t.val : ℝ) / tMix)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          have h1 := hterm (allTreatmentMatrix N T true) i t
          have h0 := hterm (allTreatmentMatrix N T false) i t
          have hrew (a b c d : ℝ) : (a - b) - (c - d) = (a - c) - (b - d) := by ring
          rw [hrew]
          exact (abs_sub _ _).trans (by linarith)
      _ = (N : ℝ) * (2 * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  have hsum' :
      |∑ i : Fin N, ((∑ t : Fin T,
          (∫ ω, M.outcome i t ω ∂(M.jointMeasure f₁ (Measure.dirac (allTreatmentMatrix N T true))) -
            ∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f₁ (Measure.dirac (allTreatmentMatrix N T false))))) -
          ∑ t : Fin T,
          (∫ ω, M.outcome i t ω ∂(M.jointMeasure f₂ (Measure.dirac (allTreatmentMatrix N T true))) -
            ∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f₂ (Measure.dirac (allTreatmentMatrix N T false)))))| ≤
        (N : ℝ) * (2 * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix)) := by
    simpa only [Finset.sum_sub_distrib] using hsum
  calc (1 / ((N : ℝ) * T)) * _
    _ ≤ (1 / ((N : ℝ) * T)) * ((N : ℝ) * (2 * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix))) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = (2 / (T : ℝ)) * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix) := by
        field_simp [hN_pos.ne', hT_pos.ne']

/-- **Initial state doesn't matter much (geometric series bound)**:
`|M.ate f₁ - M.ate f₂| ≤ (2 / T) / (1 - Real.exp (-1 / tMix))`. -/
theorem abs_ate_sub_ate_le_geometric (M : InterferenceModel N T S) {tMix : ℝ}
    (hm : M.IsRapidMixing tMix) (f₁ f₂ : Measure S)
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂] :
    |M.ate f₁ - M.ate f₂| ≤ (2 / (T : ℝ)) / (1 - Real.exp (-1 / tMix)) := by
  have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
  set r : ℝ := Real.exp (-1 / tMix)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htMix)
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hsum_eq : (∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix)) = ∑ t ∈ Finset.range T, r ^ t := by
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ Real.exp (-(t : ℝ) / tMix)) T]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hgeom : ∑ t ∈ Finset.range T, r ^ t ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt.ne]
    have hnum : r ^ T - 1 = -(1 - r ^ T) := by ring
    have hden : r - 1 = -(1 - r) := by ring
    rw [hnum, hden, neg_div_neg_eq, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1r.le) (sub_le_self 1 (pow_nonneg hr_pos.le T))
  calc |M.ate f₁ - M.ate f₂|
    _ ≤ (2 / (T : ℝ)) * ∑ t : Fin T, Real.exp (-(t.val : ℝ) / tMix) :=
        abs_ate_sub_ate_le_sum M hm f₁ f₂
    _ = (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, r ^ t := by rw [hsum_eq]
    _ ≤ (2 / (T : ℝ)) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (2 / (T : ℝ)) / (1 - Real.exp (-1 / tMix)) := by simp [r, div_eq_mul_inv]

/-- **Initial state doesn't matter much (linear `tMix` bound)**:
`|M.ate f₁ - M.ate f₂| ≤ 2 * (tMix + 1) / T`. -/
theorem abs_ate_sub_ate_le_linear (M : InterferenceModel N T S) {tMix : ℝ}
    (hm : M.IsRapidMixing tMix) (f₁ f₂ : Measure S)
    [IsProbabilityMeasure f₁] [IsProbabilityMeasure f₂] :
    |M.ate f₁ - M.ate f₂| ≤ 2 * (tMix + 1) / (T : ℝ) := by
  have htMix : 0 < tMix := (M.isRapidMixing_iff.mp hm).1
  have hexp : 1 + 1 / tMix ≤ Real.exp (1 / tMix) := by
    linarith [Real.add_one_le_exp (1 / tMix)]
  have hexp_inv : Real.exp (-1 / tMix) * (1 + 1 / tMix) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-1 / tMix)).le
    have hid : Real.exp (-1 / tMix) * Real.exp (1 / tMix) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    rwa [hid] at hmul
  have h1r : 0 < 1 - Real.exp (-1 / tMix) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) htMix))
  have hinv_le : (1 - Real.exp (-1 / tMix))⁻¹ ≤ tMix + 1 := by
    rw [inv_le_iff_one_le_mul₀ h1r]
    have hcalc : (tMix + 1) * (1 - Real.exp (-1 / tMix)) =
        1 + tMix * (1 - Real.exp (-1 / tMix) * (1 + 1 / tMix)) := by
      field_simp [htMix.ne']; ring
    rw [hcalc]
    exact le_add_of_nonneg_right (mul_nonneg htMix.le (sub_nonneg.mpr hexp_inv))
  calc |M.ate f₁ - M.ate f₂|
    _ ≤ (2 / (T : ℝ)) / (1 - Real.exp (-1 / tMix)) := abs_ate_sub_ate_le_geometric M hm f₁ f₂
    _ = (2 / (T : ℝ)) * (1 - Real.exp (-1 / tMix))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (2 / (T : ℝ)) * (tMix + 1) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 * (tMix + 1) / (T : ℝ) := by ring

end InitialStateInsensitivity

/-! ### Section 3: Decaying Temporal Interference and HT Bias -/

section TVDecayAndBias

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

private lemma tvDist_unitTransition_zero_le_of_agree_stNeighborhood
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) {r : ℕ} {i : Fin N} {t : Fin T}
    {w₁ w₂ : TreatmentMatrix N T}
    (hagree : ∀ p ∈ stNeighborhood M.graph r i t, w₁ p.1 p.2 = w₂ p.1 p.2) :
    tvDist ((M.unitTransitionFromTo w₁ i 0 t.val) ∘ₘ f)
        ((M.unitTransitionFromTo w₂ i 0 t.val) ∘ₘ f) ≤
      2 * Real.exp (-(r : ℝ) / tMix) := by
  by_cases hrt : t.val ≤ r
  · have hcong : M.unitTransitionFromTo w₁ i 0 t.val = M.unitTransitionFromTo w₂ i 0 t.val := by
      refine M.unitTransitionFromTo_congr i (Nat.zero_le t.val) t.isLt.le fun τ h0 hτ j hj ↦ ?_
      apply hagree (j, τ)
      rw [mem_stNeighborhood_iff]
      refine ⟨?_, hτ.le, hj⟩
      omega
    rw [hcong, tvDist_self]
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  · have hrt' : r < t.val := lt_of_not_ge hrt
    set t₀ : ℕ := t.val - r
    have ht₀_le : t₀ ≤ t.val := Nat.sub_le t.val r
    have hsub : t.val - t₀ = r := by dsimp [t₀]; omega
    rw [← M.unitTransitionFromTo_comp w₁ i (Nat.zero_le t₀) ht₀_le t.isLt.le,
      ← M.unitTransitionFromTo_comp w₂ i (Nat.zero_le t₀) ht₀_le t.isLt.le,
      ← Measure.comp_assoc, ← Measure.comp_assoc]
    have hcong : M.unitTransitionFromTo w₁ i t₀ t.val = M.unitTransitionFromTo w₂ i t₀ t.val := by
      refine M.unitTransitionFromTo_congr i ht₀_le t.isLt.le fun τ hlo hhi j hj ↦ ?_
      apply hagree (j, τ)
      rw [mem_stNeighborhood_iff]
      exact ⟨hlo, hhi.le, hj⟩
    rw [hcong]
    have hmix := M.tvDist_unitTransitionFromTo_comp_le hm w₂ i ht₀_le t.isLt.le
      ((M.unitTransitionFromTo w₁ i 0 t₀) ∘ₘ f) ((M.unitTransitionFromTo w₂ i 0 t₀) ∘ₘ f)
    rw [hsub] at hmix
    have h2 : tvDist ((M.unitTransitionFromTo w₁ i 0 t₀) ∘ₘ f)
        ((M.unitTransitionFromTo w₂ i 0 t₀) ∘ₘ f) ≤ 2 := tvDist_le_two_of_isProb _ _
    calc _ ≤ Real.exp (-(r : ℝ) / tMix) * tvDist ((M.unitTransitionFromTo w₁ i 0 t₀) ∘ₘ f)
            ((M.unitTransitionFromTo w₂ i 0 t₀) ∘ₘ f) := hmix
      _ ≤ Real.exp (-(r : ℝ) / tMix) * 2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 2 * Real.exp (-(r : ℝ) / tMix) := by ring

/-- **Decaying temporal interference in total variation**:
if `w₁` and `w₂` agree on `stNeighborhood M.graph r i t`, the normalized total-variation distance
between the conditional outcome laws `(M.jointMeasure f (dirac w₁)).map (M.outcome i t)` and
`(M.jointMeasure f (dirac w₂)).map (M.outcome i t)` is at most `Real.exp (-r / tMix)`. -/
theorem probTvDist_outcome_dirac_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (i : Fin N)
    (t : Fin T) {w₁ w₂ : TreatmentMatrix N T}
    (hagree : ∀ p ∈ stNeighborhood M.graph r i t, w₁ p.1 p.2 = w₂ p.1 p.2) :
    (1 / 2 : ℝ) * tvDist ((M.jointMeasure f (Measure.dirac w₁)).map (M.outcome i t))
        ((M.jointMeasure f (Measure.dirac w₂)).map (M.outcome i t)) ≤
      Real.exp (-(r : ℝ) / tMix) := by
  rw [M.map_outcome_jointMeasure_dirac f w₁ i t, M.map_outcome_jointMeasure_dirac f w₂ i t]
  have hloc : localTreatment M.graph w₁ t i = localTreatment M.graph w₂ t i :=
    localTreatment_congr fun j hj ↦
      hagree (j, t) (mem_stNeighborhood_iff.mpr ⟨Nat.sub_le _ _, le_rfl, hj⟩)
  rw [hloc]
  let φ : S × ℝ → ℝ := fun p ↦ M.outcomeMean i t p.1 (localTreatment M.graph w₂ t i) + p.2
  have hφ : Measurable φ :=
    ((M.measurable_outcomeMean i t (localTreatment M.graph w₂ t i)).comp measurable_fst).add
      measurable_snd
  have h1 : tvDist ((((M.unitTransitionFromTo w₁ i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t)).map φ)
      ((((M.unitTransitionFromTo w₂ i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t)).map φ) ≤
      tvDist (((M.unitTransitionFromTo w₁ i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t))
        (((M.unitTransitionFromTo w₂ i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t)) := tvDist_map_le hφ _ _
  have h2 := tvDist_prod_const_le ((M.unitTransitionFromTo w₁ i 0 t.val) ∘ₘ f)
    ((M.unitTransitionFromTo w₂ i 0 t.val) ∘ₘ f) (M.noiseLaw i t)
  have h3 := tvDist_unitTransition_zero_le_of_agree_stNeighborhood M f hm hagree
  change (1 / 2 : ℝ) * tvDist
      ((((M.unitTransitionFromTo w₁ i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t)).map φ)
      ((((M.unitTransitionFromTo w₂ i 0 t.val) ∘ₘ f).prod (M.noiseLaw i t)).map φ) ≤ _
  linarith

/-- Conditional mean outcome sensitivity under rapid mixing (without boundedness of the noise `ε`):
`|E_{w₁}[Y_{it}] - E_{w₂}[Y_{it}]| ≤ Real.exp (-r / tMix)` whenever `w₁ = w₂` on `N^r(i, t)`. -/
theorem abs_integral_outcome_dirac_sub_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) (i : Fin N)
    (t : Fin T) {w₁ w₂ : TreatmentMatrix N T}
    (hagree : ∀ p ∈ stNeighborhood M.graph r i t, w₁ p.1 p.2 = w₂ p.1 p.2) :
    |∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w₁)) -
        ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w₂))| ≤
      Real.exp (-(r : ℝ) / tMix) := by
  rw [M.integral_outcome_dirac f w₁ i t, M.integral_outcome_dirac f w₂ i t]
  have hloc : localTreatment M.graph w₁ t i = localTreatment M.graph w₂ t i :=
    localTreatment_congr fun j hj ↦
      hagree (j, t) (mem_stNeighborhood_iff.mpr ⟨Nat.sub_le _ _, le_rfl, hj⟩)
  rw [hloc]
  have hdiam := abs_integral_sub_le_half_diam_mul_tvDist
    (μ₁ := (M.unitTransitionFromTo w₁ i 0 t.val) ∘ₘ f)
    (μ₂ := (M.unitTransitionFromTo w₂ i 0 t.val) ∘ₘ f)
    (by simp) (M.measurable_outcomeMean i t (localTreatment M.graph w₂ t i))
    (fun s ↦ M.outcomeMean_mem_Icc i t s (localTreatment M.graph w₂ t i))
  have h3 := tvDist_unitTransition_zero_le_of_agree_stNeighborhood M f hm hagree
  linarith

/-- Square-integrability (`MemLp _ 2`) of `htUnitOutcome M D r i t a` under `M.jointMeasure f D`. -/
theorem memLp_two_htUnitOutcome (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    MemLp (htUnitOutcome M D r i t a) 2 (M.jointMeasure f D) := by
  let coeff : SampleSpace N T S → ℝ :=
    fun ω ↦ exposureIndicator M.graph r i t a ω.1 / exposureProb M.graph D r i t a
  have hcoeff_meas : Measurable coeff :=
    (measurable_of_countable (fun w ↦ exposureIndicator M.graph r i t a w /
      exposureProb M.graph D r i t a)).comp measurable_fst
  have hcoeff_bdd : ∀ ω, ‖coeff ω‖ ≤ 1 / exposureProb M.graph D r i t a := fun ω ↦ by
    have hIcc := exposureIndicator_mem_Icc M.graph r i t a ω.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hIcc.1 (exposureProb_nonneg _ _ _ _ _ _))]
    exact div_le_div_of_nonneg_right hIcc.2 (exposureProb_nonneg _ _ _ _ _ _)
  have hcoeff_top : MemLp coeff ⊤ (M.jointMeasure f D) :=
    MemLp.of_bound hcoeff_meas.aestronglyMeasurable _ (Eventually.of_forall hcoeff_bdd)
  rw [htUnitOutcome_def]
  exact hcoeff_top.fun_mul (M.memLp_two_outcome f D i t)

/-- Square-integrability (`MemLp _ 2`) of `htTerm M D r i t` under `M.jointMeasure f D`. -/
theorem memLp_two_htTerm (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) (i : Fin N) (t : Fin T) :
    MemLp (htTerm M D r i t) 2 (M.jointMeasure f D) := by
  have heq : htTerm M D r i t = htUnitOutcome M D r i t true - htUnitOutcome M D r i t false :=
    htTerm_def M D r i t
  rw [heq]
  exact (memLp_two_htUnitOutcome M f D r i t true).sub
    (memLp_two_htUnitOutcome M f D r i t false)

/-- Square-integrability (`MemLp _ 2`) of `htEstimator M D r` under `M.jointMeasure f D`. -/
theorem memLp_two_htEstimator (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) :
    MemLp (htEstimator M D r) 2 (M.jointMeasure f D) := by
  simpa only [htEstimator_def] using
    (memLp_finsetSum univ fun i _ ↦ memLp_finsetSum univ fun t _ ↦
      memLp_two_htTerm M f D r i t).const_mul (1 / ((N : ℝ) * (T : ℝ)))

/-- Conditioning decomposition of `E[htUnitOutcome M D r i t a]` over the exposure event
`exposureEvent M.graph r i t a`. -/
theorem integral_htUnitOutcome_eq_cond_sum (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    ∫ ω, htUnitOutcome M D r i t a ω ∂(M.jointMeasure f D) =
      ∑ w : TreatmentMatrix N T,
        exposureIndicator M.graph r i t a w * (D.real {w} / exposureProb M.graph D r i t a) *
          ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w)) := by
  rw [M.integral_jointMeasure_eq_sum f D
    ((memLp_two_htUnitOutcome M f D r i t a).integrable one_le_two)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hint_const : ∫ ω, htUnitOutcome M D r i t a ω ∂(M.jointMeasure f (Measure.dirac w)) =
      (exposureIndicator M.graph r i t a w / exposureProb M.graph D r i t a) *
        ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w)) := by
    have hae : htUnitOutcome M D r i t a =ᵐ[M.jointMeasure f (Measure.dirac w)]
        fun ω ↦ (exposureIndicator M.graph r i t a w / exposureProb M.graph D r i t a) *
          M.outcome i t ω := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp [htUnitOutcome_apply, hω]
    rw [integral_congr_ae hae, integral_const_mul]
  rw [hint_const]; ring

private lemma sum_exposureIndicator_mul_measureReal_singleton {N T : ℕ}
    (G : Fin T → SimpleGraph (Fin N)) (D : Measure (TreatmentMatrix N T)) [IsFiniteMeasure D]
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    ∑ w : TreatmentMatrix N T, exposureIndicator G r i t a w * D.real {w} =
      exposureProb G D r i t a := by
  classical
  let s : Finset (TreatmentMatrix N T) :=
    (univ : Finset (TreatmentMatrix N T)).filter fun w ↦ w ∈ exposureEvent G r i t a
  have hsum : (∑ w : TreatmentMatrix N T, exposureIndicator G r i t a w * D.real {w}) =
      ∑ w ∈ s, D.real {w} := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ exposureEvent G r i t a <;> simp [hw]
  have heq : (s : Set (TreatmentMatrix N T)) = exposureEvent G r i t a := by
    ext w; simp [s]
  rw [hsum, sum_measureReal_singleton s, heq, exposureProb_def]

/-- **Bias bound for the truncated Horvitz--Thompson estimator**:
for any design `D` with positive exposure probabilities
`∀ i t a, 0 < exposureProb M.graph D r i t a`,
`|E[htEstimator M D r] - M.ate f| ≤ 2 * Real.exp (-r / tMix)`. -/
theorem abs_integral_htEstimator_sub_ate_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ)
    (hp : ∀ i t a, 0 < exposureProb M.graph D r i t a) :
    |∫ ω, htEstimator M D r ω ∂(M.jointMeasure f D) - M.ate f| ≤
      2 * Real.exp (-(r : ℝ) / tMix) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have h1 : ∫ ω, htEstimator M D r ω ∂(M.jointMeasure f D) = 0 := by simp
    have h2 : M.ate f = 0 := by simp [InterferenceModel.ate_def]
    rw [h1, h2, sub_self, abs_zero]; positivity
  rcases eq_or_ne T 0 with rfl | hT
  · have h1 : ∫ ω, htEstimator M D r ω ∂(M.jointMeasure f D) = 0 := by simp
    have h2 : M.ate f = 0 := by simp [InterferenceModel.ate_def]
    rw [h1, h2, sub_self, abs_zero]; positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
  have harm (i : Fin N) (t : Fin T) (a : Bool) :
      |∫ ω, htUnitOutcome M D r i t a ω ∂(M.jointMeasure f D) -
        ∫ ω, M.outcome i t ω
          ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T a)))| ≤
          Real.exp (-(r : ℝ) / tMix) := by
    classical
    rw [integral_htUnitOutcome_eq_cond_sum]
    have hprob_sum :
        ∑ w : TreatmentMatrix N T,
          exposureIndicator M.graph r i t a w * (D.real {w} / exposureProb M.graph D r i t a) =
            1 := by
      have hrw : (∑ w : TreatmentMatrix N T,
          exposureIndicator M.graph r i t a w * (D.real {w} / exposureProb M.graph D r i t a)) =
          (∑ w : TreatmentMatrix N T, exposureIndicator M.graph r i t a w * D.real {w}) /
            exposureProb M.graph D r i t a := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hrw, sum_exposureIndicator_mul_measureReal_singleton, div_self (hp i t a).ne']
    have hdiff :
        (∑ w : TreatmentMatrix N T,
          exposureIndicator M.graph r i t a w * (D.real {w} / exposureProb M.graph D r i t a) *
            ∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w))) -
          ∫ ω, M.outcome i t ω
            ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T a))) =
        ∑ w : TreatmentMatrix N T,
          (exposureIndicator M.graph r i t a w * (D.real {w} / exposureProb M.graph D r i t a)) *
            (∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac w)) -
              ∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T a)))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
    rw [hdiff]
    calc |∑ w : TreatmentMatrix N T, _|
      _ ≤ ∑ w : TreatmentMatrix N T,
            |(exposureIndicator M.graph r i t a w *
                (D.real {w} / exposureProb M.graph D r i t a)) * _| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : TreatmentMatrix N T,
            (exposureIndicator M.graph r i t a w *
                (D.real {w} / exposureProb M.graph D r i t a)) *
              Real.exp (-(r : ℝ) / tMix) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hwt : 0 ≤ exposureIndicator M.graph r i t a w *
              (D.real {w} / exposureProb M.graph D r i t a) :=
            mul_nonneg (exposureIndicator_mem_Icc M.graph r i t a w).1
              (div_nonneg measureReal_nonneg (hp i t a).le)
          rw [abs_mul, abs_of_nonneg hwt]
          by_cases hw : w ∈ exposureEvent M.graph r i t a
          · refine mul_le_mul_of_nonneg_left ?_ hwt
            exact abs_integral_outcome_dirac_sub_le M f hm r i t fun p hp' ↦
              by simpa using (mem_exposureEvent_iff.mp hw p hp')
          · simp [exposureIndicator_of_notMem hw]
      _ = Real.exp (-(r : ℝ) / tMix) := by
          rw [← Finset.sum_mul, hprob_sum, one_mul]
  have hint_est :
      ∫ ω, htEstimator M D r ω ∂(M.jointMeasure f D) =
        (1 / ((N : ℝ) * T)) * ∑ i : Fin N, ∑ t : Fin T,
          (∫ ω, htUnitOutcome M D r i t true ω ∂(M.jointMeasure f D) -
            ∫ ω, htUnitOutcome M D r i t false ω ∂(M.jointMeasure f D)) := by
    rw [htEstimator_def, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun i _ ↦
      (memLp_finsetSum univ fun t _ ↦ memLp_two_htTerm M f D r i t).integrable one_le_two]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun t _ ↦ (memLp_two_htTerm M f D r i t).integrable one_le_two]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [htTerm_def]
    exact integral_sub
      ((memLp_two_htUnitOutcome M f D r i t true).integrable one_le_two)
      ((memLp_two_htUnitOutcome M f D r i t false).integrable one_le_two)
  rw [hint_est, M.ate_def f, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * T))]
  have hsum :
      |∑ i : Fin N, (∑ t : Fin T,
          (∫ ω, htUnitOutcome M D r i t true ω ∂(M.jointMeasure f D) -
            ∫ ω, htUnitOutcome M D r i t false ω ∂(M.jointMeasure f D))) -
        ∑ i : Fin N, ∑ t : Fin T,
          (∫ ω, M.outcome i t ω ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T true))) -
            ∫ ω, M.outcome i t ω
              ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T false))))| ≤
        (N : ℝ) * ((T : ℝ) * (2 * Real.exp (-(r : ℝ) / tMix))) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin N, _|
      _ ≤ ∑ i : Fin N, |∑ t : Fin T, _| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin N, ∑ t : Fin T,
            |(∫ ω, htUnitOutcome M D r i t true ω ∂(M.jointMeasure f D) -
              ∫ ω, htUnitOutcome M D r i t false ω ∂(M.jointMeasure f D)) -
            (∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T true))) -
              ∫ ω, M.outcome i t ω
                ∂(M.jointMeasure f (Measure.dirac (allTreatmentMatrix N T false))))| :=
          Finset.sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ∑ _t : Fin T, (2 * Real.exp (-(r : ℝ) / tMix)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          have h1 := harm i t true
          have h0 := harm i t false
          have hrew (a b c d : ℝ) : (a - b) - (c - d) = (a - c) - (b - d) := by ring
          rw [hrew]
          exact (abs_sub _ _).trans (by linarith)
      _ = (N : ℝ) * ((T : ℝ) * (2 * Real.exp (-(r : ℝ) / tMix))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc (1 / ((N : ℝ) * T)) * _
    _ ≤ (1 / ((N : ℝ) * T)) * ((N : ℝ) * ((T : ℝ) * (2 * Real.exp (-(r : ℝ) / tMix)))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * Real.exp (-(r : ℝ) / tMix) := by field_simp [hN_pos.ne', hT_pos.ne']

/-- Vertical-design specialization of `abs_integral_htEstimator_sub_ate_le` (`0 < exposureProb`
holds automatically under `V.design`). -/
theorem abs_integral_htEstimator_verticalDesign_sub_ate_le {ℓ : ℕ}
    (M : InterferenceModel N T S) (f : Measure S) [IsProbabilityMeasure f]
    (V : VerticalDesign N T ℓ) {tMix : ℝ} (hm : M.IsRapidMixing tMix) (r : ℕ) :
    |∫ ω, htEstimator M V.design r ω ∂(M.jointMeasure f V.design) - M.ate f| ≤
      2 * Real.exp (-(r : ℝ) / tMix) :=
  abs_integral_htEstimator_sub_ate_le M f V.design hm r fun i t a ↦
    V.exposureProb_pos M.graph r i t a

end TVDecayAndBias

end Papers.arxiv_2511_06685

end
end
