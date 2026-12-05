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

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_2511_06685.Bias

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional Outcome Covariance and Close-By Horvitz--Thompson Bounds

Formalization of two-time Markov projections, conditional outcome covariance decay, general and
vertical-design close-by Horvitz--Thompson covariance bounds, and space-time cluster sets for
Su Jia, Peter Frazier, Nathan Kallus, and Christina Lee Yu, *"Experimentation Under Non-stationary
Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.abs_covariance_le_sqrt_integral_sq_mul`: second-moment Cauchy--Schwarz
  covariance inequality.
* `Papers.arxiv_2511_06685.InterferenceModel.map_pair_unitPrefixMeasure`,
  `Papers.arxiv_2511_06685.InterferenceModel.map_pair_unitTrajMeasure`: two-time Markov
  projection laws without Borel or countability assumptions on the state space `S`.
* `Papers.arxiv_2511_06685.tvDist_cond_state_jointMeasure_dirac_le`,
  `Papers.arxiv_2511_06685.abs_covariance_outcome_dirac_of_ne`,
  `Papers.arxiv_2511_06685.abs_covariance_outcome_dirac_of_lt`,
  `Papers.arxiv_2511_06685.abs_covariance_outcome_dirac_le`: conditional-state total-variation
  decay and conditional-outcome covariance bounds.
* `Papers.arxiv_2511_06685.abs_covariance_htTerm_le`,
  `Papers.arxiv_2511_06685.abs_covariance_htTerm_le_of_eq`,
  `Papers.arxiv_2511_06685.abs_covariance_htTerm_verticalDesign_le`: general and vertical-design
  close-by covariance bounds.
* `Papers.arxiv_2511_06685.stClusters`, `Papers.arxiv_2511_06685.stClusters_def`,
  `Papers.arxiv_2511_06685.mem_stClusters_iff`, `Papers.arxiv_2511_06685.stClusters_nonempty`,
  `Papers.arxiv_2511_06685.stClusters_mono`,
  `Papers.arxiv_2511_06685.exposureProb_verticalDesign_le_half`: clusters touched by truncated
  neighborhoods and `1 / 2` vertical-design probability upper bound.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Appendix B, Lemma `\label{lem:close-by}` (lines 929--932): `abs_covariance_htTerm_le`,
    `abs_covariance_htTerm_le_of_eq`, `abs_covariance_htTerm_verticalDesign_le`.
  - Appendix B, Proposition *"Law of Total Covariance"* (lines 955--959):
    `ProbabilityTheory.integral_condCovGiven_add_covariance` (from
    `PaperLib.Probability.Moments.ConditionalCovariance`).
  - Appendix B.1, Lemma `\label{lem:low_cov}` (lines 974--980) and Lemma `\label{lem:cond_ind}`
    (lines 1002--1007): `ProbabilityTheory.abs_covariance_comp_le_of_ae_probTvDist_le` and
    `ProbabilityTheory.cond_real_apply_eq_tsum_cond_mul_of_countable` (from
    `PaperLib.Probability.Moments.TvCovariance`).
  - Appendix B.1, Lemma `\label{lem:cov_states}` (lines 1029--1037):
    `tvDist_cond_state_jointMeasure_dirac_le`.
  - Appendix B.1, Lemma `\label{lem:cov_outcomes}` (lines 1059--1062):
    `abs_covariance_outcome_dirac_of_ne`, `abs_covariance_outcome_dirac_of_lt`,
    `abs_covariance_outcome_dirac_le`.

## Formalization Notes

* Appendix B.1, Lemma `\label{lem:cov_outcomes}` (`_main.tex:1059--1062`) states
  $\mathrm{Cov}(Y_{it}, Y_{i't'} \mid W = w) \le
  \exp(-|t - \tau^\star(i,i';t)| / t_{\mathrm{mix}})$ for all $t' \le t$, which does not hold on
  the diagonal $(i', t') = (i, t)$ (when $\mathrm{Var}(Y_{it} \mid W = w)$ does not decay) and
  writes $\tau^\star(i, i; t) > t$; for distinct pairs $(i, t) \ne (i', t')$ with $t' \le t$, the
  bound holds with exponent $-(t - t') / t_{\mathrm{mix}}$ (and vanishes identically when
  $i \ne i'$); see `README.md#formalization-notes` and `exists_cov_outcomes_counterexample` in
  `Counterexamples.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2511_06685

/-! ### Section 1: Two-Time Markov Projections and Outcome Covariance -/

section TwoTimeAndCovariance

private lemma abs_covariance_le_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √Var[X; μ] * √Var[Y; μ] := by
  have h := (abs_condCov_ae_le_sqrt_condVar_mul (m := (⊥ : MeasurableSpace Ω)) hX hY).exists
  rcases h with ⟨ω, hω⟩
  rw [← condCov_self (⊥ : MeasurableSpace Ω) X μ, ← condCov_self (⊥ : MeasurableSpace Ω) Y μ,
    condCov_bot, condCov_bot, condCov_bot] at hω
  simpa [covariance_self hX.aemeasurable, covariance_self hY.aemeasurable] using hω

/-- Second-moment version of covariance Cauchy--Schwarz on a probability space. -/
theorem abs_covariance_le_sqrt_integral_sq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(∫ ω, X ω ^ 2 ∂μ) * √(∫ ω, Y ω ^ 2 ∂μ) := by
  refine (abs_covariance_le_sqrt_variance_mul hX hY).trans ?_
  exact mul_le_mul
    (Real.sqrt_le_sqrt (variance_le_expectation_sq hX.aestronglyMeasurable))
    (Real.sqrt_le_sqrt (variance_le_expectation_sq hY.aestronglyMeasurable))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

private lemma measurable_last_pair (k : ℕ) (t₀ : Fin (k + 1)) :
    Measurable (fun x : Fin (k + 1) → S ↦ (x t₀, x (Fin.last k))) :=
  (measurable_pi_apply t₀).prodMk (measurable_pi_apply (Fin.last k))

private lemma snocMeasurableEquiv_comp_pair {k : ℕ} (t₀ : Fin (k + 1)) :
    (fun x : Fin (k + 2) → S ↦ (x t₀.castSucc, x (Fin.last (k + 1)))) ∘
      (snocMeasurableEquiv k S) =
      fun p : (Fin (k + 1) → S) × S ↦ (p.1 t₀, p.2) := by
  ext ⟨x, s⟩ <;> simp

private lemma map_pair_stepKernel_compProd {k : ℕ} (μ : Measure (Fin (k + 1) → S))
    [IsProbabilityMeasure μ] (κstep : Kernel S S) [IsMarkovKernel κstep]
    (t₀ : Fin (k + 1)) :
    (μ ⊗ₘ (κstep.comap (fun x : Fin (k + 1) → S ↦ x (Fin.last k))
        (measurable_pi_apply (Fin.last k)))).map
        (fun p : (Fin (k + 1) → S) × S ↦ (p.1 t₀, p.2)) =
      ((μ.map (fun x ↦ (x t₀, x (Fin.last k)))) ⊗ₘ
        (κstep.comap Prod.snd measurable_snd)).map
          (fun q : (S × S) × S ↦ (q.1.1, q.2)) := by
  let π : (Fin (k + 1) → S) → S × S := fun x ↦ (x t₀, x (Fin.last k))
  have hπ : Measurable π := measurable_last_pair k t₀
  have h1 : Measurable (fun p : (Fin (k + 1) → S) × S ↦ (p.1 t₀, p.2)) :=
    ((measurable_pi_apply t₀).comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun q : (S × S) × S ↦ (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext A hA
  rw [Measure.map_apply h1 hA, Measure.map_apply h2 hA,
    Measure.compProd_apply (h1 hA), Measure.compProd_apply (h2 hA)]
  let κ' : Kernel (S × S) S := κstep.comap Prod.snd measurable_snd
  have hmk : Measurable fun p : S × S ↦
      κ' p (Prod.mk p ⁻¹' ((fun q : (S × S) × S ↦ (q.1.1, q.2)) ⁻¹' A)) :=
    Kernel.measurable_kernel_prodMk_left (h2 hA)
  change _ = ∫⁻ p, κ' p (Prod.mk p ⁻¹' ((fun q : (S × S) × S ↦ (q.1.1, q.2)) ⁻¹' A)) ∂(μ.map π)
  rw [lintegral_map hmk hπ]
  refine lintegral_congr fun x ↦ ?_
  simp only [κ', Kernel.comap_apply, π]
  congr 1

/-- Two-time joint distribution of `(S_{i, t'}, S_{i, k})` under `M.unitPrefixMeasure f w i k`
equals `((M.unitTransitionFromTo w i 0 t'.val) ∘ₘ f) ⊗ₘ (M.unitTransitionFromTo w i t'.val k)`
whenever `k ≤ T`. -/
theorem InterferenceModel.map_pair_unitPrefixMeasure (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N)
    {k : ℕ} (hk : k ≤ T) (t' : Fin (k + 1)) :
    (M.unitPrefixMeasure f w i k).map (fun x : Fin (k + 1) → S ↦ (x t', x (Fin.last k))) =
      ((M.unitTransitionFromTo w i 0 t'.val) ∘ₘ f) ⊗ₘ
        (M.unitTransitionFromTo w i t'.val k) := by
  induction k with
  | zero =>
    obtain rfl := Fin.eq_zero t'
    have hconst : Measurable (fun s (_ : Fin 1) ↦ s : S → Fin 1 → S) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [M.unitPrefixMeasure_zero,
      Measure.map_map (measurable_last_pair 0 0) hconst]
    have hdiag : (fun x : Fin 1 → S ↦ (x 0, x (Fin.last 0))) ∘
        (fun s (_ : Fin 1) ↦ s) = fun s ↦ (s, s) := by ext s <;> rfl
    rw [hdiag, Fin.val_zero, M.unitTransitionFromTo_self, Measure.id_comp, Measure.compProd_id]
    rfl
  | succ k ih =>
    have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) hk
    refine Fin.lastCases ?_ (fun t₀ ↦ ?_) t'
    · have hmeas : Measurable (fun x : Fin (k + 2) → S ↦ x (Fin.last (k + 1))) :=
        measurable_pi_apply _
      have hdiag : Measurable (fun s : S ↦ (s, s)) := measurable_id.prodMk measurable_id
      change (M.unitPrefixMeasure f w i (k + 1)).map
          ((fun s : S ↦ (s, s)) ∘ (fun x : Fin (k + 2) → S ↦ x (Fin.last (k + 1)))) = _
      rw [← Measure.map_map hdiag hmeas, M.map_last_unitPrefixMeasure f w i (k + 1),
        Fin.val_last, M.unitTransitionFromTo_self, Measure.compProd_id]
      rfl
    · rw [Fin.val_castSucc, M.unitPrefixMeasure_succ,
        Measure.map_map (measurable_last_pair (k + 1) t₀.castSucc)
          (snocMeasurableEquiv k S).measurable,
        snocMeasurableEquiv_comp_pair t₀]
      let κstep : Kernel S S :=
        M.transition i ⟨k, hkT⟩ (localTreatment M.graph w ⟨k, hkT⟩ i)
      have hstep_eq : M.stepKernel w i k =
          κstep.comap (fun x : Fin (k + 1) → S ↦ x (Fin.last k))
            (measurable_pi_apply (Fin.last k)) := by
        simp only [M.stepKernel_def, hkT, ↓reduceDIte, κstep]
      rw [hstep_eq, map_pair_stepKernel_compProd (M.unitPrefixMeasure f w i k) κstep t₀,
        ih hkT.le t₀]
      have hcomp_eq :
          (((M.unitTransitionFromTo w i 0 t₀.val ∘ₘ f) ⊗ₘ M.unitTransitionFromTo w i t₀.val k) ⊗ₘ
            κstep.comap Prod.snd measurable_snd).map
              (fun q : (S × S) × S ↦ (q.1.1, q.2)) =
            (M.unitTransitionFromTo w i 0 t₀.val ∘ₘ f) ⊗ₘ
              (κstep ∘ₖ M.unitTransitionFromTo w i t₀.val k) := by
        have h2 : Measurable (fun q : (S × S) × S ↦ (q.1.1, q.2)) :=
          (measurable_fst.comp measurable_fst).prodMk measurable_snd
        ext A hA
        rw [Measure.map_apply h2 hA, Measure.compProd_apply (h2 hA), Measure.compProd_apply hA,
          Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (h2 hA))]
        refine lintegral_congr fun s' ↦ ?_
        rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hA)]
        refine lintegral_congr fun s ↦ ?_
        simp only [Kernel.comap_apply]
        congr 1
      rw [hcomp_eq, ← M.unitTransitionFromTo_succ_of_le w i (Nat.le_of_lt_succ t₀.isLt) hkT]

/-- Two-time joint distribution of `(S_{i, t'}, S_{i, t})` under `M.unitTrajMeasure f w i` when
`t'.val ≤ t.val`. -/
theorem InterferenceModel.map_pair_unitTrajMeasure (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N)
    {t' t : Fin T} (htt' : t'.val ≤ t.val) :
    (M.unitTrajMeasure f w i).map (fun x : Fin (T + 1) → S ↦ (x t'.castSucc, x t.castSucc)) =
      ((M.unitTransitionFromTo w i 0 t'.val) ∘ₘ f) ⊗ₘ
        (M.unitTransitionFromTo w i t'.val t.val) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ T) (t₀ t₁ : Fin (k + 1)), t₀.val ≤ t₁.val →
      (M.unitPrefixMeasure f w i k).map (fun x : Fin (k + 1) → S ↦ (x t₀, x t₁)) =
        ((M.unitTransitionFromTo w i 0 t₀.val) ∘ₘ f) ⊗ₘ
          (M.unitTransitionFromTo w i t₀.val t₁.val) := by
    intro k hk t₀ t₁ hle
    induction k with
    | zero =>
      obtain rfl := Fin.eq_zero t₀; obtain rfl := Fin.eq_zero t₁
      exact M.map_pair_unitPrefixMeasure f w i hk 0
    | succ k ih =>
      revert hle
      refine Fin.lastCases (fun _ ↦ ?_) (fun t₁' hle' ↦ ?_) t₁
      · simpa using M.map_pair_unitPrefixMeasure f w i hk t₀
      · have hle'' : t₀.val ≤ t₁'.val := hle'
        have ht₀_lt : t₀.val < k + 1 := lt_of_le_of_lt hle'' t₁'.isLt
        let t₀' : Fin (k + 1) := ⟨t₀.val, ht₀_lt⟩
        have hcomp : (fun x : Fin (k + 2) → S ↦ (x t₀, x t₁'.castSucc)) =
            (fun y : Fin (k + 1) → S ↦ (y t₀', y t₁')) ∘ Fin.init := by
          ext x <;> rfl
        have hmeas_pair : Measurable (fun y : Fin (k + 1) → S ↦ (y t₀', y t₁')) :=
          (measurable_pi_apply t₀').prodMk (measurable_pi_apply t₁')
        have hmeas_init : Measurable (Fin.init : (Fin (k + 2) → S) → (Fin (k + 1) → S)) :=
          measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
        rw [hcomp, ← Measure.map_map hmeas_pair hmeas_init,
          M.map_init_unitPrefixMeasure_succ f w i k]
        exact ih (Nat.le_of_succ_le hk) t₀' t₁' hle''
  rw [M.unitTrajMeasure_def]
  exact haux T le_rfl t'.castSucc t.castSucc htt'

/-- Conditional total-variation decay for `S_{it}` given an `S_{i't'}`-measurable event. -/
theorem tvDist_cond_state_jointMeasure_dirac_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ) {tMix : ℝ}
    (hm : M.IsRapidMixing tMix) (w : TreatmentMatrix N T) (i i' : Fin N) (t' t : Fin T)
    (hlit : lastInteractionTime V M.graph i i' t' ≤ t.val) {B : Set S}
    (hB : MeasurableSet B)
    (hB_pos : (M.jointMeasure f (Measure.dirac w)) {ω | ω.2.1 i' t'.castSucc ∈ B} ≠ 0) :
    (1 / 2 : ℝ) * tvDist
        (((M.jointMeasure f (Measure.dirac w))[|(fun ω ↦ ω.2.1 i' t'.castSucc) ⁻¹' B]).map
          (fun ω ↦ ω.2.1 i t.castSucc))
        ((M.jointMeasure f (Measure.dirac w)).map (fun ω ↦ ω.2.1 i t.castSucc)) ≤
      Real.exp (-((t.val - lastInteractionTime V M.graph i i' t' : ℕ) : ℝ) / tMix) := by
  let P := M.jointMeasure f (Measure.dirac w)
  let Xit : SampleSpace N T S → S := fun ω ↦ ω.2.1 i t.castSucc
  let Xi't' : SampleSpace N T S → S := fun ω ↦ ω.2.1 i' t'.castSucc
  have hXit : Measurable Xit :=
    (measurable_pi_apply t.castSucc).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))
  have hXi't' : Measurable Xi't' :=
    (measurable_pi_apply t'.castSucc).comp ((measurable_pi_apply i').comp
      (measurable_fst.comp measurable_snd))
  have hmap_unit (u : Fin N) (τ : Fin T) :
      P.map (fun ω : SampleSpace N T S ↦ ω.2.1 u τ.castSucc) =
        (M.unitTransitionFromTo w u 0 τ.val) ∘ₘ f := by
    have hcomp : (fun ω : SampleSpace N T S ↦ ω.2.1 u τ.castSucc) =
        (fun x : Fin (T + 1) → S ↦ x τ.castSucc) ∘ (Function.eval u) ∘ Prod.fst ∘ Prod.snd := rfl
    have h1 : P.map Prod.snd = (M.condTrajMeasure f w).prod M.condNoiseMeasure := by
      rw [← Measure.snd]; exact M.snd_jointMeasure_dirac f w
    have h2 : ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map Prod.fst =
        M.condTrajMeasure f w := by rw [← Measure.fst, Measure.fst_prod]
    have h3 : (M.condTrajMeasure f w).map (Function.eval u) = M.unitTrajMeasure f w u := by
      rw [M.condTrajMeasure_def]
      exact (measurePreserving_eval (fun j ↦ M.unitTrajMeasure f w j) u).map_eq
    have h4 := M.map_eval_unitTrajMeasure f w u τ.castSucc
    rw [Fin.val_castSucc] at h4
    rw [hcomp, ← Measure.map_map (measurable_pi_apply τ.castSucc)
        ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)),
      ← Measure.map_map (measurable_pi_apply u) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, h1, h2, h3, h4]
  by_cases hii' : i = i'
  · subst hii'
    set τstar : ℕ := lastInteractionTime V M.graph i i t'
    have hτstar_eq : τstar = (t'.val / ℓ + 1) * ℓ := lastInteractionTime_self V M.graph i t'
    have ht'_lt : t'.val < τstar := by
      rw [hτstar_eq]
      have := Nat.lt_div_mul_add V.blockLen_pos (a := t'.val)
      linarith [Nat.div_add_mod t'.val ℓ]
    have hτstar_le : τstar ≤ t.val := hlit
    have htt' : t'.val ≤ t.val := le_trans ht'_lt.le hτstar_le
    let μt' : Measure S := (M.unitTransitionFromTo w i 0 t'.val) ∘ₘ f
    let η : Kernel S S := M.unitTransitionFromTo w i t'.val τstar
    let κ : Kernel S S := M.unitTransitionFromTo w i τstar t.val
    have hjoint_traj : (M.unitTrajMeasure f w i).map
        (fun x : Fin (T + 1) → S ↦ (x t'.castSucc, x t.castSucc)) = μt' ⊗ₘ (κ ∘ₖ η) := by
      rw [M.map_pair_unitTrajMeasure f w i htt',
        M.unitTransitionFromTo_comp w i ht'_lt.le hτstar_le t.isLt.le]
    have hjoint_P : P.map (fun ω : SampleSpace N T S ↦ (Xi't' ω, Xit ω)) = μt' ⊗ₘ (κ ∘ₖ η) := by
      have hcomp : (fun ω : SampleSpace N T S ↦ (Xi't' ω, Xit ω)) =
          (fun x : Fin (T + 1) → S ↦ (x t'.castSucc, x t.castSucc)) ∘
            (Function.eval i) ∘ Prod.fst ∘ Prod.snd := rfl
      have h1 : P.map Prod.snd = (M.condTrajMeasure f w).prod M.condNoiseMeasure := by
        rw [← Measure.snd]; exact M.snd_jointMeasure_dirac f w
      have h2 : ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map Prod.fst =
          M.condTrajMeasure f w := by rw [← Measure.fst, Measure.fst_prod]
      have h3 : (M.condTrajMeasure f w).map (Function.eval i) = M.unitTrajMeasure f w i := by
        rw [M.condTrajMeasure_def]
        exact (measurePreserving_eval (fun j ↦ M.unitTrajMeasure f w j) i).map_eq
      rw [hcomp, ← Measure.map_map ((measurable_pi_apply t'.castSucc).prodMk
          (measurable_pi_apply t.castSucc)) ((measurable_pi_apply i).comp
            (measurable_fst.comp measurable_snd)),
        ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_snd),
        ← Measure.map_map measurable_fst measurable_snd, h1, h2, h3, hjoint_traj]
    have hP_B_eq : P (Xi't' ⁻¹' B) = μt' B := by
      rw [← Measure.map_apply hXi't' hB]
      exact congrArg (fun ν : Measure S ↦ ν B) (hmap_unit i t')
    have hμB_ne : μt' B ≠ 0 := hP_B_eq ▸ hB_pos
    have : IsProbabilityMeasure (μt'[|B]) := cond_isProbabilityMeasure hμB_ne
    have hcond_map : ((P[|Xi't' ⁻¹' B]).map Xit) = κ ∘ₘ (η ∘ₘ (μt'[|B])) := by
      ext A hA
      rw [Measure.map_apply hXit hA, cond_apply (hXi't' hB), hP_B_eq]
      have hinter_eq : P (Xi't' ⁻¹' B ∩ Xit ⁻¹' A) =
          (P.map (fun ω ↦ (Xi't' ω, Xit ω))) (B ×ˢ A) := by
        rw [Measure.map_apply (hXi't'.prodMk hXit) (hB.prod hA)]; rfl
      rw [hinter_eq, hjoint_P, Measure.compProd_apply_prod hB hA,
        Measure.comp_assoc, Measure.bind_apply hA (κ ∘ₖ η).aemeasurable,
        ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mul_comm]
    have hmarg_map : P.map Xit = κ ∘ₘ ((M.unitTransitionFromTo w i 0 τstar) ∘ₘ f) := by
      rw [hmap_unit i t, ← M.unitTransitionFromTo_comp w i (Nat.zero_le τstar) hτstar_le t.isLt.le,
        Measure.comp_assoc]
    rw [hcond_map, hmarg_map]
    have htv := M.tvDist_unitTransitionFromTo_comp_le hm w i hτstar_le t.isLt.le
      (η ∘ₘ (μt'[|B])) ((M.unitTransitionFromTo w i 0 τstar) ∘ₘ f)
    have h2 : tvDist (η ∘ₘ (μt'[|B])) ((M.unitTransitionFromTo w i 0 τstar) ∘ₘ f) ≤ 2 := by
      have hadd := tvDist_le_add (μ := η ∘ₘ (μt'[|B]))
        (ν := (M.unitTransitionFromTo w i 0 τstar) ∘ₘ f)
      rwa [probReal_univ, probReal_univ, one_add_one_eq_two] at hadd
    have hle := mul_le_mul_of_nonneg_left h2
      (Real.exp_pos (-((t.val - τstar : ℕ) : ℝ) / tMix)).le
    linarith
  · have hi_traj : iIndepFun (fun u (x : Fin N → Fin (T + 1) → S) ↦ x u)
        (M.condTrajMeasure f w) := by
      rw [M.condTrajMeasure_def]
      exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hcoord : IndepFun (fun x : Fin N → Fin (T + 1) → S ↦ x i t.castSucc)
        (fun x ↦ x i' t'.castSucc) (M.condTrajMeasure f w) :=
      (hi_traj.indepFun hii').comp (measurable_pi_apply t.castSucc)
        (measurable_pi_apply t'.castSucc)
    have hP_proj (E : Set (Fin N → Fin (T + 1) → S)) (hE : MeasurableSet E) :
        P (Prod.snd ⁻¹' (Prod.fst ⁻¹' E)) = M.condTrajMeasure f w E := by
      have hsnd := M.snd_jointMeasure_dirac f w
      rw [Measure.snd] at hsnd
      have hfst : ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map Prod.fst =
          M.condTrajMeasure f w := by rw [← Measure.fst, Measure.fst_prod]
      rw [← Measure.map_apply measurable_snd (measurable_fst hE), hsnd,
        ← Measure.map_apply measurable_fst hE, hfst]
    have hP_B_ne : P (Xi't' ⁻¹' B) ≠ 0 := hB_pos
    have hcond_eq : (P[|Xi't' ⁻¹' B]).map Xit = P.map Xit := by
      ext A hA
      let A₀ : Set (Fin N → Fin (T + 1) → S) :=
        (fun x ↦ x i t.castSucc) ⁻¹' A
      let B₀ : Set (Fin N → Fin (T + 1) → S) :=
        (fun x ↦ x i' t'.castSucc) ⁻¹' B
      have hA₀ : MeasurableSet A₀ :=
        ((measurable_pi_apply t.castSucc).comp (measurable_pi_apply i)) hA
      have hB₀ : MeasurableSet B₀ :=
        ((measurable_pi_apply t'.castSucc).comp (measurable_pi_apply i')) hB
      have hP_A : P (Xit ⁻¹' A) = M.condTrajMeasure f w A₀ := hP_proj A₀ hA₀
      have hP_B : P (Xi't' ⁻¹' B) = M.condTrajMeasure f w B₀ := hP_proj B₀ hB₀
      have hP_AB : P (Xi't' ⁻¹' B ∩ Xit ⁻¹' A) = M.condTrajMeasure f w (A₀ ∩ B₀) := by
        rw [Set.inter_comm (Xi't' ⁻¹' B) (Xit ⁻¹' A)]
        exact hP_proj (A₀ ∩ B₀) (hA₀.inter hB₀)
      rw [Measure.map_apply hXit hA, Measure.map_apply hXit hA, cond_apply (hXi't' hB), hP_AB,
        hcoord.measure_inter_preimage_eq_mul A B hA hB]
      change (P (Xi't' ⁻¹' B))⁻¹ * (M.condTrajMeasure f w A₀ * M.condTrajMeasure f w B₀) =
        P (Xit ⁻¹' A)
      rw [← hP_A, ← hP_B, mul_comm (P (Xit ⁻¹' A)), ← mul_assoc,
        ENNReal.inv_mul_cancel hP_B_ne (measure_ne_top P _), one_mul]
    rw [hcond_eq, tvDist_self, mul_zero]
    exact (Real.exp_pos _).le

private lemma map_noise_jointMeasure_full (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D] :
    (M.jointMeasure f D).map (fun ω : SampleSpace N T S ↦ ω.2.2) = M.condNoiseMeasure := by
  have h1 : (M.jointMeasure f D).map Prod.snd = M.condSampleKernel f ∘ₘ D := by
    rw [← Measure.snd, M.jointMeasure_def, Measure.snd_compProd]
  have h2 : (M.condSampleKernel f ∘ₘ D).map Prod.snd = M.condNoiseMeasure := by
    rw [Measure.map_comp _ _ measurable_snd]
    have hk : (M.condSampleKernel f).map Prod.snd = Kernel.const _ M.condNoiseMeasure := by
      ext w
      rw [Kernel.map_apply _ measurable_snd, M.condSampleKernel_apply,
        ← Measure.snd, Measure.snd_prod, Kernel.const_apply]
    rw [hk]
    ext B hB
    rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
    simp
  have hcomp : (fun ω : SampleSpace N T S ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_snd, h1, h2]

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hfst : (μ.prod ν) (Prod.fst ⁻¹' A) = μ A := by
    rw [← Measure.map_apply measurable_fst hA, ← Measure.fst, Measure.fst_prod]
  have hsnd : (μ.prod ν) (Prod.snd ⁻¹' B) = ν B := by
    rw [← Measure.map_apply measurable_snd hB, ← Measure.snd, Measure.snd_prod]
  have hinter : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := rfl
  rw [hinter, hfst, hsnd, Measure.prod_prod]

private lemma covariance_traj_noise_eq_zero (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (w : TreatmentMatrix N T)
    {φ : (Fin N → Fin (T + 1) → S) → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ C, ∀ x, |φ x| ≤ C)
    (i' : Fin N) (t' : Fin T) :
    cov[fun ω : SampleSpace N T S ↦ φ ω.2.1, fun ω ↦ ω.2.2 i' t';
        M.jointMeasure f (Measure.dirac w)] = 0 := by
  let P := M.jointMeasure f (Measure.dirac w)
  let Q := (M.condTrajMeasure f w).prod M.condNoiseMeasure
  have hφQ : MemLp (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ φ p.1) 2 Q := by
    rcases hφ_bdd with ⟨C, hC⟩
    exact MemLp.of_bound (hφ.comp measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hC p.1)
  have hε_meas : Measurable (fun ε : Fin N → Fin T → ℝ ↦ ε i' t') :=
    (measurable_pi_apply t').comp (measurable_pi_apply i')
  have hεQ : MemLp (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ p.2 i' t')
      2 Q := by
    have hP_eq : P.map Prod.snd = Q := by rw [← Measure.snd, M.snd_jointMeasure_dirac f w]
    have hm : MemLp (fun ω : SampleSpace N T S ↦ ω.2.2 i' t') 2 P :=
      M.memLp_two_noise f (Measure.dirac w) i' t'
    rw [← hP_eq]
    exact (memLp_map_measure_iff (hε_meas.comp measurable_snd).aestronglyMeasurable
      measurable_snd.aemeasurable).mpr hm
  have hP_eq : P.map Prod.snd = Q := by rw [← Measure.snd, M.snd_jointMeasure_dirac f w]
  have hcov_map : cov[fun ω : SampleSpace N T S ↦ φ ω.2.1, fun ω ↦ ω.2.2 i' t'; P] =
      cov[fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ φ p.1,
        fun p ↦ p.2 i' t'; Q] := by
    have hm := covariance_map_fun
      (X := fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ φ p.1)
      (Y := fun p ↦ p.2 i' t') (Z := (Prod.snd : SampleSpace N T S → _))
      (hφ.comp measurable_fst).aestronglyMeasurable
      (hε_meas.comp measurable_snd).aestronglyMeasurable measurable_snd.aemeasurable (μ := P)
    rw [hP_eq] at hm
    exact hm.symm
  rw [hcov_map]
  have hind : IndepFun (fun p : (Fin N → Fin (T + 1) → S) × (Fin N → Fin T → ℝ) ↦ φ p.1)
      (fun p ↦ p.2 i' t') Q :=
    (indepFun_fst_snd_prod (M.condTrajMeasure f w) M.condNoiseMeasure).comp hφ hε_meas
  exact hind.covariance_eq_zero hφQ hεQ

private lemma covariance_noise_eq_zero_of_ne (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    {i i' : Fin N} {t t' : Fin T} (hne : (i, t) ≠ (i', t')) :
    cov[fun ω : SampleSpace N T S ↦ ω.2.2 i t, fun ω ↦ ω.2.2 i' t'; M.jointMeasure f D] = 0 := by
  let P := M.jointMeasure f D
  let g₁ : (Fin N → Fin T → ℝ) → ℝ := fun ε ↦ ε i t
  let g₂ : (Fin N → Fin T → ℝ) → ℝ := fun ε ↦ ε i' t'
  have hg₁ : Measurable g₁ := (measurable_pi_apply t).comp (measurable_pi_apply i)
  have hg₂ : Measurable g₂ := (measurable_pi_apply t').comp (measurable_pi_apply i')
  have hmap : P.map (fun ω : SampleSpace N T S ↦ ω.2.2) = M.condNoiseMeasure :=
    map_noise_jointMeasure_full M f D
  have hmeas_snd : Measurable (fun ω : SampleSpace N T S ↦ ω.2.2) :=
    measurable_snd.comp measurable_snd
  have hg₁_lp : MemLp g₁ 2 M.condNoiseMeasure := by
    rw [← hmap]
    exact (memLp_map_measure_iff hg₁.aestronglyMeasurable hmeas_snd.aemeasurable).mpr
      (M.memLp_two_noise f D i t)
  have hg₂_lp : MemLp g₂ 2 M.condNoiseMeasure := by
    rw [← hmap]
    exact (memLp_map_measure_iff hg₂.aestronglyMeasurable hmeas_snd.aemeasurable).mpr
      (M.memLp_two_noise f D i' t')
  have hcov_map : cov[fun ω : SampleSpace N T S ↦ ω.2.2 i t, fun ω ↦ ω.2.2 i' t'; P] =
      cov[g₁, g₂; M.condNoiseMeasure] := by
    have hm := covariance_map_fun (X := g₁) (Y := g₂)
      (Z := fun ω : SampleSpace N T S ↦ ω.2.2)
      hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable hmeas_snd.aemeasurable (μ := P)
    rw [hmap] at hm
    exact hm.symm
  rw [hcov_map]
  by_cases hii' : i = i'
  · subst hii'
    have htt' : t ≠ t' := fun h ↦ hne (by rw [h])
    have heval : M.condNoiseMeasure.map (Function.eval i) =
        Measure.pi fun τ ↦ M.noiseLaw i τ := by
      rw [M.condNoiseMeasure_def]
      exact (measurePreserving_eval (fun u ↦ Measure.pi fun τ ↦ M.noiseLaw u τ) i).map_eq
    have hi_ind : iIndepFun (fun τ (εi : Fin T → ℝ) ↦ εi τ)
        (Measure.pi fun τ ↦ M.noiseLaw i τ) :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hind_i : IndepFun (fun εi : Fin T → ℝ ↦ εi t) (fun εi ↦ εi t')
        (Measure.pi fun τ ↦ M.noiseLaw i τ) := hi_ind.indepFun htt'
    have hcov_i : cov[g₁, g₂; M.condNoiseMeasure] =
        cov[fun εi : Fin T → ℝ ↦ εi t, fun εi ↦ εi t';
          Measure.pi fun τ ↦ M.noiseLaw i τ] := by
      have hm := covariance_map_fun (X := fun εi : Fin T → ℝ ↦ εi t) (Y := fun εi ↦ εi t')
        (Z := (Function.eval i : (Fin N → Fin T → ℝ) → Fin T → ℝ))
        (measurable_pi_apply t).aestronglyMeasurable
        (measurable_pi_apply t').aestronglyMeasurable (measurable_pi_apply i).aemeasurable
        (μ := M.condNoiseMeasure)
      rw [heval] at hm
      exact hm.symm
    rw [hcov_i]
    have h1 : MemLp (fun εi : Fin T → ℝ ↦ εi t) 2 (Measure.pi fun τ ↦ M.noiseLaw i τ) := by
      rw [← heval]
      exact (memLp_map_measure_iff (measurable_pi_apply t).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mpr hg₁_lp
    have h2 : MemLp (fun εi : Fin T → ℝ ↦ εi t') 2 (Measure.pi fun τ ↦ M.noiseLaw i τ) := by
      rw [← heval]
      exact (memLp_map_measure_iff (measurable_pi_apply t').aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mpr hg₂_lp
    exact hind_i.covariance_eq_zero h1 h2
  · have hi_ind : iIndepFun (fun u (ε : Fin N → Fin T → ℝ) ↦ ε u) M.condNoiseMeasure := by
      rw [M.condNoiseMeasure_def]
      exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hind : IndepFun g₁ g₂ M.condNoiseMeasure :=
      (hi_ind.indepFun hii').comp (measurable_pi_apply t) (measurable_pi_apply t')
    exact hind.covariance_eq_zero hg₁_lp hg₂_lp

private lemma covariance_outcome_dirac_eq_mean (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (w : TreatmentMatrix N T) {i i' : Fin N} {t t' : Fin T}
    (hne : (i, t) ≠ (i', t')) :
    cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)] =
      cov[fun ω ↦ M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph w t i),
        fun ω ↦ M.outcomeMean i' t' (ω.2.1 i' t'.castSucc) (localTreatment M.graph w t' i');
        M.jointMeasure f (Measure.dirac w)] := by
  let P := M.jointMeasure f (Measure.dirac w)
  let μ₁ : SampleSpace N T S → ℝ := fun ω ↦
    M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph w t i)
  let μ₂ : SampleSpace N T S → ℝ := fun ω ↦
    M.outcomeMean i' t' (ω.2.1 i' t'.castSucc) (localTreatment M.graph w t' i')
  let ε₁ : SampleSpace N T S → ℝ := fun ω ↦ ω.2.2 i t
  let ε₂ : SampleSpace N T S → ℝ := fun ω ↦ ω.2.2 i' t'
  have hae₁ : M.outcome i t =ᵐ[P] μ₁ + ε₁ := by
    filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
    simp [μ₁, ε₁, hω]
  have hae₂ : M.outcome i' t' =ᵐ[P] μ₂ + ε₂ := by
    filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
    simp [μ₂, ε₂, hω]
  have hμ₁_meas : Measurable (fun x : Fin N → Fin (T + 1) → S ↦
      M.outcomeMean i t (x i t.castSucc) (localTreatment M.graph w t i)) :=
    (M.measurable_outcomeMean i t _).comp ((measurable_pi_apply t.castSucc).comp
      (measurable_pi_apply i))
  have hμ₂_meas : Measurable (fun x : Fin N → Fin (T + 1) → S ↦
      M.outcomeMean i' t' (x i' t'.castSucc) (localTreatment M.graph w t' i')) :=
    (M.measurable_outcomeMean i' t' _).comp ((measurable_pi_apply t'.castSucc).comp
      (measurable_pi_apply i'))
  have hμ₁_lp : MemLp μ₁ 2 P := MemLp.of_bound
    (hμ₁_meas.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      have hI := M.outcomeMean_mem_Icc i t (ω.2.1 i t.castSucc) (localTreatment M.graph w t i)
      rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  have hμ₂_lp : MemLp μ₂ 2 P := MemLp.of_bound
    (hμ₂_meas.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      have hI := M.outcomeMean_mem_Icc i' t' (ω.2.1 i' t'.castSucc)
        (localTreatment M.graph w t' i')
      rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  have hε₁_lp : MemLp ε₁ 2 P := M.memLp_two_noise f (Measure.dirac w) i t
  have hε₂_lp : MemLp ε₂ 2 P := M.memLp_two_noise f (Measure.dirac w) i' t'
  have h12 : cov[μ₁, ε₂; P] = 0 := covariance_traj_noise_eq_zero M f w hμ₁_meas
    ⟨1, fun x ↦ by
      have hI := M.outcomeMean_mem_Icc i t (x i t.castSucc) (localTreatment M.graph w t i)
      rw [abs_of_nonneg hI.1]; exact hI.2⟩ i' t'
  have h21 : cov[ε₁, μ₂; P] = 0 := by
    rw [covariance_comm]
    exact covariance_traj_noise_eq_zero M f w hμ₂_meas ⟨1, fun x ↦ by
      have hI := M.outcomeMean_mem_Icc i' t' (x i' t'.castSucc)
        (localTreatment M.graph w t' i')
      rw [abs_of_nonneg hI.1]; exact hI.2⟩ i t
  have h22 : cov[ε₁, ε₂; P] = 0 := covariance_noise_eq_zero_of_ne M f (Measure.dirac w) hne
  rw [covariance_congr_ae hae₁ hae₂, covariance_add_left hμ₁_lp hε₁_lp (hμ₂_lp.add hε₂_lp),
    covariance_add_right hμ₁_lp hμ₂_lp hε₂_lp, covariance_add_right hε₁_lp hμ₂_lp hε₂_lp,
    h12, h21, h22, add_zero, zero_add, add_zero]

/-- Conditional outcome covariance vanishes identically under a deterministic treatment matrix `w`
when `i ≠ i'`. -/
theorem abs_covariance_outcome_dirac_of_ne (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (w : TreatmentMatrix N T) {i i' : Fin N} (hii' : i ≠ i')
    (t t' : Fin T) :
    cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)] = 0 := by
  let P := M.jointMeasure f (Measure.dirac w)
  have hne : (i, t) ≠ (i', t') := fun h ↦ hii' (Prod.ext_iff.mp h).1
  rw [covariance_outcome_dirac_eq_mean M f w hne]
  have hsnd := M.snd_jointMeasure_dirac f w
  rw [Measure.snd] at hsnd
  have hfst : ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map Prod.fst =
      M.condTrajMeasure f w := by rw [← Measure.fst, Measure.fst_prod]
  have htraj : P.map (fun ω : SampleSpace N T S ↦ ω.2.1) = M.condTrajMeasure f w := by
    have hcomp : (fun ω : SampleSpace N T S ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, hsnd, hfst]
  let g₁ : (Fin N → Fin (T + 1) → S) → ℝ := fun x ↦
    M.outcomeMean i t (x i t.castSucc) (localTreatment M.graph w t i)
  let g₂ : (Fin N → Fin (T + 1) → S) → ℝ := fun x ↦
    M.outcomeMean i' t' (x i' t'.castSucc) (localTreatment M.graph w t' i')
  have hg₁ : Measurable g₁ :=
    (M.measurable_outcomeMean i t _).comp ((measurable_pi_apply t.castSucc).comp
      (measurable_pi_apply i))
  have hg₂ : Measurable g₂ :=
    (M.measurable_outcomeMean i' t' _).comp ((measurable_pi_apply t'.castSucc).comp
      (measurable_pi_apply i'))
  have hcov_map : cov[fun ω : SampleSpace N T S ↦ g₁ ω.2.1, fun ω ↦ g₂ ω.2.1; P] =
      cov[g₁, g₂; M.condTrajMeasure f w] := by
    have hm := covariance_map_fun (X := g₁) (Y := g₂)
      (Z := fun ω : SampleSpace N T S ↦ ω.2.1)
      hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable
      (measurable_fst.comp measurable_snd).aemeasurable (μ := P)
    rw [htraj] at hm
    exact hm.symm
  rw [hcov_map]
  have hi_traj : iIndepFun (fun u (x : Fin N → Fin (T + 1) → S) ↦ x u)
      (M.condTrajMeasure f w) := by
    rw [M.condTrajMeasure_def]
    exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hind : IndepFun g₁ g₂ (M.condTrajMeasure f w) :=
    (hi_traj.indepFun hii').comp
      ((M.measurable_outcomeMean i t _).comp (measurable_pi_apply t.castSucc))
      ((M.measurable_outcomeMean i' t' _).comp (measurable_pi_apply t'.castSucc))
  have hg₁_lp : MemLp g₁ 2 (M.condTrajMeasure f w) := MemLp.of_bound
    hg₁.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      have hI := M.outcomeMean_mem_Icc i t (x i t.castSucc) (localTreatment M.graph w t i)
      rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  have hg₂_lp : MemLp g₂ 2 (M.condTrajMeasure f w) := MemLp.of_bound
    hg₂.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      have hI := M.outcomeMean_mem_Icc i' t' (x i' t'.castSucc) (localTreatment M.graph w t' i')
      rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  exact hind.covariance_eq_zero hg₁_lp hg₂_lp

private lemma abs_covariance_le_quarter_of_oscillation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Φ h : α → ℝ} (hΦ_meas : Measurable Φ)
    (hh_meas : Measurable h) (hΦ_mem : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (hh_mem : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hosc : ∀ x y, |Φ x - Φ y| ≤ δ) :
    |cov[Φ, h; μ]| ≤ (1 / 4 : ℝ) * δ := by
  have hne : Nonempty α := by
    by_contra hempty
    have he : (Set.univ : Set α) = ∅ := Set.eq_empty_of_forall_notMem fun x _ ↦ hempty ⟨x⟩
    have h0 : μ Set.univ = 0 := by rw [he, measure_empty]
    exact absurd (h0 ▸ measure_univ (μ := μ)) one_ne_zero.symm
  obtain ⟨x₀⟩ := hne
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hosc x₀ x₀)
  have hΦ_ne : (Set.range Φ).Nonempty := ⟨Φ x₀, x₀, rfl⟩
  have hΦ_bddA : BddAbove (Set.range Φ) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hΦ_mem x).2⟩
  have hΦ_bddB : BddBelow (Set.range Φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hΦ_mem x).1⟩
  have hsup_sub_inf : sSup (Set.range Φ) - sInf (Set.range Φ) ≤ δ := by
    have hle : ∀ y, sSup (Set.range Φ) - δ ≤ Φ y := fun y ↦ by
      have hsup : sSup (Set.range Φ) ≤ Φ y + δ := csSup_le hΦ_ne fun _ ⟨x, hx⟩ ↦ by
        rw [← hx]; linarith [(abs_le.mp (hosc x y)).2]
      linarith
    have hinf : sSup (Set.range Φ) - δ ≤ sInf (Set.range Φ) :=
      le_csInf hΦ_ne fun _ ⟨y, hy⟩ ↦ hy ▸ hle y
    linarith
  let c : ℝ := (sInf (Set.range Φ) + sSup (Set.range Φ)) / 2
  have hΦ_lp : MemLp Φ 2 μ := MemLp.of_bound hΦ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_mem x).1]; exact (hΦ_mem x).2)
  have hh_lp : MemLp h 2 μ := MemLp.of_bound hh_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_mem x).1]; exact (hh_mem x).2)
  have hΦ_var : Var[Φ; μ] ≤ (δ / 2) ^ 2 := by
    rw [← variance_sub_const hΦ_meas.aestronglyMeasurable c]
    refine (variance_le_expectation_sq (hΦ_meas.sub measurable_const).aestronglyMeasurable).trans
      ?_
    have hpt : ∀ x, (Φ x - c) ^ 2 ≤ (δ / 2) ^ 2 := fun x ↦ by
      have hlo : sInf (Set.range Φ) ≤ Φ x := csInf_le hΦ_bddB ⟨x, rfl⟩
      have hhi : Φ x ≤ sSup (Set.range Φ) := le_csSup hΦ_bddA ⟨x, rfl⟩
      have habs : |Φ x - c| ≤ δ / 2 := abs_le.mpr
        ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      rw [← sq_abs (Φ x - c)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∫ x, (Φ x - c) ^ 2 ∂μ
      _ ≤ ∫ _ : α, (δ / 2) ^ 2 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const _) (ae_of_all _ hpt)
      _ = (δ / 2) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hh_var : Var[h; μ] ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← variance_sub_const hh_meas.aestronglyMeasurable (1 / 2 : ℝ)]
    refine (variance_le_expectation_sq (hh_meas.sub measurable_const).aestronglyMeasurable).trans ?_
    have hpt : ∀ x, (h x - 1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun x ↦ by
      have habs : |h x - 1 / 2| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [(hh_mem x).1], by linarith [(hh_mem x).2]⟩
      rw [← sq_abs (h x - 1 / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∫ x, (h x - 1 / 2) ^ 2 ∂μ
      _ ≤ ∫ _ : α, (1 / 2 : ℝ) ^ 2 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrable_const _) (ae_of_all _ hpt)
      _ = (1 / 2 : ℝ) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hcs := abs_covariance_le_sqrt_variance_mul hΦ_lp hh_lp
  have h1 : √Var[Φ; μ] ≤ δ / 2 := by
    calc √Var[Φ; μ] ≤ √((δ / 2) ^ 2) := Real.sqrt_le_sqrt hΦ_var
      _ = δ / 2 := Real.sqrt_sq (by linarith)
  have h2 : √Var[h; μ] ≤ 1 / 2 := by
    calc √Var[h; μ] ≤ √((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hh_var
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  calc |cov[Φ, h; μ]| ≤ √Var[Φ; μ] * √Var[h; μ] := hcs
    _ ≤ (δ / 2) * (1 / 2) := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by linarith)
    _ = (1 / 4 : ℝ) * δ := by ring

/-- Conditional same-unit outcome covariance bound under rapid mixing for `t'.val < t.val`:
`|cov[M.outcome i t, M.outcome i t'; M.jointMeasure f (dirac w)]| ≤`
`(1 / 4) * exp(-(t - t') / tMix)`. -/
theorem abs_covariance_outcome_dirac_of_lt (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] {tMix : ℝ} (hm : M.IsRapidMixing tMix) (w : TreatmentMatrix N T)
    (i : Fin N) {t' t : Fin T} (htt' : t'.val < t.val) :
    |cov[M.outcome i t, M.outcome i t'; M.jointMeasure f (Measure.dirac w)]| ≤
      (1 / 4 : ℝ) * Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) := by
  let P := M.jointMeasure f (Measure.dirac w)
  have hne : (i, t) ≠ (i, t') := fun h ↦ htt'.ne' (congrArg Fin.val (Prod.ext_iff.mp h).2)
  rw [covariance_outcome_dirac_eq_mean M f w hne]
  let g : S → ℝ := fun s ↦ M.outcomeMean i t s (localTreatment M.graph w t i)
  let h : S → ℝ := fun s ↦ M.outcomeMean i t' s (localTreatment M.graph w t' i)
  have hg_meas : Measurable g := M.measurable_outcomeMean i t _
  have hh_meas : Measurable h := M.measurable_outcomeMean i t' _
  let μt' : Measure S := (M.unitTransitionFromTo w i 0 t'.val) ∘ₘ f
  let K : Kernel S S := M.unitTransitionFromTo w i t'.val t.val
  have hjoint_P : P.map (fun ω : SampleSpace N T S ↦ (ω.2.1 i t'.castSucc, ω.2.1 i t.castSucc)) =
      μt' ⊗ₘ K := by
    have hcomp : (fun ω : SampleSpace N T S ↦ (ω.2.1 i t'.castSucc, ω.2.1 i t.castSucc)) =
        (fun x : Fin (T + 1) → S ↦ (x t'.castSucc, x t.castSucc)) ∘
          (Function.eval i) ∘ Prod.fst ∘ Prod.snd := rfl
    have h1 : P.map Prod.snd = (M.condTrajMeasure f w).prod M.condNoiseMeasure := by
      rw [← Measure.snd]; exact M.snd_jointMeasure_dirac f w
    have h2 : ((M.condTrajMeasure f w).prod M.condNoiseMeasure).map Prod.fst =
        M.condTrajMeasure f w := by rw [← Measure.fst, Measure.fst_prod]
    have h3 : (M.condTrajMeasure f w).map (Function.eval i) = M.unitTrajMeasure f w i := by
      rw [M.condTrajMeasure_def]
      exact (measurePreserving_eval (fun j ↦ M.unitTrajMeasure f w j) i).map_eq
    rw [hcomp, ← Measure.map_map ((measurable_pi_apply t'.castSucc).prodMk
        (measurable_pi_apply t.castSucc)) ((measurable_pi_apply i).comp
          (measurable_fst.comp measurable_snd)),
      ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, h1, h2, h3,
      M.map_pair_unitTrajMeasure f w i htt'.le]
  have hpair_meas : Measurable (fun ω : SampleSpace N T S ↦
      (ω.2.1 i t'.castSucc, ω.2.1 i t.castSucc)) :=
    ((measurable_pi_apply t'.castSucc).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_pi_apply t.castSucc).comp ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd)))
  have hcov_pair : cov[fun ω : SampleSpace N T S ↦ g (ω.2.1 i t.castSucc),
      fun ω ↦ h (ω.2.1 i t'.castSucc); P] =
      cov[fun p : S × S ↦ g p.2, fun p ↦ h p.1; μt' ⊗ₘ K] := by
    have hmap := covariance_map (X := fun p : S × S ↦ g p.2) (Y := fun p : S × S ↦ h p.1)
      (Z := fun ω : SampleSpace N T S ↦ (ω.2.1 i t'.castSucc, ω.2.1 i t.castSucc))
      (hg_meas.comp measurable_snd).aestronglyMeasurable
      (hh_meas.comp measurable_fst).aestronglyMeasurable hpair_meas.aemeasurable (μ := P)
    rw [hjoint_P] at hmap
    exact hmap.symm
  let Φ : S → ℝ := fun s' ↦ ∫ s, g s ∂(K s')
  have hΦ_meas : Measurable Φ :=
    (StronglyMeasurable.integral_kernel_prod_right (f := fun (_ s : S) ↦ g s)
      (hg_meas.comp measurable_snd).stronglyMeasurable).measurable
  have hΦ_mem : ∀ s', Φ s' ∈ Set.Icc (0 : ℝ) 1 := fun s' ↦ by
    refine ⟨integral_nonneg fun s ↦ (M.outcomeMean_mem_Icc i t s _).1, ?_⟩
    calc ∫ s, g s ∂(K s')
      _ ≤ ∫ _ : S, (1 : ℝ) ∂(K s') := integral_mono_of_nonneg
          (ae_of_all _ fun s ↦ (M.outcomeMean_mem_Icc i t s _).1)
          (integrable_const _) (ae_of_all _ fun s ↦ (M.outcomeMean_mem_Icc i t s _).2)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hh_mem : ∀ s, h s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ M.outcomeMean_mem_Icc i t' s _
  have hΦ_lp : MemLp Φ 2 μt' := MemLp.of_bound hΦ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun s' ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_mem s').1]; exact (hΦ_mem s').2)
  have hh_lp : MemLp h 2 μt' := MemLp.of_bound hh_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_mem s).1]; exact (hh_mem s).2)
  have hg_lp : MemLp (fun p : S × S ↦ g p.2) 2 (μt' ⊗ₘ K) := MemLp.of_bound
    (hg_meas.comp measurable_snd).aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ by
      have hI := M.outcomeMean_mem_Icc i t p.2 (localTreatment M.graph w t i)
      rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  have hh_lp' : MemLp (fun p : S × S ↦ h p.1) 2 (μt' ⊗ₘ K) := MemLp.of_bound
    (hh_meas.comp measurable_fst).aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_mem p.1).1]; exact (hh_mem p.1).2)
  have hcov_eq : cov[fun p : S × S ↦ g p.2, fun p ↦ h p.1; μt' ⊗ₘ K] = cov[Φ, h; μt'] := by
    rw [covariance_eq_sub hg_lp hh_lp', covariance_eq_sub hΦ_lp hh_lp]
    have hint_prod : Integrable (fun p : S × S ↦ g p.2 * h p.1) (μt' ⊗ₘ K) :=
      hg_lp.integrable_mul hh_lp'
    have hprod_int : ∫ p : S × S, g p.2 * h p.1 ∂(μt' ⊗ₘ K) = ∫ s', Φ s' * h s' ∂μt' := by
      rw [Measure.integral_compProd hint_prod]
      refine integral_congr_ae (Eventually.of_forall fun s' ↦ ?_)
      dsimp only; rw [integral_mul_const]
    have hg_int : ∫ p : S × S, g p.2 ∂(μt' ⊗ₘ K) = ∫ s', Φ s' ∂μt' :=
      Measure.integral_compProd (hg_lp.integrable one_le_two)
    have hh_int : ∫ p : S × S, h p.1 ∂(μt' ⊗ₘ K) = ∫ s', h s' ∂μt' := by
      rw [Measure.integral_compProd (hh_lp'.integrable one_le_two)]
      refine integral_congr_ae (Eventually.of_forall fun s' ↦ ?_)
      dsimp only; rw [integral_const, probReal_univ, one_smul]
    simpa only [Pi.mul_apply] using
      congrArg₂ (fun x y ↦ x - y) hprod_int (congrArg₂ (· * ·) hg_int hh_int)
  have hosc : ∀ s₁ s₂ : S, |Φ s₁ - Φ s₂| ≤ Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) := by
    intro s₁ s₂
    have hdiam := abs_integral_sub_le_half_diam_mul_tvDist (μ₁ := K s₁) (μ₂ := K s₂)
      (by simp) hg_meas (fun s ↦ M.outcomeMean_mem_Icc i t s _)
    have htv := M.tvDist_unitTransitionFromTo_comp_le hm w i htt'.le t.isLt.le
      (Measure.dirac s₁) (Measure.dirac s₂)
    have hK1 : K ∘ₘ Measure.dirac s₁ = K s₁ := Measure.dirac_bind K.measurable s₁
    have hK2 : K ∘ₘ Measure.dirac s₂ = K s₂ := Measure.dirac_bind K.measurable s₂
    rw [hK1, hK2] at htv
    have h2 : tvDist (Measure.dirac s₁) (Measure.dirac s₂) ≤ 2 := by
      have hadd := tvDist_le_add (μ := Measure.dirac s₁) (ν := Measure.dirac s₂)
      rwa [probReal_univ, probReal_univ, one_add_one_eq_two] at hadd
    have htv2 : tvDist (K s₁) (K s₂) ≤ 2 * Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) := by
      calc tvDist (K s₁) (K s₂)
        _ ≤ Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) *
              tvDist (Measure.dirac s₁) (Measure.dirac s₂) := htv
        _ ≤ Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) * 2 :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 2 * Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) := by ring
    dsimp [Φ]; linarith
  rw [hcov_pair, hcov_eq]
  exact abs_covariance_le_quarter_of_oscillation hΦ_meas hh_meas hΦ_mem hh_mem hosc

/-- **Conditional outcome covariance bound** for distinct space-time pairs `(i, t) ≠ (i', t')`
with `t'.val ≤ t.val`:
`|cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (dirac w)]| ≤`
`(1 / 4) * exp(-(t - t') / tMix)`. -/
theorem abs_covariance_outcome_dirac_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] {tMix : ℝ} (hm : M.IsRapidMixing tMix) (w : TreatmentMatrix N T)
    {i i' : Fin N} {t' t : Fin T} (hne : (i, t) ≠ (i', t')) (ht't : t'.val ≤ t.val) :
    |cov[M.outcome i t, M.outcome i' t'; M.jointMeasure f (Measure.dirac w)]| ≤
      (1 / 4 : ℝ) * Real.exp (-((t.val - t'.val : ℕ) : ℝ) / tMix) := by
  by_cases hii' : i = i'
  · subst hii'
    have htt' : t'.val < t.val := lt_of_le_of_ne ht't fun h ↦
      hne (by rw [Fin.ext h])
    exact abs_covariance_outcome_dirac_of_lt M f hm w i htt'
  · rw [abs_covariance_outcome_dirac_of_ne M f w hii' t t', abs_zero]
    positivity

end TwoTimeAndCovariance

/-! ### Section 2: General and Vertical-Design Close-by HT Bounds -/

section CloseByCovariance

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

private lemma integral_outcome_sq_dirac_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (w : TreatmentMatrix N T) (i : Fin N) (t : Fin T) :
    ∫ ω, (M.outcome i t ω) ^ 2 ∂(M.jointMeasure f (Measure.dirac w)) ≤ 1 + M.noiseVarBound := by
  let P := M.jointMeasure f (Measure.dirac w)
  let μ : SampleSpace N T S → ℝ := fun ω ↦
    M.outcomeMean i t (ω.2.1 i t.castSucc) (localTreatment M.graph w t i)
  let ε : SampleSpace N T S → ℝ := fun ω ↦ ω.2.2 i t
  have hae : M.outcome i t =ᵐ[P] μ + ε := by
    filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
    simp [μ, ε, hω]
  have hμ_meas_x : Measurable (fun x : Fin N → Fin (T + 1) → S ↦
      M.outcomeMean i t (x i t.castSucc) (localTreatment M.graph w t i)) :=
    (M.measurable_outcomeMean i t _).comp ((measurable_pi_apply t.castSucc).comp
      (measurable_pi_apply i))
  have hμ_lp : MemLp μ 2 P := MemLp.of_bound
    (hμ_meas_x.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      have hI := M.outcomeMean_mem_Icc i t (ω.2.1 i t.castSucc) (localTreatment M.graph w t i)
      rw [Real.norm_eq_abs, abs_of_nonneg hI.1]; exact hI.2)
  have hε_lp : MemLp ε 2 P := M.memLp_two_noise f (Measure.dirac w) i t
  have hcov_zero : cov[μ, ε; P] = 0 := covariance_traj_noise_eq_zero M f w hμ_meas_x
    ⟨1, fun x ↦ by
      have hI := M.outcomeMean_mem_Icc i t (x i t.castSucc) (localTreatment M.graph w t i)
      rw [abs_of_nonneg hI.1]; exact hI.2⟩ i t
  have hε_mean : ∫ ω, ε ω ∂P = 0 := by
    have hm : Measurable ε := (measurable_pi_apply t).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hid := integral_map hm.aemeasurable (f := id) (μ := P) aestronglyMeasurable_id
    rw [M.map_noise_jointMeasure f (Measure.dirac w) i t] at hid
    exact hid.symm.trans (M.integral_noiseLaw_eq_zero i t)
  have hcross : ∫ ω, μ ω * ε ω ∂P = 0 := by
    rw [covariance_eq_sub hμ_lp hε_lp, hε_mean, mul_zero, sub_zero] at hcov_zero
    exact hcov_zero
  have hsq_ae : (fun ω ↦ (M.outcome i t ω) ^ 2) =ᵐ[P]
      fun ω ↦ μ ω ^ 2 + 2 * (μ ω * ε ω) + ε ω ^ 2 := by
    filter_upwards [hae] with ω hω
    rw [hω, Pi.add_apply]; ring
  have h1_int : Integrable (fun ω ↦ μ ω ^ 2) P := hμ_lp.integrable_sq
  have h2_int : Integrable (fun ω ↦ 2 * (μ ω * ε ω)) P := (hμ_lp.integrable_mul hε_lp).const_mul 2
  have h3_int : Integrable (fun ω ↦ ε ω ^ 2) P := hε_lp.integrable_sq
  have hμ_sq : ∫ ω, μ ω ^ 2 ∂P ≤ 1 := by
    calc ∫ ω, μ ω ^ 2 ∂P
      _ ≤ ∫ _ : SampleSpace N T S, (1 : ℝ) ∂P := integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _) (ae_of_all _ fun ω ↦ by
            have hI := M.outcomeMean_mem_Icc i t (ω.2.1 i t.castSucc)
              (localTreatment M.graph w t i)
            have : (μ ω) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hI.1 hI.2 2
            simpa using this)
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hε_sq : ∫ ω, ε ω ^ 2 ∂P ≤ M.noiseVarBound := by
    have hm : Measurable ε := (measurable_pi_apply t).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have hid : ∫ ω, ε ω ^ 2 ∂P = ∫ x, x ^ 2 ∂(M.noiseLaw i t) := by
      have hmap := integral_map hm.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (μ := P)
        (measurable_id.pow_const 2).aestronglyMeasurable
      rw [M.map_noise_jointMeasure f (Measure.dirac w) i t] at hmap
      exact hmap.symm
    have hvar : variance (id : ℝ → ℝ) (M.noiseLaw i t) = ∫ x, x ^ 2 ∂(M.noiseLaw i t) := by
      rw [variance_eq_integral aemeasurable_id]
      simp [M.integral_noiseLaw_eq_zero i t]
    rw [hid, ← hvar]
    exact M.variance_noiseLaw_le i t
  have hint12 : Integrable (fun ω ↦ μ ω ^ 2 + 2 * (μ ω * ε ω)) P := h1_int.add h2_int
  have hint_eq : ∫ ω, μ ω ^ 2 + 2 * (μ ω * ε ω) + ε ω ^ 2 ∂P =
      (∫ ω, μ ω ^ 2 ∂P + ∫ ω, 2 * (μ ω * ε ω) ∂P) + ∫ ω, ε ω ^ 2 ∂P := by
    rw [← integral_add h1_int h2_int, ← integral_add hint12 h3_int]
  rw [integral_congr_ae hsq_ae, hint_eq, integral_const_mul, hcross, mul_zero, add_zero]
  linarith

private lemma integral_htUnitOutcome_sq_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool)
    (hp : 0 < exposureProb M.graph D r i t a) :
    ∫ ω, (htUnitOutcome M D r i t a ω) ^ 2 ∂(M.jointMeasure f D) ≤
      (1 + M.noiseVarBound) / (exposureProb M.graph D r i t a) ^ 2 := by
  have hlp : MemLp (htUnitOutcome M D r i t a) 2 (M.jointMeasure f D) :=
    memLp_two_htUnitOutcome M f D r i t a
  rw [M.integral_jointMeasure_eq_sum f D hlp.integrable_sq]
  have hterm : ∀ w : TreatmentMatrix N T,
      ∫ ω, (htUnitOutcome M D r i t a ω) ^ 2 ∂(M.jointMeasure f (Measure.dirac w)) ≤
        (1 + M.noiseVarBound) / (exposureProb M.graph D r i t a) ^ 2 := fun w ↦ by
    have hae : (fun ω ↦ (htUnitOutcome M D r i t a ω) ^ 2) =ᵐ[M.jointMeasure f (Measure.dirac w)]
        fun ω ↦ (exposureIndicator M.graph r i t a w / exposureProb M.graph D r i t a) ^ 2 *
          (M.outcome i t ω) ^ 2 := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp [htUnitOutcome_apply, hω, mul_pow]
    rw [integral_congr_ae hae, integral_const_mul]
    have hcoeff : (exposureIndicator M.graph r i t a w / exposureProb M.graph D r i t a) ^ 2 ≤
        1 / (exposureProb M.graph D r i t a) ^ 2 := by
      have hI := exposureIndicator_mem_Icc M.graph r i t a w
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by
        have := pow_le_pow_left₀ hI.1 hI.2 2; simpa using this) (sq_nonneg _)
    calc (exposureIndicator M.graph r i t a w / exposureProb M.graph D r i t a) ^ 2 *
          ∫ ω, (M.outcome i t ω) ^ 2 ∂(M.jointMeasure f (Measure.dirac w))
      _ ≤ (1 / (exposureProb M.graph D r i t a) ^ 2) * (1 + M.noiseVarBound) :=
          mul_le_mul hcoeff (integral_outcome_sq_dirac_le M f w i t)
            (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (1 + M.noiseVarBound) / (exposureProb M.graph D r i t a) ^ 2 := by ring
  calc ∑ w : TreatmentMatrix N T,
        D.real {w} * ∫ ω, (htUnitOutcome M D r i t a ω) ^ 2 ∂(M.jointMeasure f (Measure.dirac w))
    _ ≤ ∑ w : TreatmentMatrix N T,
          D.real {w} * ((1 + M.noiseVarBound) / (exposureProb M.graph D r i t a) ^ 2) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hterm w) measureReal_nonneg
    _ = (∑ w : TreatmentMatrix N T, D.real {w}) *
          ((1 + M.noiseVarBound) / (exposureProb M.graph D r i t a) ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (1 + M.noiseVarBound) / (exposureProb M.graph D r i t a) ^ 2 := by
        rw [sum_measureReal_singleton (univ : Finset (TreatmentMatrix N T)), coe_univ,
          probReal_univ, one_mul]

/-- **Covariance of Horvitz--Thompson terms for arbitrary designs**:
`|cov[htTerm M D r i t, htTerm M D r i' t'; M.jointMeasure f D]|` is bounded by the sum over
`(a, a') ∈ Bool × Bool` of `(1 + M.noiseVarBound) / (p_{ita}^r * p_{i't'a'}^r)`. -/
theorem abs_covariance_htTerm_le (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) (i i' : Fin N) (t t' : Fin T)
    (hp₁ : ∀ a, 0 < exposureProb M.graph D r i t a)
    (hp₂ : ∀ a', 0 < exposureProb M.graph D r i' t' a') :
    |cov[htTerm M D r i t, htTerm M D r i' t'; M.jointMeasure f D]| ≤
      ∑ a : Bool, ∑ a' : Bool, (1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t a * exposureProb M.graph D r i' t' a') := by
  let P := M.jointMeasure f D
  have hpair (a a' : Bool) :
      |cov[htUnitOutcome M D r i t a, htUnitOutcome M D r i' t' a'; P]| ≤
        (1 + M.noiseVarBound) /
          (exposureProb M.graph D r i t a * exposureProb M.graph D r i' t' a') := by
    have hcs := abs_covariance_le_sqrt_integral_sq_mul
      (memLp_two_htUnitOutcome M f D r i t a) (memLp_two_htUnitOutcome M f D r i' t' a')
    have h1 := Real.sqrt_le_sqrt (integral_htUnitOutcome_sq_le M f D r i t a (hp₁ a))
    have h2 := Real.sqrt_le_sqrt (integral_htUnitOutcome_sq_le M f D r i' t' a' (hp₂ a'))
    have hnn : 0 ≤ 1 + M.noiseVarBound := by linarith [M.noiseVarBound_nonneg]
    rw [Real.sqrt_div hnn, Real.sqrt_sq (hp₁ a).le] at h1
    rw [Real.sqrt_div hnn, Real.sqrt_sq (hp₂ a').le] at h2
    have hnonneg1 : 0 ≤ √(1 + M.noiseVarBound) / exposureProb M.graph D r i t a :=
      div_nonneg (Real.sqrt_nonneg _) (hp₁ a).le
    calc |cov[htUnitOutcome M D r i t a, htUnitOutcome M D r i' t' a'; P]|
      _ ≤ (√(1 + M.noiseVarBound) / exposureProb M.graph D r i t a) *
            (√(1 + M.noiseVarBound) / exposureProb M.graph D r i' t' a') :=
          hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) hnonneg1)
      _ = (1 + M.noiseVarBound) /
            (exposureProb M.graph D r i t a * exposureProb M.graph D r i' t' a') := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hnn]
  have h1t := memLp_two_htUnitOutcome M f D r i t true
  have h1f := memLp_two_htUnitOutcome M f D r i t false
  have h2t := memLp_two_htUnitOutcome M f D r i' t' true
  have h2f := memLp_two_htUnitOutcome M f D r i' t' false
  have hsub1 :
      htTerm M D r i t = htUnitOutcome M D r i t true - htUnitOutcome M D r i t false := rfl
  have hsub2 :
      htTerm M D r i' t' = htUnitOutcome M D r i' t' true - htUnitOutcome M D r i' t' false := rfl
  have hexp : cov[htTerm M D r i t, htTerm M D r i' t'; P] =
      (cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' true; P] -
        cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' false; P]) -
      (cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' true; P] -
        cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' false; P]) := by
    rw [hsub1, hsub2, covariance_sub_left h1t h1f (h2t.sub h2f),
      covariance_sub_right h1t h2t h2f, covariance_sub_right h1f h2t h2f]
  rw [hexp, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  calc |(cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' true; P] -
          cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' false; P]) -
        (cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' true; P] -
          cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' false; P])|
    _ ≤ |cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' true; P] -
          cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' false; P]| +
        |cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' true; P] -
          cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' false; P]| := abs_sub _ _
    _ ≤ (|cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' true; P]| +
          |cov[htUnitOutcome M D r i t true, htUnitOutcome M D r i' t' false; P]|) +
        (|cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' true; P]| +
          |cov[htUnitOutcome M D r i t false, htUnitOutcome M D r i' t' false; P]|) :=
        add_le_add (abs_sub _ _) (abs_sub _ _)
    _ ≤ _ := by linarith [hpair true true, hpair true false, hpair false true, hpair false false]

/-- Symmetric-probability specialization of `abs_covariance_htTerm_le` (`4 * (1 + σ²) / (p * p')`).
-/
theorem abs_covariance_htTerm_le_of_eq (M : InterferenceModel N T S) (f : Measure S)
    [IsProbabilityMeasure f] (D : Measure (TreatmentMatrix N T)) [IsProbabilityMeasure D]
    (r : ℕ) (i i' : Fin N) (t t' : Fin T)
    (hp₁ : 0 < exposureProb M.graph D r i t true)
    (hp₂ : 0 < exposureProb M.graph D r i' t' true)
    (heq₁ : exposureProb M.graph D r i t true = exposureProb M.graph D r i t false)
    (heq₂ : exposureProb M.graph D r i' t' true = exposureProb M.graph D r i' t' false) :
    |cov[htTerm M D r i t, htTerm M D r i' t'; M.jointMeasure f D]| ≤
      4 * (1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t true * exposureProb M.graph D r i' t' true) := by
  have h := abs_covariance_htTerm_le M f D r i i' t t'
    (fun a ↦ by cases a <;> simpa [← heq₁] using hp₁)
    (fun a' ↦ by cases a' <;> simpa [← heq₂] using hp₂)
  simp only [Fintype.sum_bool, ← heq₁, ← heq₂] at h
  have hrhs : (1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t true * exposureProb M.graph D r i' t' true) +
      (1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t true * exposureProb M.graph D r i' t' true) +
      ((1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t true * exposureProb M.graph D r i' t' true) +
      (1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t true * exposureProb M.graph D r i' t' true)) =
      4 * (1 + M.noiseVarBound) /
        (exposureProb M.graph D r i t true * exposureProb M.graph D r i' t' true) := by ring
  linarith [h, hrhs]

/-- Spatio-temporal clusters touched by `stNeighborhood G r i t`. -/
def stClusters {ℓ : ℕ} (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (r : ℕ) (i : Fin N) (t : Fin T) : Finset V.Cluster :=
  (stNeighborhood G r i t).image fun p ↦ V.clusterOf p.1 p.2

theorem stClusters_def {ℓ : ℕ} (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (r : ℕ) (i : Fin N) (t : Fin T) :
    stClusters V G r i t = (stNeighborhood G r i t).image fun p ↦ V.clusterOf p.1 p.2 := rfl

@[simp, grind =] theorem mem_stClusters_iff {ℓ : ℕ} {V : VerticalDesign N T ℓ}
    {G : Fin T → SimpleGraph (Fin N)} {r : ℕ} {i : Fin N} {t : Fin T} {c : V.Cluster} :
    c ∈ stClusters V G r i t ↔ ∃ p ∈ stNeighborhood G r i t, V.clusterOf p.1 p.2 = c :=
  Finset.mem_image

/-- Every `stClusters V G r i t` is nonempty because `(i, t) ∈ stNeighborhood G r i t`. -/
theorem stClusters_nonempty {ℓ : ℕ} (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (r : ℕ) (i : Fin N) (t : Fin T) : (stClusters V G r i t).Nonempty :=
  ⟨V.clusterOf i t, mem_stClusters_iff.mpr ⟨(i, t), self_mem_stNeighborhood G r i t, rfl⟩⟩

/-- `stClusters` grows monotonically with the truncation radius `r`. -/
theorem stClusters_mono {ℓ : ℕ} (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (i : Fin N) (t : Fin T) :
    stClusters V G r₁ i t ⊆ stClusters V G r₂ i t :=
  Finset.image_subset_image (stNeighborhood_mono G hr i t)

/-- Under a vertical design, every exposure probability satisfies `p_{ita}^r ≤ 1 / 2`. -/
theorem exposureProb_verticalDesign_le_half {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    exposureProb G V.design r i t a ≤ 1 / 2 := by
  rw [V.exposureProb_eq_half_pow]
  have hcard : 1 ≤ ((stNeighborhood G r i t).image fun p ↦ V.clusterOf p.1 p.2).card :=
    Finset.card_pos.mpr (stClusters_nonempty V G r i t)
  calc (1 / 2 : ℝ) ^ ((stNeighborhood G r i t).image fun p ↦ V.clusterOf p.1 p.2).card
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    _ = 1 / 2 := pow_one _

private lemma exposureIndicator_mul_eq_zero (G : Fin T → SimpleGraph (Fin N)) (r : ℕ)
    (i : Fin N) (t : Fin T) (w : TreatmentMatrix N T) :
    exposureIndicator G r i t true w * exposureIndicator G r i t false w = 0 := by
  by_cases h1 : w ∈ exposureEvent G r i t true
  · have h0 : w ∉ exposureEvent G r i t false := fun h0' ↦ by
      have ht := mem_exposureEvent_iff.mp h1 (i, t) (self_mem_stNeighborhood G r i t)
      have hf := mem_exposureEvent_iff.mp h0' (i, t) (self_mem_stNeighborhood G r i t)
      simp [ht] at hf
    simp [exposureIndicator_of_mem h1, exposureIndicator_of_notMem h0]
  · simp [exposureIndicator_of_notMem h1]

private lemma integral_htTerm_sq_verticalDesign_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ) (r : ℕ) (i : Fin N)
    (t : Fin T) :
    ∫ ω, (htTerm M V.design r i t ω) ^ 2 ∂(M.jointMeasure f V.design) ≤
      2 * (1 + M.noiseVarBound) / exposureProb M.graph V.design r i t true := by
  let p := exposureProb M.graph V.design r i t true
  have hp_pos : 0 < p := V.exposureProb_pos M.graph r i t true
  have hp_eq : exposureProb M.graph V.design r i t false = p :=
    (V.exposureProb_true_eq_false M.graph r i t).symm
  have hlp : MemLp (htTerm M V.design r i t) 2 (M.jointMeasure f V.design) :=
    memLp_two_htTerm M f V.design r i t
  rw [M.integral_jointMeasure_eq_sum f V.design hlp.integrable_sq]
  have hterm : ∀ w : TreatmentMatrix N T,
      ∫ ω, (htTerm M V.design r i t ω) ^ 2 ∂(M.jointMeasure f (Measure.dirac w)) ≤
        ((exposureIndicator M.graph r i t true w + exposureIndicator M.graph r i t false w) /
          p ^ 2) * (1 + M.noiseVarBound) := fun w ↦ by
    have hmul0 := exposureIndicator_mul_eq_zero M.graph r i t w
    have hae : (fun ω ↦ (htTerm M V.design r i t ω) ^ 2) =ᵐ[M.jointMeasure f (Measure.dirac w)]
        fun ω ↦ ((exposureIndicator M.graph r i t true w +
          exposureIndicator M.graph r i t false w) / p ^ 2) * (M.outcome i t ω) ^ 2 := by
      filter_upwards [M.ae_fst_jointMeasure_dirac f w] with ω hω
      simp only [htTerm_apply, htUnitOutcome_apply, hω, hp_eq, p]
      have hsub : (exposureIndicator M.graph r i t true w / p * M.outcome i t ω -
          exposureIndicator M.graph r i t false w / p * M.outcome i t ω) ^ 2 =
          ((exposureIndicator M.graph r i t true w ^ 2 -
            2 * (exposureIndicator M.graph r i t true w * exposureIndicator M.graph r i t false w) +
            exposureIndicator M.graph r i t false w ^ 2) / p ^ 2) * M.outcome i t ω ^ 2 := by
        ring
      rw [hsub, sq_exposureIndicator, sq_exposureIndicator, hmul0]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (integral_outcome_sq_dirac_le M f w i t) ?_
    exact div_nonneg (add_nonneg (exposureIndicator_mem_Icc _ _ _ _ _ _).1
      (exposureIndicator_mem_Icc _ _ _ _ _ _).1) (sq_nonneg _)
  have hsum_ind (a : Bool) :
      ∑ w : TreatmentMatrix N T, V.design.real {w} * exposureIndicator M.graph r i t a w =
        exposureProb M.graph V.design r i t a := by
    classical
    let s : Finset (TreatmentMatrix N T) :=
      (univ : Finset (TreatmentMatrix N T)).filter fun w ↦ w ∈ exposureEvent M.graph r i t a
    have hsum : (∑ w : TreatmentMatrix N T, V.design.real {w} *
        exposureIndicator M.graph r i t a w) = ∑ w ∈ s, V.design.real {w} := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ exposureEvent M.graph r i t a <;> simp [hw]
    have heq : (s : Set (TreatmentMatrix N T)) = exposureEvent M.graph r i t a := by
      ext w; simp [s]
    rw [hsum, sum_measureReal_singleton s, heq, exposureProb_def]
  have halg :
      (∑ w : TreatmentMatrix N T, V.design.real {w} *
          (((exposureIndicator M.graph r i t true w + exposureIndicator M.graph r i t false w) /
            p ^ 2) * (1 + M.noiseVarBound))) =
        ((∑ w : TreatmentMatrix N T, V.design.real {w} * exposureIndicator M.graph r i t true w +
          ∑ w : TreatmentMatrix N T, V.design.real {w} * exposureIndicator M.graph r i t false w) /
            p ^ 2) * (1 + M.noiseVarBound) := by
    have hrew : ∀ w : TreatmentMatrix N T,
        V.design.real {w} *
            (((exposureIndicator M.graph r i t true w + exposureIndicator M.graph r i t false w) /
              p ^ 2) * (1 + M.noiseVarBound)) =
          ((V.design.real {w} * exposureIndicator M.graph r i t true w +
            V.design.real {w} * exposureIndicator M.graph r i t false w) / p ^ 2) *
              (1 + M.noiseVarBound) := fun w ↦ by ring
    simp_rw [hrew, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib]
  calc ∑ w : TreatmentMatrix N T, V.design.real {w} *
        ∫ ω, (htTerm M V.design r i t ω) ^ 2 ∂(M.jointMeasure f (Measure.dirac w))
    _ ≤ ∑ w : TreatmentMatrix N T, V.design.real {w} *
          (((exposureIndicator M.graph r i t true w + exposureIndicator M.graph r i t false w) /
            p ^ 2) * (1 + M.noiseVarBound)) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hterm w) measureReal_nonneg
    _ = ((∑ w : TreatmentMatrix N T, V.design.real {w} * exposureIndicator M.graph r i t true w +
          ∑ w : TreatmentMatrix N T, V.design.real {w} * exposureIndicator M.graph r i t false w) /
            p ^ 2) * (1 + M.noiseVarBound) := halg
    _ = ((p + p) / p ^ 2) * (1 + M.noiseVarBound) := by
        rw [hsum_ind true, hsum_ind false, hp_eq]
    _ = 2 * (1 + M.noiseVarBound) / p := by field_simp [hp_pos.ne']; ring

/-- **Sharp vertical-design close-by covariance bound** (dropping the factor `4` via disjoint
arm exposure events `X_1 * X_0 = 0` and `p_{it}^r ≤ 1 / 2`):
`|cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f V.design]| ≤`
`(1 + M.noiseVarBound) / (p * p')`. -/
theorem abs_covariance_htTerm_verticalDesign_le {ℓ : ℕ} (M : InterferenceModel N T S)
    (f : Measure S) [IsProbabilityMeasure f] (V : VerticalDesign N T ℓ)
    (r : ℕ) (i i' : Fin N) (t t' : Fin T) :
    |cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f V.design]| ≤
      (1 + M.noiseVarBound) /
        (exposureProb M.graph V.design r i t true *
          exposureProb M.graph V.design r i' t' true) := by
  let p := exposureProb M.graph V.design r i t true
  let p' := exposureProb M.graph V.design r i' t' true
  have hp_pos : 0 < p := V.exposureProb_pos M.graph r i t true
  have hp'_pos : 0 < p' := V.exposureProb_pos M.graph r i' t' true
  have hp_le : p ≤ 1 / 2 := exposureProb_verticalDesign_le_half V M.graph r i t true
  have hp'_le : p' ≤ 1 / 2 := exposureProb_verticalDesign_le_half V M.graph r i' t' true
  have hcs := abs_covariance_le_sqrt_integral_sq_mul
    (memLp_two_htTerm M f V.design r i t) (memLp_two_htTerm M f V.design r i' t')
  have h1 := Real.sqrt_le_sqrt (integral_htTerm_sq_verticalDesign_le M f V r i t)
  have h2 := Real.sqrt_le_sqrt (integral_htTerm_sq_verticalDesign_le M f V r i' t')
  have hnn : 0 ≤ 1 + M.noiseVarBound := by linarith [M.noiseVarBound_nonneg]
  have hsqrt_pp : 2 * √(p * p') ≤ 1 := by
    have hprod : p * p' ≤ (1 / 2 : ℝ) ^ 2 := by
      have := mul_le_mul hp_le hp'_le hp'_pos.le (by norm_num)
      linarith
    calc 2 * √(p * p') ≤ 2 * √((1 / 2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)
      _ = 1 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
  calc |cov[htTerm M V.design r i t, htTerm M V.design r i' t'; M.jointMeasure f V.design]|
    _ ≤ √(2 * (1 + M.noiseVarBound) / p) * √(2 * (1 + M.noiseVarBound) / p') :=
        hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * (1 + M.noiseVarBound) / √(p * p') := by
        have hnn2 : 0 ≤ 2 * (1 + M.noiseVarBound) := by positivity
        rw [Real.sqrt_div hnn2, Real.sqrt_div hnn2, div_mul_div_comm,
          Real.mul_self_sqrt hnn2, ← Real.sqrt_mul hp_pos.le]
    _ = (2 * √(p * p')) * (1 + M.noiseVarBound) / (p * p') := by
        have hs : √(p * p') ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp_pos hp'_pos)).ne'
        have hsq : √(p * p') ^ 2 = p * p' := Real.sq_sqrt (mul_pos hp_pos hp'_pos).le
        field_simp [hs]
        rw [hsq]
        ring
    _ ≤ 1 * (1 + M.noiseVarBound) / (p * p') := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt_pp hnn) (mul_pos hp_pos hp'_pos).le
    _ = (1 + M.noiseVarBound) / (p * p') := by ring

end CloseByCovariance

end Papers.arxiv_2511_06685

end
end
