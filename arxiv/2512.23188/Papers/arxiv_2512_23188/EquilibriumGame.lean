module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2512_23188.ControlledCTMC

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cost Integrability, Mean-Field Best Responses, Nash Equilibrium, and GameTheory Bridge

Integrability and linear decomposition of `expectedCostFrom` and `expectedCost` across initial
states, best-response optimality, multi-population mean-field Nash equilibria
(`IsMFGNashEquilibrium` and `IsBoundedMFGNashEquilibrium`), equivalence to
`GameTheory.IsNashEquilibriumOn`, and non-vacuity and separation witnesses from Huaning Liu,
Junke Yang, Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı, *Incorporating Authority
Perception, Economic Status, and Behavioral Response in Infectious Disease Control*
(`arXiv:2512.23188`).

## Main declarations

* `integrableOn_expectedCostFrom_integrand`, `integrableOn_expectedCost_integrand`,
  `integrableOn_expectedCost_integrand_of_bounded`, `expectedCost_eq_sum_expectedCostFrom`,
  `integrableOn_expectedCost_integrand_of_continuousOn`: integrability and conditional-flow
  decomposition of expected running cost functionals.
* `IsBestResponseControl`, `IsBoundedBestResponseControl`, `IsMFGNashEquilibrium`,
  `IsBoundedMFGNashEquilibrium`, `IsMFGNashEquilibrium.toBounded`: best-response optimality and
  multi-population mean-field Nash equilibrium definitions.
* `isBoundedBestResponseControl_iff_isBestResponseOn`,
  `isBoundedMFGNashEquilibrium_iff_isNashEquilibriumOn`: exact bridges to
  `GameTheory.IsBestResponseOn` and `GameTheory.IsNashEquilibriumOn`.
* `exists_isBoundedSIRControl`, `exists_control_separation_witnesses`,
  `exists_isMFGNashEquilibrium`, `exists_not_isBestResponseControl`: concrete non-vacuity and
  separation witnesses.

## Source correspondence

* Main text Model section (`Equilibrium Notion`, lines 254--273) & SI Section 2 (lines 541--592) of
  `arXiv:2512.23188`: `IsBestResponseControl`, `IsBoundedBestResponseControl`,
  `IsMFGNashEquilibrium`, `IsBoundedMFGNashEquilibrium`,
  `isBoundedBestResponseControl_iff_isBestResponseOn`,
  `isBoundedMFGNashEquilibrium_iff_isNashEquilibriumOn`, `expectedCost_eq_sum_expectedCostFrom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

/-! ### 1. Expected-cost integrability and conditional decomposition -/

private lemma continuousOn_desiredSocialization_of_continuousOn (P : EpidemicParams)
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {k : PopulationGroup} {T : ℝ}
    (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T)) (e : SIRState) :
    ContinuousOn (desiredSocialization P lam k e) (Icc 0 T) := by
  rcases hk : k.authority with _ | _
  · rw [show desiredSocialization P lam k e = lam k e from
      funext fun t ↦ desiredSocialization_follower P lam hk e t]
    exact hlam e
  · cases e
    · rw [show desiredSocialization P lam k .S = fun _ ↦ 1 from
        funext fun t ↦ desiredSocialization_indifferent_S P lam hk t]
      exact continuousOn_const
    · rw [show desiredSocialization P lam k .I = fun _ ↦ P.xiI from
        funext fun t ↦ desiredSocialization_indifferent_I P lam hk t]
      exact continuousOn_const
    · rw [show desiredSocialization P lam k .R = fun _ ↦ 1 from
        funext fun t ↦ desiredSocialization_indifferent_R P lam hk t]
      exact continuousOn_const

private lemma integrableOn_cost_term {P : EpidemicParams} {lam : PopulationGroup →
    SIRState → ℝ → ℝ} {k : PopulationGroup} {a b T : ℝ} {alpha : SIRState → ℝ → ℝ}
    {nu : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ SIRState} (ha0 : 0 ≤ a) (hbT : b ≤ T)
    (hlam : ∀ e', ContinuousOn (lam k e') (Icc 0 T)) (hctrl : IsAdmissibleSIRControl T alpha nu)
    (hq : ContinuousOn q (Icc a b)) :
    IntegrableOn (fun s ↦ ∑ e' : SIRState, q s e' *
      runningCost P lam k s e' (alpha e' s) (nu s)) (Icc a b) := by
  refine integrable_finsetSum _ fun e' _ ↦ ?_
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
  have hdes := (continuousOn_desiredSocialization_of_continuousOn P hlam e').mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdes
  have hsq_dev : IntegrableOn
      (fun s ↦ (desiredSocialization P lam k e' s - alpha e' s) ^ 2) (Icc a b) := by
    refine (integrableOn_const (C := (max M 0 + 1) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
      (((hdes.aestronglyMeasurable measurableSet_Icc).sub
        (hctrl.1 e').aestronglyMeasurable).pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 : |desiredSocialization P lam k e' s| ≤ max M 0 := by
      have hb := hM s hs; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left M 0)
    have h2 : |alpha e' s| ≤ 1 := by
      simpa only [abs_of_nonneg (hctrl.2.1 e' s (hsub hs)).1] using (hctrl.2.1 e' s (hsub hs)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 h2)) 2
  have hrc : IntegrableOn (fun s ↦ runningCost P lam k s e' (alpha e' s) (nu s)) (Icc a b) := by
    cases e'
    · simp only [runningCost_S]
      exact (hsq_dev.const_mul (P.cLam k)).add ((hctrl.2.2.2.2.mono_set hsub).const_mul (P.cNu k))
    · simp only [runningCost_I]
      exact hsq_dev.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
    · simp only [runningCost_R]; exact hsq_dev
  have hqe := (EuclideanSpace.proj (𝕜 := ℝ) e').continuous.comp_continuousOn hq
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hqe
  refine (hrc.norm.const_mul (max Q 0)).mono'
    ((hqe.aestronglyMeasurable measurableSet_Icc).mul hrc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hQ s hs).trans (le_max_left Q 0)) (norm_nonneg _)

section CostIntegrability
variable (P : EpidemicParams) {lam : PopulationGroup → SIRState → ℝ → ℝ} (k : PopulationGroup)
  {T : ℝ} {z : ℝ → ℝ} {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}

/-- Integrability of the `expectedCostFrom` integrand on `Icc t T` for admissible controls. -/
theorem integrableOn_expectedCostFrom_integrand
    (hlam : ∀ e', ContinuousOn (lam k e') (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (alpha .S) nu))
    (hctrl : IsAdmissibleSIRControl T alpha nu)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (e : SIRState) :
    IntegrableOn (fun s ↦ ∑ e' : SIRState, agentStateFlowFrom P k T z (alpha .S) nu t e s e' *
      runningCost P lam k s e' (alpha e' s) (nu s)) (Icc t T) :=
  integrableOn_cost_term ht le_rfl hlam hctrl (continuousOn_agentStateFlowFrom hgen ht htT e)

/-- Integrability of the `expectedCost` integrand on `Icc 0 T` for admissible controls. -/
theorem integrableOn_expectedCost_integrand
    (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (alpha .S) nu))
    (hctrl : IsAdmissibleSIRControl T alpha nu) :
    IntegrableOn (fun s ↦ ∑ e : SIRState, agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e *
      runningCost P lam k s e (alpha e s) (nu s)) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · exact integrableOn_cost_term le_rfl le_rfl hlam hctrl
      (continuousOn_agentStateFlow hgen (P.p0 k) hT)
  · rw [Icc_eq_empty (not_le.mp hT).not_ge]; exact integrableOn_empty

/-- Integrability of the `expectedCost` integrand on `Icc 0 T` under `IsBoundedSIRControl`. -/
theorem integrableOn_expectedCost_integrand_of_bounded {V : ℝ}
    (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (alpha .S) nu))
    (hbdd : IsBoundedSIRControl T V alpha nu) :
    IntegrableOn (fun s ↦ ∑ e : SIRState, agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e *
      runningCost P lam k s e (alpha e s) (nu s)) (Icc 0 T) :=
  integrableOn_expectedCost_integrand P k hlam hgen hbdd.toAdmissible

/-- Linearity decomposition of `expectedCost` in terms of `expectedCostFrom` at `t = 0`. -/
theorem expectedCost_eq_sum_expectedCostFrom (hT : 0 ≤ T)
    (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T))
    (hgen : Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (alpha .S) nu))
    (hctrl : IsAdmissibleSIRControl T alpha nu) :
    expectedCost P lam k T z alpha nu =
      ∑ e : SIRState, P.p0 k e * expectedCostFrom P lam k T z alpha nu 0 e := by
  have hint_e (e : SIRState) : IntervalIntegrable (fun s ↦ ∑ e' : SIRState,
      agentStateFlowFrom P k T z (alpha .S) nu 0 e s e' *
        runningCost P lam k s e' (alpha e' s) (nu s)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
      (integrableOn_expectedCostFrom_integrand P k hlam hgen hctrl le_rfl hT e)
  rw [expectedCost_def]
  have hinner : (fun s ↦ ∑ e' : SIRState, agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e' *
        runningCost P lam k s e' (alpha e' s) (nu s)) =
      (fun s ↦ ∑ e : SIRState, P.p0 k e * ∑ e' : SIRState,
        agentStateFlowFrom P k T z (alpha .S) nu 0 e s e' *
          runningCost P lam k s e' (alpha e' s) (nu s)) := by
    ext s; have hflow (e' : SIRState) : agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e' =
        ∑ e : SIRState, P.p0 k e * agentStateFlowFrom P k T z (alpha .S) nu 0 e s e' := by
      simp [agentStateFlow_eq_sum_agentStateFlowFrom]
    simp_rw [hflow, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [hinner, intervalIntegral.integral_finsetSum fun e _ ↦ (hint_e e).const_mul (P.p0 k e)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, expectedCostFrom_def]

end CostIntegrability

/-- Integrability of the `expectedCost` integrand on `Icc 0 T` under continuous `nu`. -/
theorem integrableOn_expectedCost_integrand_of_continuousOn {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : PopulationGroup → SIRState → ℝ → ℝ}
    (k : PopulationGroup) {T : ℝ} {z : ℝ → ℝ} {alpha : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hlam : ∀ e, ContinuousOn (lam k e) (Icc 0 T)) (hm_z : Measurable z)
    (hint_z : IntegrableOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    (hm_a : ∀ e, Measurable (alpha e)) (ha : ∀ e, ∀ t ∈ Icc 0 T, alpha e t ∈ Icc (0 : ℝ) 1)
    (hm_nu : Measurable nu) (hcont_nu : ContinuousOn nu (Icc 0 T))
    (hnu_nn : ∀ t ∈ Icc 0 T, 0 ≤ nu t) :
    IntegrableOn (fun s ↦ ∑ e : SIRState, agentStateFlow P k T z (alpha .S) nu (P.p0 k) s e *
      runningCost P lam k s e (alpha e s) (nu s)) (Icc 0 T) := by
  obtain ⟨_, _, hbdd⟩ := isBoundedSIRControl_of_continuousOn hm_a ha hm_nu hcont_nu hnu_nn
  exact integrableOn_expectedCost_integrand_of_bounded P k hlam
    (isLocallyIntegrableGenerator_controlledSIRGeneratorPath hP k hm_z hint_z hz_nn
      hbdd.toAdmissible) hbdd

/-! ### 2. Mean-field best responses, Nash equilibrium, and `GameTheory` bridge -/

section Equilibrium
variable (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ)

/-- Best-response optimality for group `k` against `z` over admissible SIR controls. -/
def IsBestResponseControl (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : Prop :=
  IsAdmissibleSIRControl T alpha nu ∧ ∀ alpha' nu', IsAdmissibleSIRControl T alpha' nu' →
    expectedCost P lam k T z alpha nu ≤ expectedCost P lam k T z alpha' nu'
lemma isBestResponseControl_def (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : IsBestResponseControl P lam k T z alpha nu =
      (IsAdmissibleSIRControl T alpha nu ∧ ∀ alpha' nu', IsAdmissibleSIRControl T alpha' nu' →
        expectedCost P lam k T z alpha nu ≤ expectedCost P lam k T z alpha' nu') := rfl
@[simp, grind =] theorem isBestResponseControl_iff (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : IsBestResponseControl P lam k T z alpha nu ↔
      IsAdmissibleSIRControl T alpha nu ∧ ∀ alpha' nu', IsAdmissibleSIRControl T alpha' nu' →
        expectedCost P lam k T z alpha nu ≤ expectedCost P lam k T z alpha' nu' := Iff.rfl

/-- Bounded best-response optimality for group `k` against `z` over `V`-bounded controls. -/
def IsBoundedBestResponseControl (k : PopulationGroup) (T V : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : Prop :=
  IsBoundedSIRControl T V alpha nu ∧ ∀ alpha' nu', IsBoundedSIRControl T V alpha' nu' →
    expectedCost P lam k T z alpha nu ≤ expectedCost P lam k T z alpha' nu'
lemma isBoundedBestResponseControl_def (k : PopulationGroup) (T V : ℝ) (z : ℝ → ℝ)
    (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) : IsBoundedBestResponseControl P lam k T V z alpha nu =
      (IsBoundedSIRControl T V alpha nu ∧ ∀ alpha' nu', IsBoundedSIRControl T V alpha' nu' →
        expectedCost P lam k T z alpha nu ≤ expectedCost P lam k T z alpha' nu') := rfl
@[simp, grind =] theorem isBoundedBestResponseControl_iff (k : PopulationGroup) (T V : ℝ)
    (z : ℝ → ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ) :
    IsBoundedBestResponseControl P lam k T V z alpha nu ↔ IsBoundedSIRControl T V alpha nu ∧
      ∀ alpha' nu', IsBoundedSIRControl T V alpha' nu' →
        expectedCost P lam k T z alpha nu ≤ expectedCost P lam k T z alpha' nu' := Iff.rfl

/-- Multi-population mean-field Nash equilibrium `(alpha, nu)` with consistent aggregate `z`. -/
def IsMFGNashEquilibrium (T : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, IsBestResponseControl P lam k T (z k) (alpha k) (nu k)) ∧
  ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
    (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t
lemma isMFGNashEquilibrium_def (T : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) :
    IsMFGNashEquilibrium P lam T z alpha nu =
      ((∀ k, IsBestResponseControl P lam k T (z k) (alpha k) (nu k)) ∧
        ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
          (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t) := rfl
@[simp, grind =] theorem isMFGNashEquilibrium_iff (T : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) :
    IsMFGNashEquilibrium P lam T z alpha nu ↔
      (∀ k, IsBestResponseControl P lam k T (z k) (alpha k) (nu k)) ∧
      ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
        (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t := Iff.rfl

/-- Bounded multi-population mean-field Nash equilibrium `(alpha, nu)` with bound `V`. -/
def IsBoundedMFGNashEquilibrium (T V : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) : Prop :=
  (∀ k, IsBoundedBestResponseControl P lam k T V (z k) (alpha k) (nu k)) ∧
  ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
    (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t
lemma isBoundedMFGNashEquilibrium_def (T V : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) :
    IsBoundedMFGNashEquilibrium P lam T V z alpha nu =
      ((∀ k, IsBoundedBestResponseControl P lam k T V (z k) (alpha k) (nu k)) ∧
        ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
          (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t) := rfl
@[simp, grind =] theorem isBoundedMFGNashEquilibrium_iff (T V : ℝ) (z : PopulationGroup → ℝ → ℝ)
    (alpha : PopulationGroup → SIRState → ℝ → ℝ) (nu : PopulationGroup → ℝ → ℝ) :
    IsBoundedMFGNashEquilibrium P lam T V z alpha nu ↔
      (∀ k, IsBoundedBestResponseControl P lam k T V (z k) (alpha k) (nu k)) ∧
      ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
        (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t := Iff.rfl

/-- Bridge between `IsBoundedBestResponseControl` and `GameTheory.IsBestResponseOn`. -/
theorem isBoundedBestResponseControl_iff_isBestResponseOn (k : PopulationGroup) (T V : ℝ)
    (z : PopulationGroup → ℝ → ℝ) (alpha : PopulationGroup → SIRState → ℝ → ℝ)
    (nu : PopulationGroup → ℝ → ℝ) :
    IsBoundedBestResponseControl P lam k T V (z k) (alpha k) (nu k) ↔
      GameTheory.IsBestResponseOn (fun _ : PopulationGroup ↦
          {c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) | IsBoundedSIRControl T V c.1 c.2})
        (fun j x ↦ -expectedCost P lam j T (z j) (x j).1 (x j).2)
        k (fun l ↦ (alpha l, nu l)) (alpha k, nu k) := by
  rw [isBoundedBestResponseControl_iff, GameTheory.isBestResponseOn_iff]
  simp only [Set.mem_ofPred_eq, Function.update_self, neg_le_neg_iff]
  exact ⟨fun ⟨hmem, hopt⟩ ↦ ⟨hmem, fun c hc ↦ hopt c.1 c.2 hc⟩,
    fun ⟨hmem, hopt⟩ ↦ ⟨hmem, fun a' n' h' ↦ hopt (a', n') h'⟩⟩

/-- Direct bridge between `IsBoundedMFGNashEquilibrium` and `GameTheory.IsNashEquilibriumOn` for
the six-group game with frozen `z` and negated costs, together with the `z` fixed-point law. -/
theorem isBoundedMFGNashEquilibrium_iff_isNashEquilibriumOn (T V : ℝ)
    (z : PopulationGroup → ℝ → ℝ) (alpha : PopulationGroup → SIRState → ℝ → ℝ)
    (nu : PopulationGroup → ℝ → ℝ) :
    IsBoundedMFGNashEquilibrium P lam T V z alpha nu ↔
      GameTheory.IsNashEquilibriumOn (fun _ : PopulationGroup ↦
          {c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) | IsBoundedSIRControl T V c.1 c.2})
        (fun k x ↦ -expectedCost P lam k T (z k) (x k).1 (x k).2) (fun k ↦ (alpha k, nu k)) ∧
      ∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P (fun l s ↦ alpha l .I s)
        (fun l ↦ agentStateFlow P l T (z l) (alpha l .S) (nu l) (P.p0 l)) k t := by
  rw [isBoundedMFGNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  exact and_congr_left fun _ ↦
    forall_congr' fun k ↦ isBoundedBestResponseControl_iff_isBestResponseOn P lam k T V z alpha nu

end Equilibrium

/-- Unbounded mean-field Nash equilibria whose controls are `V`-bounded are bounded equilibria. -/
theorem IsMFGNashEquilibrium.toBounded {P : EpidemicParams}
    {lam : PopulationGroup → SIRState → ℝ → ℝ} {T V : ℝ} {z : PopulationGroup → ℝ → ℝ}
    {alpha : PopulationGroup → SIRState → ℝ → ℝ} {nu : PopulationGroup → ℝ → ℝ}
    (h : IsMFGNashEquilibrium P lam T z alpha nu)
    (hbdd : ∀ k, IsBoundedSIRControl T V (alpha k) (nu k)) :
    IsBoundedMFGNashEquilibrium P lam T V z alpha nu :=
  ⟨fun k ↦ ⟨hbdd k, fun alpha' nu' h' ↦ (h.1 k).2 alpha' nu' h'.toAdmissible⟩, h.2⟩

/-! ### 3. Non-vacuity and negative separation witnesses -/

private noncomputable def diseaseFreeWitnessParams : EpidemicParams where
  m _ := 1 / 6; w _ _ := 1 / 2; beta _ := 2 / 5; gamma _ := 1 / 7; eta _ := 1 / 250
  kappa _ := 3 / 100; cLam _ := 1; cNu _ := 1; cI _ := 1; xiI := 97 / 100
  p0 _ := sirBasisVec .S

private lemma isAdmissibleParams_diseaseFreeWitnessParams :
    IsAdmissibleParams diseaseFreeWitnessParams := by
  rw [isAdmissibleParams_def]; dsimp only [diseaseFreeWitnessParams]
  refine ⟨fun _ ↦ by norm_num, ?_, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    ⟨by norm_num, by norm_num⟩, fun _ ↦ sirBasisVec_mem_massSimplex .S⟩
  rw [sum_populationGroup]; norm_num

private lemma diseaseFreeWitness_flow_eq (k : PopulationGroup) (alphaS : ℝ → ℝ)
    (hm_a : Measurable alphaS) (ha : ∀ t ∈ Icc (0 : ℝ) 1, alphaS t ∈ Icc (0 : ℝ) 1) :
    EqOn (fun _ : ℝ ↦ sirBasisVec .S)
      (agentStateFlow diseaseFreeWitnessParams k 1 (fun _ ↦ 0) alphaS (fun _ ↦ 0)
        (diseaseFreeWitnessParams.p0 k)) (Icc 0 1) := by
  let alpha : SIRState → ℝ → ℝ := fun e t ↦ match e with | .S => alphaS t | _ => 1
  have hctrl : IsAdmissibleSIRControl 1 alpha (fun _ ↦ 0) :=
    ⟨fun e ↦ by cases e <;> [exact hm_a; exact measurable_const; exact measurable_const],
      fun e t ht ↦ by cases e <;> [exact ha t ht; exact ⟨zero_le_one, le_rfl⟩;
        exact ⟨zero_le_one, le_rfl⟩],
      measurable_const, fun _ _ ↦ le_rfl,
      integrableOn_const (C := (0 : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)⟩
  have hgen := isLocallyIntegrableGenerator_controlledSIRGeneratorPath
    isAdmissibleParams_diseaseFreeWitnessParams k measurable_const
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ le_rfl) hctrl
  refine eqOn_agentStateFlow_of_ac hgen zero_le_one
    ((LipschitzWith.const (sirBasisVec .S)).lipschitzOnWith.absolutelyContinuousOnInterval)
    rfl (Eventually.of_forall fun t ↦ ⟨?_, ?_, ?_⟩)
  · simpa [diseaseFreeWitnessParams] using hasDerivAt_const t (sirBasisVec .S .S)
  · simpa [diseaseFreeWitnessParams] using hasDerivAt_const t (sirBasisVec .S .I)
  · simpa [diseaseFreeWitnessParams] using hasDerivAt_const t (sirBasisVec .S .R)

/-- Non-vacuity witness: there exists a time-varying bounded admissible SIR control on `[0, 1]`. -/
theorem exists_isBoundedSIRControl :
    ∃ (T V : ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ),
      0 < T ∧ 0 < V ∧ IsBoundedSIRControl T V alpha nu ∧ IsAdmissibleSIRControl T alpha nu := by
  let alpha : SIRState → ℝ → ℝ := fun e _ ↦ match e with | .S => 1 / 2 | .I => 3 / 4 | .R => 1
  let nu : ℝ → ℝ := fun t ↦ max 0 (min 2 t)
  have hbdd : IsBoundedSIRControl 1 2 alpha nu :=
    ⟨fun e ↦ by cases e <;> exact measurable_const, fun e t _ ↦ by cases e <;> norm_num [alpha],
      measurable_const.max (measurable_const.min measurable_id),
      fun t _ ↦ ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left 2 t).trans le_rfl)⟩⟩
  exact ⟨1, 2, alpha, nu, zero_lt_one, by norm_num, hbdd, hbdd.toAdmissible⟩

/-- Negative and separation witnesses for `IsAdmissibleSIRControl` and `IsBoundedSIRControl`. -/
theorem exists_control_separation_witnesses :
    (¬ IsAdmissibleSIRControl 1 (fun _ _ ↦ 2) (fun _ ↦ 1)) ∧
    (¬ IsAdmissibleSIRControl 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ -1)) ∧
    (IsAdmissibleSIRControl 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ 2) ∧
      ¬ IsBoundedSIRControl 1 1 (fun _ _ ↦ 1 / 2) (fun _ ↦ 2)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · linarith [(h.2.1 .S 0 ⟨le_rfl, zero_le_one⟩).2]
  · linarith [h.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩]
  · exact ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩,
      measurable_const, fun _ _ ↦ by norm_num, integrableOn_const (hs := measure_Icc_lt_top.ne)⟩
  · linarith [(h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2]

/-- Non-vacuity witness: `diseaseFreeWitnessParams` with `lam k e t = 3 / 5` admits an explicit
`IsMFGNashEquilibrium` and `IsBoundedMFGNashEquilibrium` on `[0, 1]`. -/
theorem exists_isMFGNashEquilibrium :
    ∃ (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (T V : ℝ)
      (z : PopulationGroup → ℝ → ℝ) (alpha : PopulationGroup → SIRState → ℝ → ℝ)
      (nu : PopulationGroup → ℝ → ℝ),
      0 < T ∧ 0 < V ∧ IsAdmissibleParams P ∧ IsContinuousPolicy lam T ∧
        IsMFGNashEquilibrium P lam T z alpha nu ∧
        IsBoundedMFGNashEquilibrium P lam T V z alpha nu := by
  let P := diseaseFreeWitnessParams; have hP := isAdmissibleParams_diseaseFreeWitnessParams
  let lam : PopulationGroup → SIRState → ℝ → ℝ := fun _ _ _ ↦ 3 / 5
  have hlam : IsContinuousPolicy lam 1 :=
    ⟨fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  let z : PopulationGroup → ℝ → ℝ := fun _ _ ↦ 0; let nu : PopulationGroup → ℝ → ℝ := fun _ _ ↦ 0
  let alpha : PopulationGroup → SIRState → ℝ → ℝ := fun k e t ↦ desiredSocialization P lam k e t
  have hm_a (k : PopulationGroup) (e : SIRState) : Measurable (alpha k e) := by
    rcases hk : k.authority with _ | _
    · simp only [alpha, desiredSocialization_follower P lam hk]; exact measurable_const
    · cases e <;> simp [alpha, desiredSocialization_indifferent_S P lam hk,
        desiredSocialization_indifferent_I P lam hk, desiredSocialization_indifferent_R P lam hk]
  have hflow (k : PopulationGroup) := diseaseFreeWitness_flow_eq k (alpha k .S) (hm_a k .S)
    (fun _ ht ↦ desiredSocialization_mem_Icc hP hlam k .S ht)
  have hbr (k : PopulationGroup) : IsBestResponseControl P lam k 1 (z k) (alpha k) (nu k) := by
    refine ⟨⟨hm_a k, fun e t ht ↦ desiredSocialization_mem_Icc hP hlam k e ht, measurable_const,
      fun _ _ ↦ le_rfl, integrableOn_const (C := (0 : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)⟩,
      fun alpha' nu' h' ↦ ?_⟩
    have hcost0 : expectedCost P lam k 1 (z k) (alpha k) (nu k) = 0 := by
      rw [expectedCost_def, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_,
        intervalIntegral.integral_zero]
      rw [← hflow k (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs), sum_SIRState]
      simp [alpha, nu, sirBasisVec_apply, runningCost_S]
    rw [hcost0]
    exact expectedCost_nonneg hP lam (isLocallyIntegrableGenerator_controlledSIRGeneratorPath hP k
      measurable_const (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ le_rfl) h')
      zero_le_one
  have hneq : IsMFGNashEquilibrium P lam 1 z alpha nu := ⟨hbr, fun k t ht ↦ by
    rw [aggregateInfectedSocialization_def]; symm
    exact Finset.sum_eq_zero fun l _ ↦ by rw [← hflow l ht]; simp [sirBasisVec_apply]⟩
  exact ⟨P, lam, 1, 1, z, alpha, nu, zero_lt_one, zero_lt_one, hP, hlam, hneq,
    hneq.toBounded fun k ↦ ⟨hm_a k, fun e t ht ↦ (hbr k).1.2.1 e t ht, measurable_const,
      fun _ _ ↦ ⟨le_rfl, (zero_le_one : (0 : ℝ) ≤ 1)⟩⟩⟩

/-- Non-tautology witness: deviating from `lam = 3 / 5` with `alpha = 0, nu = 0` against `z = 0`
incurs strictly positive cost `(3 / 5)^2` and is therefore not a best response. -/
theorem exists_not_isBestResponseControl :
    ∃ (P : EpidemicParams) (lam : PopulationGroup → SIRState → ℝ → ℝ) (k : PopulationGroup)
      (T : ℝ) (z : ℝ → ℝ) (alpha : SIRState → ℝ → ℝ) (nu : ℝ → ℝ),
      IsAdmissibleParams P ∧ IsAdmissibleSIRControl T alpha nu ∧
        ¬ IsBestResponseControl P lam k T z alpha nu := by
  let P := diseaseFreeWitnessParams; have hP := isAdmissibleParams_diseaseFreeWitnessParams
  let lam : PopulationGroup → SIRState → ℝ → ℝ := fun _ _ _ ↦ 3 / 5
  let z : ℝ → ℝ := fun _ ↦ 0; let nu : ℝ → ℝ := fun _ ↦ 0
  let alpha : SIRState → ℝ → ℝ := fun _ _ ↦ 0; let alpha0 : SIRState → ℝ → ℝ := fun _ _ ↦ 3 / 5
  have hadm : IsAdmissibleSIRControl 1 alpha nu :=
    ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, measurable_const,
      fun _ _ ↦ le_rfl, integrableOn_const (C := (0 : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)⟩
  refine ⟨P, lam, .LF, 1, z, alpha, nu, hP, hadm, fun hbr ↦ ?_⟩
  have hle := hbr.2 alpha0 nu ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩,
    measurable_const, fun _ _ ↦ le_rfl,
    integrableOn_const (C := (0 : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)⟩
  have hflow0 := diseaseFreeWitness_flow_eq .LF (alpha0 .S) measurable_const
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
  have hflow := diseaseFreeWitness_flow_eq .LF (alpha .S) measurable_const
    (fun _ _ ↦ ⟨le_rfl, (zero_le_one : (0 : ℝ) ≤ 1)⟩)
  have hc0 : expectedCost P lam .LF 1 z alpha0 nu = 0 := by
    rw [expectedCost_def, intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [← hflow0 (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs), sum_SIRState, runningCost_S,
      desiredSocialization_follower P lam PopulationGroup.authority_LF]
    simp [P, diseaseFreeWitnessParams, lam, alpha0, nu, sirBasisVec_apply]
  have hc : expectedCost P lam .LF 1 z alpha nu = (3 / 5 : ℝ) ^ 2 := by
    rw [expectedCost_def, intervalIntegral.integral_congr (g := fun _ ↦ (3 / 5 : ℝ) ^ 2)
        fun s hs ↦ ?_, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [← hflow (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hs), sum_SIRState, runningCost_S,
      desiredSocialization_follower P lam PopulationGroup.authority_LF]
    simp [P, diseaseFreeWitnessParams, lam, alpha, nu, sirBasisVec_apply]
  linarith

end Papers.arxiv_2512_23188
