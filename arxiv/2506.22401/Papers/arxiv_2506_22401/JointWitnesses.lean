module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi,
   "Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for
   Sample-Efficient Online RL", arXiv:2506.22401 (v1), https://arxiv.org/abs/2506.22401.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22401.GeneralFA
public import Papers.arxiv_2506_22401.EpisodicLinearRegret
public import Papers.arxiv_2506_22401.InfiniteHorizonRegret

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Non-Degenerate Joint Witnesses for Episodic and Infinite-Horizon VAC Regret Bounds

This module constructs concrete, non-degenerate finite-MDP executions (`S = Bool`, `A = Bool`,
`H = 2`, `T = 2`, `d = 3`, `ρ = Measure.dirac false`, `δ = 1 / 2`) jointly inhabiting all
hypotheses of the three main regret theorems in `arXiv:2506.22401v1`:

- `exists_general_fa_joint_witness`: jointly inhabits `general_fa_vac_regret_bound`.
- `exists_episodic_linear_vac_joint_witness`: jointly inhabits `episodic_linear_vac_regret_bound`.
- `exists_discounted_linear_vac_joint_witness`: jointly inhabits
  `discounted_linear_vac_regret_bound` at `γ = 1 / 2`.

All runs exhibit non-constant rewards and transitions, non-empty episode-`1` history `D₁ = [ξ₀]`
on which `(f₀, π₀)` incurs strictly positive empirical TD loss, and genuinely data-dependent critic
and policy updates `(f₁, π₁)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_22401

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Finite Measure, Kernel, and Filtration Helpers -/

section WitnessHelpers

private lemma norm_le_of_sq_le {E : Type*} [NormedAddCommGroup E] (x : E) {R : ℝ} (hR : 0 ≤ R)
    (hsq : ‖x‖ ^ 2 ≤ R ^ 2) : ‖x‖ ≤ R := by nlinarith [norm_nonneg x]

private lemma integrable_of_meas_bdd_witness {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

private def witnessFilt (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    Filtration ℕ (inferInstance : MeasurableSpace (α × β)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ + 2 => inferInstance
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          cases j with
          | zero => exact le_rfl
          | succ j => exact measurable_fst.comap_le
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          cases j with
          | zero => omega
          | succ j => exact le_rfl
  le'
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl

private def discreteMarkovKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] (f : α → Measure β) : Kernel α β where
  toFun := f
  measurable' := Measurable.of_discrete

private lemma isMarkovKernel_discreteMarkovKernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace α] (f : α → Measure β)
    (hf : ∀ a, IsProbabilityMeasure (f a)) : IsMarkovKernel (discreteMarkovKernel f) :=
  ⟨fun a ↦ hf a⟩

private lemma condExp_comap_fst_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [Finite α] [Finite β]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (κ : Kernel α β) [IsMarkovKernel κ]
    (g : α × β → ℝ) :
    (μ₀.compProd κ)[fun ω : α × β ↦ g ω | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[
      μ₀.compProd κ]
      fun ω : α × β ↦ ∫ q, g (ω.1, q) ∂(κ ω.1) := by
  let μ : Measure (α × β) := μ₀.compProd κ
  have hm : MeasurableSpace.comap (Prod.fst : α × β → α) inferInstance ≤
      (inferInstance : MeasurableSpace (α × β)) := measurable_fst.comap_le
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  let rhs : α × β → ℝ := fun ω ↦ ∫ q, g (ω.1, q) ∂(κ ω.1)
  have hrhs_meas : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] rhs := by
    let F : α → ℝ := fun p ↦ ∫ q, g (p, q) ∂(κ p)
    exact (Measurable.of_discrete (f := F)).stronglyMeasurable.comp_measurable
      (Measurable.of_comap_le le_rfl (f := Prod.fst))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun s _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hrhs_meas.aestronglyMeasurable).symm
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨t, _, rfl⟩
  have hs₀ : MeasurableSet (Prod.fst ⁻¹' t : Set (α × β)) := hm _ hs
  rw [← integral_indicator hs₀, ← integral_indicator hs₀,
    Measure.integral_compProd Integrable.of_finite, Measure.integral_compProd Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  by_cases hp : p ∈ t
  · have hL : (fun q ↦ (Prod.fst ⁻¹' t).indicator rhs (p, q)) =
        fun _ ↦ ∫ q', g (p, q') ∂(κ p) := by
      ext q; simp [Set.indicator_of_mem, hp, rhs]
    have hR : (fun q ↦ (Prod.fst ⁻¹' t).indicator g (p, q)) = fun q ↦ g (p, q) := by
      ext q; simp [Set.indicator_of_mem, hp]
    rw [hL, hR, integral_const, probReal_univ, one_smul]
  · have hL : (fun q ↦ (Prod.fst ⁻¹' t).indicator rhs (p, q)) = 0 := by
      ext q; simp [Set.indicator_of_notMem, hp]
    have hR : (fun q ↦ (Prod.fst ⁻¹' t).indicator g (p, q)) = 0 := by
      ext q; simp [Set.indicator_of_notMem, hp]
    rw [hL, hR]

private def finDiracSum {ι : Type*} [Fintype ι] [MeasurableSpace ι] (w : ι → ℝ) :
    Measure ι :=
  ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac i

private lemma dirac_sum_finset_props {ι : Type*} [MeasurableSpace ι] (t : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (g : ι → ℝ) (hg : Measurable g) :
    (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac i) Set.univ =
        ENNReal.ofReal (∑ i ∈ t, w i) ∧
      Integrable g (∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac i) ∧
      ∫ x, g x ∂(∑ i ∈ t, ENNReal.ofReal (w i) • Measure.dirac i) = ∑ i ∈ t, w i * g i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih =>
    rcases ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) with ⟨hu, hi, hint⟩
    have hw₀ : 0 ≤ w i₀ := hw i₀ (Finset.mem_insert_self i₀ s)
    have hsum_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i hi ↦
      hw i (Finset.mem_insert_of_mem hi)
    have h0 : Integrable g (ENNReal.ofReal (w i₀) • Measure.dirac i₀) :=
      (integrable_dirac' hg.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, FunLike.coe_add, Pi.add_apply, hu,
      smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add hw₀ hsum_nn]
    refine ⟨rfl, h0.add_measure hi, ?_⟩
    rw [integral_add_measure h0 hi, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal hw₀, integral_dirac' g i₀ hg.stronglyMeasurable, hint,
      Finset.sum_insert hi₀]

private lemma isProbabilityMeasure_finDiracSum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) :
    IsProbabilityMeasure (finDiracSum w) :=
  ⟨by
    have h := (dirac_sum_finset_props Finset.univ w (fun i _ ↦ hw i) 0 measurable_const).1
    change (finDiracSum w) Set.univ = _
    rw [finDiracSum, h, hsum, ENNReal.ofReal_one]⟩

private lemma integral_finDiracSum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (g : ι → ℝ) :
    ∫ i, g i ∂(finDiracSum w) = ∑ i : ι, w i * g i :=
  (dirac_sum_finset_props Finset.univ w (fun i _ ↦ hw i) g Measurable.of_discrete).2.2

private lemma totalVariation_dirac_toSigned {S : Type*} [MeasurableSpace S] (s : S) :
    (Measure.dirac s).toSignedMeasure.totalVariation = Measure.dirac s := by
  let j : JordanDecomposition S := ⟨Measure.dirac s, 0, Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = (Measure.dirac s).toSignedMeasure := by
    ext1 E _; rw [JordanDecomposition.toSignedMeasure, sub_apply]; simp [j]
  have hjd : (Measure.dirac s).toSignedMeasure.toJordanDecomposition = j := by
    rw [← hj, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change (Measure.dirac s).toSignedMeasure.toJordanDecomposition.posPart +
    (Measure.dirac s).toSignedMeasure.toJordanDecomposition.negPart = Measure.dirac s
  rw [hjd]; simp [j]

end WitnessHelpers

/-! ### 2. Non-Degenerate Episodic MDP and Empirical Loss / Policy Infrastructure -/

section EpisodicWitnessSetup

private def epiNext : Fin 2 → Bool × Bool → Bool
  | 0, (false, _) => true
  | 0, (true, false) => false
  | 0, (true, true) => true
  | 1, (false, _) => false
  | 1, (true, false) => false
  | 1, (true, true) => true

private def epiR : Fin 2 → Bool × Bool → ℝ
  | 0, (false, _) => 1
  | 0, (true, false) => 0
  | 0, (true, true) => 1
  | 1, (false, _) => 0
  | 1, (true, _) => 1

private def epiMDP : EpisodicMDP Bool Bool 2 where
  P h := ProbabilityTheory.Kernel.deterministic (epiNext h) Measurable.of_discrete
  isMarkov _ := inferInstance
  r := epiR
  measurable_r _ := Measurable.of_discrete
  r_nonneg h sa := by fin_cases h <;> rcases sa with ⟨_ | _, _ | _⟩ <;> norm_num [epiR]
  r_le_one h sa := by fin_cases h <;> rcases sa with ⟨_ | _, _ | _⟩ <;> norm_num [epiR]

private def epiPhi : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 3)
  | 0, (false, false) => WithLp.toLp 2 ![1, 0, 0]
  | 0, (false, true) => WithLp.toLp 2 ![0, 1, 0]
  | 0, (true, true) => WithLp.toLp 2 ![0, 1, 0]
  | 0, (true, false) => WithLp.toLp 2 ![0, 0, 1]
  | 1, (true, false) => WithLp.toLp 2 ![1, 0, 0]
  | 1, (true, true) => WithLp.toLp 2 ![0, 1, 0]
  | 1, (false, _) => WithLp.toLp 2 ![0, 0, 1]

private def epiZeta : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 1, 0]

private def epiMu : Fin 2 → Fin 3 → MeasureTheory.SignedMeasure Bool
  | 0 => ![(Measure.dirac true).toSignedMeasure, (Measure.dirac true).toSignedMeasure,
      (Measure.dirac false).toSignedMeasure]
  | 1 => ![(Measure.dirac false).toSignedMeasure, (Measure.dirac true).toSignedMeasure,
      (Measure.dirac false).toSignedMeasure]

private lemma isEpisodicLinearMDP_epiMDP :
    IsEpisodicLinearMDP epiMDP 3 epiPhi epiZeta epiMu := by
  refine ⟨fun _ ↦ Measurable.of_discrete, ?_, ?_, ?_, ?_, ?_⟩
  · intro h ⟨s, a⟩
    have hsq : ‖epiPhi h (s, a)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      fin_cases h <;> cases s <;> cases a <;>
        · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [epiPhi]
    exact norm_le_of_sq_le _ zero_le_one hsq
  · intro h
    have hsq : ‖epiZeta h‖ ^ 2 ≤ (Real.sqrt (3 : ℕ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.sq_sqrt (Nat.cast_nonneg 3)]
      simp [epiZeta]; norm_num
    exact norm_le_of_sq_le _ (Real.sqrt_nonneg _) hsq
  · intro h
    fin_cases h <;>
      · rw [signedMeasureTVNorm_apply, Fin.sum_univ_three]
        simp [epiMu, totalVariation_dirac_toSigned]
        norm_num
  · intro h ⟨s, a⟩
    fin_cases h <;> cases s <;> cases a <;>
      · rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [epiMDP, epiR, epiPhi, epiZeta]
  · intro h ⟨s, a⟩ E hE
    have hdir : ∀ s' : Bool, (Measure.dirac s').toSignedMeasure E = (Measure.dirac s' E).toReal :=
      fun s' ↦ by rw [Measure.toSignedMeasure_apply_measurable hE, Measure.real]
    fin_cases h <;> cases s <;> cases a <;>
      · rw [Fin.sum_univ_three]
        simp [epiMDP, Kernel.deterministic_apply, epiNext, epiPhi, epiMu, hdir]

private def epiTraj (p : Bool × Bool) : Fin 2 → (Bool × Bool) × Bool
  | 0 => ((false, p.1), true)
  | 1 => ((true, p.2), p.2)

private def epiTrajMeas (π : Fin 2 → Bool → Bool → ℝ) : Measure (Bool × Bool) :=
  finDiracSum fun p : Bool × Bool ↦ π 0 false p.1 * π 1 true p.2

private lemma isProbabilityMeasure_epiTrajMeas {π : Fin 2 → Bool → Bool → ℝ}
    (hπ : IsEpisodicPolicy π) : IsProbabilityMeasure (epiTrajMeas π) := by
  refine isProbabilityMeasure_finDiracSum
    (fun p ↦ mul_nonneg ((hπ.stage 0).nonneg false p.1) ((hπ.stage 1).nonneg true p.2)) ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, (hπ.stage 1).sum_eq_one true, mul_one, (hπ.stage 0).sum_eq_one false]

private lemma integral_epiTrajMeas {π : Fin 2 → Bool → Bool → ℝ} (hπ : IsEpisodicPolicy π)
    (g : Bool × Bool → ℝ) :
    ∫ p, g p ∂(epiTrajMeas π) = ∑ p : Bool × Bool, (π 0 false p.1 * π 1 true p.2) * g p := by
  dsimp only [epiTrajMeas]
  exact integral_finDiracSum _ (fun p ↦ mul_nonneg ((hπ.stage 0).nonneg false p.1)
    ((hπ.stage 1).nonneg true p.2)) g

private lemma integral_epiVisitationCompProd {π : Fin 2 → Bool → Bool → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin 2) {g : (Bool × Bool) × Bool → ℝ} (hbdd : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, g x ∂((episodicVisitationMeasure epiMDP (Measure.dirac false) π hπ h) ⊗ₘ epiMDP.P h) =
      ∫ p, g (epiTraj p h) ∂(epiTrajMeas π) := by
  rw [integral_episodicVisitationCompProd epiMDP (Measure.dirac false) π hπ h
    Measurable.of_discrete hbdd]
  have hinner : (fun sa : Bool × Bool ↦ ∫ s', g (sa, s') ∂(epiMDP.P h sa)) =
      fun sa ↦ g (sa, epiNext h sa) := by
    ext sa
    change ∫ s', g (sa, s') ∂(Kernel.deterministic (epiNext h) Measurable.of_discrete sa) = _
    rw [Kernel.deterministic_apply, integral_dirac]
  rw [hinner, integral_episodicVisitationMeasure epiMDP (Measure.dirac false) π hπ h
    Measurable.of_discrete ⟨_, fun sa ↦ hbdd.choose_spec (sa, epiNext h sa)⟩]
  rcases (by fin_cases h <;> simp : h = 0 ∨ h = 1) with rfl | rfl
  · rw [Fin.castSucc_zero, stageStateMeasure_zero, integral_dirac,
      integral_epiTrajMeas hπ, Fintype.sum_prod_type]
    have hsum1 : ∑ a₁ : Bool, π 1 true a₁ = 1 := (hπ.stage 1).sum_eq_one true
    simp_rw [epiTraj, epiNext]
    calc ∑ a₀ : Bool, π 0 false a₀ * g ((false, a₀), true)
        = ∑ a₀ : Bool, π 0 false a₀ * ((∑ a₁ : Bool, π 1 true a₁) * g ((false, a₀), true)) := by
          simp_rw [hsum1, one_mul]
      _ = ∑ a₀ : Bool, ∑ a₁ : Bool, (π 0 false a₀ * π 1 true a₁) * g ((false, a₀), true) := by
          refine Finset.sum_congr rfl fun a₀ _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a₁ _ ↦ by ring
  · have hs1 : stageStateMeasure epiMDP (Measure.dirac false) π hπ (1 : Fin 2).castSucc =
        epiMDP.P 0 ∘ₘ episodicVisitationMeasure epiMDP (Measure.dirac false) π hπ 0 :=
      stageStateMeasure_succ_eq_comp_visitation epiMDP (Measure.dirac false) π hπ 0
    rw [hs1, Measure.integral_bind (epiMDP.P 0).measurable.aemeasurable Integrable.of_finite]
    have hconst : (fun sa : Bool × Bool ↦
          ∫ s', (∑ a : Bool, π 1 s' a * g ((s', a), epiNext 1 (s', a))) ∂(epiMDP.P 0 sa)) =
        fun sa ↦ ∑ a : Bool, π 1 (epiNext 0 sa) a *
          g ((epiNext 0 sa, a), epiNext 1 (epiNext 0 sa, a)) := by
      ext sa
      change ∫ s', _ ∂(Kernel.deterministic (epiNext 0) Measurable.of_discrete sa) = _
      rw [Kernel.deterministic_apply, integral_dirac]
    obtain ⟨C₀, hC₀⟩ := hbdd
    rw [hconst, integral_episodicVisitationMeasure epiMDP (Measure.dirac false) π hπ 0
      Measurable.of_discrete ⟨Fintype.card Bool * (|C₀| + 1), fun sa ↦ by
        calc |∑ a : Bool, π 1 (epiNext 0 sa) a * g ((epiNext 0 sa, a), _)|
            ≤ ∑ a : Bool, |π 1 (epiNext 0 sa) a * g ((epiNext 0 sa, a), _)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Bool, (|C₀| + 1) := Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg ((hπ.stage 1).nonneg _ a)]
              exact (mul_le_mul_of_nonneg_right ((hπ.stage 1).le_one _ a)
                (abs_nonneg _)).trans (by
                  rw [one_mul]
                  exact (hC₀ _).trans ((le_abs_self C₀).trans (by linarith)))
          _ ≤ _ := by simp [Fintype.card_bool]; linarith⟩,
      Fin.castSucc_zero, stageStateMeasure_zero, integral_dirac, integral_epiTrajMeas hπ,
      Fintype.sum_prod_type]
    have hsum0 : ∑ a₀ : Bool, π 0 false a₀ = 1 := (hπ.stage 0).sum_eq_one false
    simp_rw [epiNext, epiTraj]
    calc ∑ a₀ : Bool, π 0 false a₀ * ∑ a₁ : Bool, π 1 true a₁ * g ((true, a₁), a₁)
        = (∑ a₀ : Bool, π 0 false a₀) * ∑ a₁ : Bool, π 1 true a₁ * g ((true, a₁), a₁) := by
          rw [← Finset.sum_mul]
      _ = ∑ a₁ : Bool, ∑ a₀ : Bool, (π 0 false a₀ * π 1 true a₁) * g ((true, a₁), a₁) := by
          rw [hsum0, one_mul]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
          rw [← Finset.sum_mul]
          calc π 1 true a₁ * g ((true, a₁), a₁)
              = ((∑ a₀ : Bool, π 0 false a₀) * π 1 true a₁) * g ((true, a₁), a₁) := by
                rw [hsum0, one_mul]
            _ = (∑ a₀ : Bool, π 0 false a₀ * π 1 true a₁) * g ((true, a₁), a₁) := by
                rw [Finset.sum_mul]
      _ = ∑ a₀ : Bool, ∑ a₁ : Bool, (π 0 false a₀ * π 1 true a₁) * g ((true, a₁), a₁) :=
          Finset.sum_comm

private def epiQ0 : Fin 2 → Bool × Bool → ℝ
  | 0 => linearQFunc (epiPhi 0) (WithLp.toLp 2 ![2, 2, 0])
  | 1 => 0

private def epiQ1 (a₀ : Bool) : Fin 2 → Bool × Bool → ℝ
  | 0 => linearQFunc (epiPhi 0) (WithLp.toLp 2 (if a₀ then ![2, 2, 2] else ![2, 2, 0]))
  | 1 => linearQFunc (epiPhi 1) (WithLp.toLp 2 ![1, 1, 0])

private lemma epiQ0_mem : epiQ0 ∈ Set.pi Set.univ (linearQClass epiPhi) := by
  intro h _; rcases (by fin_cases h <;> simp : h = 0 ∨ h = 1) with rfl | rfl
  · rw [mem_linearQClass_iff]
    refine ⟨WithLp.toLp 2 ![2, 2, 0], mem_linearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩, rfl⟩
    · refine norm_le_of_sq_le _ (by positivity) ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · cases s <;> cases a <;>
        · rw [linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi]
  · exact zero_mem_linearQClass epiPhi 1

private lemma epiQ1_mem (a₀ : Bool) : epiQ1 a₀ ∈ Set.pi Set.univ (linearQClass epiPhi) := by
  intro h _; rcases (by fin_cases h <;> simp : h = 0 ∨ h = 1) with rfl | rfl
  · rw [mem_linearQClass_iff]
    refine ⟨WithLp.toLp 2 (if a₀ then ![2, 2, 2] else ![2, 2, 0]),
      mem_linearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩, rfl⟩
    · refine norm_le_of_sq_le _ (by positivity) ?_
      cases a₀ <;>
        · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
    · cases a₀ <;> cases s <;> cases a <;>
        · rw [linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi]
  · rw [mem_linearQClass_iff]
    refine ⟨WithLp.toLp 2 ![1, 1, 0], mem_linearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩, rfl⟩
    · refine norm_le_of_sq_le _ (by positivity) ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · cases s <;> cases a <;>
        · rw [linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi]

private lemma epiQ0_eval_false (a : Bool) : epiQ0 0 (false, a) = 2 := by
  cases a <;> · simp [epiQ0, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]

private lemma epiQ1_eval_false (a₀ a : Bool) : epiQ1 a₀ 0 (false, a) = 2 := by
  cases a₀ <;> cases a <;>
    · simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]

private lemma epiQ1_eval_one_true (a₀ a : Bool) : epiQ1 a₀ 1 (true, a) = 1 := by
  cases a <;> · simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]

private lemma proxyVInit_epi_le_two {f' : Fin 2 → Bool × Bool → ℝ}
    (hf' : f' ∈ Set.pi Set.univ (linearQClass epiPhi)) {π' : Fin 2 → Bool → Bool → ℝ}
    (hπ' : IsEpisodicPolicy π') : proxyVInit 2 (Measure.dirac false) f' π' ≤ 2 := by
  rw [proxyVInit_succ, proxyVStageInit_apply, integral_dirac, proxyVStage_apply]
  calc ∑ a : Bool, π' 0 false a * f' 0 (false, a)
      ≤ ∑ a : Bool, π' 0 false a * 2 := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (by simpa using (abs_le.mp (abs_le_of_mem_pi_linearQClass hf' 0
          (false, a))).2) ((hπ'.stage 0).nonneg false a)
    _ = 2 := by rw [← Finset.sum_mul, (hπ'.stage 0).sum_eq_one false, one_mul]

private lemma proxyVInit_epiQ0 {π : Fin 2 → Bool → Bool → ℝ} (hπ : IsEpisodicPolicy π) :
    proxyVInit 2 (Measure.dirac false) epiQ0 π = 2 := by
  rw [proxyVInit_succ, proxyVStageInit_apply, integral_dirac, proxyVStage_apply]
  simp_rw [epiQ0_eval_false]; rw [← Finset.sum_mul, (hπ.stage 0).sum_eq_one false, one_mul]

private lemma proxyVInit_epiQ1 (a₀ : Bool) {π : Fin 2 → Bool → Bool → ℝ} (hπ : IsEpisodicPolicy π) :
    proxyVInit 2 (Measure.dirac false) (epiQ1 a₀) π = 2 := by
  rw [proxyVInit_succ, proxyVStageInit_apply, integral_dirac, proxyVStage_apply]
  simp_rw [epiQ1_eval_false]; rw [← Finset.sum_mul, (hπ.stage 0).sum_eq_one false, one_mul]

private lemma bddBelow_epiS (D_h : List ((Bool × Bool) × Bool)) (f : Fin 2 → Bool × Bool → ℝ)
    {π : Fin 2 → Bool → Bool → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin 2) :
    BddBelow ((fun g_h : Bool × Bool → ℝ ↦ (D_h.map fun ξ ↦
      ∑ a' : Bool, stageNextPolicy π h ξ.2 a' *
        (epiMDP.r h ξ.1 + (if hlt : h.1 + 1 < 2 then f ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
          g_h ξ.1) ^ 2).sum) '' linearQClass epiPhi h) := ⟨0, by
  rintro _ ⟨g_h, _, rfl⟩
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨ξ, _, rfl⟩
    exact Finset.sum_nonneg fun a' _ ↦
      mul_nonneg ((isStagePolicy_stageNextPolicy hπ h).nonneg ξ.2 a') (sq_nonneg _)⟩

private lemma episodicEmpiricalLoss_nonneg_of_mem (D : Fin 2 → List ((Bool × Bool) × Bool))
    {f' : Fin 2 → Bool × Bool → ℝ} (hf' : f' ∈ Set.pi Set.univ (linearQClass epiPhi))
    {π' : Fin 2 → Bool → Bool → ℝ} (hπ' : IsEpisodicPolicy π') :
    0 ≤ episodicEmpiricalLoss epiMDP (linearQClass epiPhi) D f' π' := by
  rw [episodicEmpiricalLoss_apply]
  refine Finset.sum_nonneg fun h _ ↦ ?_
  rw [episodicStageLoss_def, sub_nonneg]
  simpa only [episodicTDResidual_apply] using
    csInf_le (bddBelow_epiS (D h) f' hπ' h) ⟨f' h, hf' h (Set.mem_univ h), rfl⟩

private lemma episodicEmpiricalLoss_epiQ1_eq_zero (p : Bool × Bool)
    {π' : Fin 2 → Bool → Bool → ℝ} (hπ' : IsEpisodicPolicy π') :
    episodicEmpiricalLoss epiMDP (linearQClass epiPhi) (fun h ↦ [epiTraj p h])
      (epiQ1 p.1) π' = 0 := by
  rw [episodicEmpiricalLoss_apply]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  rw [episodicStageLoss_def]
  let S_fn : (Bool × Bool → ℝ) → ℝ := fun g_h ↦ ([epiTraj p h].map fun ξ ↦
    ∑ a' : Bool, stageNextPolicy π' h ξ.2 a' *
      (epiMDP.r h ξ.1 + (if hlt : h.1 + 1 < 2 then epiQ1 p.1 ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        g_h ξ.1) ^ 2).sum
  have hzero_f : S_fn (epiQ1 p.1 h) = 0 := by
    rcases (by fin_cases h <;> simp : h = 0 ∨ h = 1) with rfl | rfl
    · simp only [S_fn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        epiTraj]
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      have hr : epiMDP.r 0 (false, p.1) = 1 := by cases p.1 <;> rfl
      have hlt : (0 : Fin 2).1 + 1 < 2 := by norm_num
      have hidx : (⟨(0 : Fin 2).1 + 1, hlt⟩ : Fin 2) = 1 := rfl
      split_ifs
      rw [hr, hidx, epiQ1_eval_one_true, epiQ1_eval_false]; norm_num
    · simp only [S_fn, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        epiTraj]
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      have hr : epiMDP.r 1 (true, p.2) = 1 := by cases p.2 <;> rfl
      have hlt : ¬ (1 : Fin 2).1 + 1 < 2 := by norm_num
      split_ifs
      rw [hr, epiQ1_eval_one_true]; norm_num
  have hbdd := bddBelow_epiS [epiTraj p h] (epiQ1 p.1) hπ' h
  have hinf0 : sInf (S_fn '' linearQClass epiPhi h) = 0 := le_antisymm
    (hzero_f ▸ csInf_le hbdd ⟨epiQ1 p.1 h, epiQ1_mem p.1 h (Set.mem_univ h), rfl⟩)
    (le_csInf ⟨0, epiQ1 p.1 h, epiQ1_mem p.1 h (Set.mem_univ h), hzero_f⟩ fun _ ⟨_, _, hy⟩ ↦
      hy ▸ List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨ξ, _, rfl⟩
        exact Finset.sum_nonneg fun a' _ ↦
          mul_nonneg ((isStagePolicy_stageNextPolicy hπ' h).nonneg ξ.2 a') (sq_nonneg _))
  have hf_eq : ([epiTraj p h].map fun ξ ↦ ∑ a' : Bool, stageNextPolicy π' h ξ.2 a' *
      episodicTDResidual epiMDP (epiQ1 p.1) (epiQ1 p.1) h ξ a' ^ 2).sum = S_fn (epiQ1 p.1 h) := by
    simp_rw [episodicTDResidual_apply]; rfl
  rw [hf_eq, hzero_f]; change 0 - sInf (S_fn '' linearQClass epiPhi h) = 0; rw [hinf0, sub_zero]

private def epiPi0 : Fin 2 → Bool → Bool → ℝ := fun h ↦ logLinearStagePolicy (epiPhi h) 0

private lemma isEpisodicPolicy_epiPi0 : IsEpisodicPolicy epiPi0 :=
  isEpisodicPolicy_iff.mpr fun h ↦
    isStagePolicy_logLinearStagePolicy (isEpisodicLinearMDP_epiMDP.measurable_φ h) 0

private lemma epiPi0_eq_boltzmann_zero (B : ℝ) (h : Fin 2) :
    epiPi0 h = boltzmannStagePolicy B (0 : Bool × Bool → ℝ) := by
  ext s a; simp [epiPi0, logLinearStagePolicy_apply, boltzmannStagePolicy_apply]

private lemma epiEmpiricalLoss_epiQ0_pos (p : Bool × Bool) :
    0 < episodicEmpiricalLoss epiMDP (linearQClass epiPhi) (fun h ↦ [epiTraj p h])
      epiQ0 epiPi0 := by
  have h0_eq : episodicStageLoss epiMDP (linearQClass epiPhi 0) [epiTraj p 0] epiQ0 epiPi0 0 =
      1 := by
    rw [episodicStageLoss_def]
    have hlt0 : (0 : Fin 2).1 + 1 < 2 := by norm_num
    have hidx0 : (⟨(0 : Fin 2).1 + 1, hlt0⟩ : Fin 2) = 1 := rfl
    have hlhs : ([epiTraj p 0].map fun ξ ↦ ∑ a' : Bool, stageNextPolicy epiPi0 0 ξ.2 a' *
        episodicTDResidual epiMDP epiQ0 epiQ0 0 ξ a' ^ 2).sum = 1 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, epiTraj,
        episodicTDResidual_apply]
      have hres : ∀ a' : Bool,
          (epiMDP.r 0 (false, p.1) + epiQ0 1 (true, a') - epiQ0 0 (false, p.1)) ^ 2 = 1 := by
        intro a'
        have hr : epiMDP.r 0 (false, p.1) = 1 := by cases p.1 <;> rfl
        have hq1 : epiQ0 1 (true, a') = 0 := rfl
        rw [hr, hq1, epiQ0_eval_false]; norm_num
      split_ifs
      simp_rw [hidx0, hres, mul_one,
        (isStagePolicy_stageNextPolicy isEpisodicPolicy_epiPi0 0).sum_eq_one true]
    let S₀ : (Bool × Bool → ℝ) → ℝ := fun g_h ↦ ([epiTraj p 0].map fun ξ ↦
      ∑ a' : Bool, stageNextPolicy epiPi0 0 ξ.2 a' *
        (epiMDP.r 0 ξ.1 + (if hlt : (0 : Fin 2).1 + 1 < 2 then
          epiQ0 ⟨0 + 1, hlt⟩ (ξ.2, a') else 0) - g_h ξ.1) ^ 2).sum
    let g_wit : Bool × Bool → ℝ := linearQFunc (epiPhi 0) (WithLp.toLp 2 ![1, 1, 0])
    have hg_mem : g_wit ∈ linearQClass epiPhi 0 := by
      rw [mem_linearQClass_iff]
      refine ⟨WithLp.toLp 2 ![1, 1, 0], mem_linearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩, rfl⟩
      · refine norm_le_of_sq_le _ (by positivity) ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      · cases s <;> cases a <;>
          · rw [linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi]
    have hg_zero : S₀ g_wit = 0 := by
      simp only [S₀, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, epiTraj]
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      have hr : epiMDP.r 0 (false, p.1) = 1 := by cases p.1 <;> rfl
      have hq1 : epiQ0 1 (true, a') = 0 := rfl
      have hgw : g_wit (false, p.1) = 1 := by
        cases p.1 <;>
          · simp [g_wit, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
      have hidx0' : (⟨0 + 1, hlt0⟩ : Fin 2) = 1 := rfl
      split_ifs
      rw [hr, hidx0', hq1, hgw]; norm_num
    have hbdd := bddBelow_epiS [epiTraj p 0] epiQ0 isEpisodicPolicy_epiPi0 0
    have hinf0 : sInf (S₀ '' linearQClass epiPhi 0) = 0 := le_antisymm
      (hg_zero ▸ csInf_le hbdd ⟨g_wit, hg_mem, rfl⟩)
      (le_csInf ⟨0, g_wit, hg_mem, hg_zero⟩ fun _ ⟨_, _, hy⟩ ↦
        hy ▸ List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨ξ, _, rfl⟩
          exact Finset.sum_nonneg fun a' _ ↦
            mul_nonneg ((isStagePolicy_stageNextPolicy isEpisodicPolicy_epiPi0 0).nonneg ξ.2 a')
              (sq_nonneg _))
    rw [hlhs]; change 1 - sInf (S₀ '' linearQClass epiPhi 0) = 1; rw [hinf0, sub_zero]
  have h1_nn :
      0 ≤ episodicStageLoss epiMDP (linearQClass epiPhi 1) [epiTraj p 1] epiQ0 epiPi0 1 := by
    rw [episodicStageLoss_def, sub_nonneg]
    exact csInf_le (bddBelow_epiS [epiTraj p 1] epiQ0 isEpisodicPolicy_epiPi0 1)
      ⟨epiQ0 1, epiQ0_mem 1 (Set.mem_univ 1), by simp_rw [episodicTDResidual_apply]⟩
  rw [episodicEmpiricalLoss_apply, Fin.sum_univ_two, h0_eq]
  linarith

private lemma epi_hasLowGEC_of_subset {Pcal : Fin 2 → Set (Bool → Bool → ℝ)}
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π) :
    HasLowGEC epiMDP (Measure.dirac false) (linearQClass epiPhi) Pcal hPcal_sub 2 := by
  rw [hasLowGEC_iff]; intro lam_tilde hlam
  let reg : ℝ := lam_tilde / ((2 : ℝ) * (3 : ℝ))
  have hreg : 0 < reg := by dsimp only [reg]; positivity
  let I_T : ℝ := episodicLinearInfoDim 3 2 reg
  have hI_nn : 0 ≤ I_T := episodicLinearInfoDim_nonneg (by norm_num) 2 hreg
  let d_val : ℝ := max ((2 : ℝ) * I_T) (36 * (2 : ℝ) ^ 3 * I_T ^ 2 / (2 : ℝ))
  have hd_nn : 0 ≤ d_val := le_trans (by positivity) (le_max_left _ _)
  refine ⟨d_val, satisfiesGECBound_iff.mpr ⟨hd_nn, fun f_seq π_seq hf hπ η hη ↦ ?_⟩⟩
  have hvd := episodic_linear_value_diff_bound isEpisodicLinearMDP_epiMDP (by norm_num)
    (Measure.dirac false) 2 f_seq hf π_seq (fun t ht ↦ hPcal_sub (hπ t ht)) hη hreg
  have hsum_le : (∑ t ∈ Finset.range 2,
        (proxyVInit 2 (Measure.dirac false) (f_seq t) (π_seq t) -
          episodicVInit epiMDP (Measure.dirac false) (π_seq t))) ≤
      ∑ t ∈ Finset.range 2,
        |proxyVInit 2 (Measure.dirac false) (f_seq t) (π_seq t) -
          episodicVInit epiMDP (Measure.dirac false) (π_seq t)| :=
    Finset.sum_le_sum fun _ _ ↦ le_abs_self _
  have hbell_eq : (∑ t ∈ (Finset.range 2).attach, ∑ i ∈ (Finset.range t.1).attach,
        ∑ h : Fin 2,
          ∫ sa, episodicSqBellmanErr epiMDP (f_seq t.1) h sa (π_seq t.1)
            ∂(episodicVisitationMeasure epiMDP (Measure.dirac false) (π_seq i.1)
              (hPcal_sub (hπ i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))))
              h)) =
      ∑ t : Fin 2, ∑ i : Fin t.1, ∑ h : Fin 2,
        ∫ sa, episodicSqBellmanErr epiMDP (f_seq t.1) h sa (π_seq t.1)
          ∂(episodicVisitationMeasure epiMDP (Measure.dirac false) (π_seq i.1)
            (hPcal_sub (hπ i.1 (i.2.trans t.2))) h) := by
    let g : (t : ℕ) → t < 2 → ℝ := fun t ht ↦ ∑ i : Fin t, ∑ h : Fin 2,
      ∫ sa, episodicSqBellmanErr epiMDP (f_seq t) h sa (π_seq t)
        ∂(episodicVisitationMeasure epiMDP (Measure.dirac false) (π_seq i.1)
          (hPcal_sub (hπ i.1 (i.2.trans ht))) h)
    have hinner : ∀ t : {t // t ∈ Finset.range 2},
        (∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin 2,
          ∫ sa, episodicSqBellmanErr epiMDP (f_seq t.1) h sa (π_seq t.1)
            ∂(episodicVisitationMeasure epiMDP (Measure.dirac false) (π_seq i.1)
              (hPcal_sub (hπ i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))))
              h)) = g t.1 (Finset.mem_range.mp t.2) := fun t ↦
      Finset.sum_bij (fun i _ ↦ (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin t.1))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun t _ ↦ hinner t]
    exact Finset.sum_bij (fun t _ ↦ (⟨t.1, Finset.mem_range.mp t.2⟩ : Fin 2))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun t _ ↦ ⟨⟨t.1, Finset.mem_range.mpr t.2⟩, Finset.mem_attach _ _, rfl⟩)
      fun _ _ ↦ rfl
  have hreg_term : (2 : ℝ) ^ 2 * reg * (3 : ℝ) * (2 : ℝ) = lam_tilde * (2 : ℝ) * (2 : ℝ) := by
    dsimp only [reg]; ring
  have hdiv_le : ((2 : ℝ) / η) * I_T ≤ d_val / η := by
    rw [show ((2 : ℝ) / η) * I_T = ((2 : ℝ) * I_T) / η by ring]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hη.le
  have hsqrt_le : 6 * (2 : ℝ) ^ 2 * I_T ≤ Real.sqrt (d_val * (2 : ℝ) * (2 : ℝ)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * (2 : ℝ) ^ 2 * I_T)]
    refine Real.sqrt_le_sqrt ?_
    have hsq_eq : (6 * (2 : ℝ) ^ 2 * I_T) ^ 2 =
        (36 * (2 : ℝ) ^ 3 * I_T ^ 2 / (2 : ℝ)) * (2 : ℝ) * (2 : ℝ) := by ring
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num))
      (by norm_num)
  have hexpand : (6 * (2 : ℝ) ^ 2 + (2 : ℝ) / η) * I_T =
      6 * (2 : ℝ) ^ 2 * I_T + ((2 : ℝ) / η) * I_T := by ring
  change _ ≤ _ at hvd; push_cast at hvd
  rw [hbell_eq, hreg_term] at hvd
  linarith only [hsum_le, hvd, hexpand, hdiv_le, hsqrt_le]

private def mkEpiVACRun {Pcal : Fin 2 → Set (Bool → Bool → ℝ)}
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π) (α : ℝ)
    (hα_nn : 0 ≤ α) (π₁ : Bool → Fin 2 → Bool → Bool → ℝ)
    (hπ₀_mem : epiPi0 ∈ Set.pi Set.univ Pcal)
    (hπ₁_mem : ∀ a₀, π₁ a₀ ∈ Set.pi Set.univ Pcal) :
    EpisodicVACRun epiMDP (Measure.dirac false) (linearQClass epiPhi) Pcal hPcal_sub α 2
      ((epiTrajMeas epiPi0).compProd
        (discreteMarkovKernel (fun p : Bool × Bool ↦ epiTrajMeas (π₁ p.1))))
      (witnessFilt (Bool × Bool) (Bool × Bool)) where
  isProb := by
    have : IsProbabilityMeasure (epiTrajMeas epiPi0) :=
      isProbabilityMeasure_epiTrajMeas isEpisodicPolicy_epiPi0
    have : IsMarkovKernel (discreteMarkovKernel (fun p : Bool × Bool ↦ epiTrajMeas (π₁ p.1))) :=
      isMarkovKernel_discreteMarkovKernel _ fun p ↦
        isProbabilityMeasure_epiTrajMeas (hPcal_sub (hπ₁_mem p.1))
    infer_instance
  f
    | 0 => fun _ ↦ epiQ0
    | 1 => fun ω ↦ epiQ1 ω.1.1
    | _ + 2 => fun _ ↦ epiQ0
  π
    | 0 => fun _ ↦ epiPi0
    | 1 => fun ω ↦ π₁ ω.1.1
    | _ + 2 => fun _ ↦ epiPi0
  ξ
    | 0 => fun h ω ↦ epiTraj ω.1 h
    | 1 => fun h ω ↦ epiTraj ω.2 h
    | _ + 2 => fun h ω ↦ epiTraj ω.2 h
  f_mem t ht ω := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact epiQ0_mem
    · exact epiQ1_mem ω.1.1
  π_mem t ht ω := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact hπ₀_mem
    · exact hπ₁_mem ω.1.1
  maximizes t ht ω f' hf' π' hπ' := by
    have hloss_nn : ∀ D, 0 ≤ episodicEmpiricalLoss epiMDP (linearQClass epiPhi) D f' π' :=
      fun D ↦ episodicEmpiricalLoss_nonneg_of_mem D hf' (hPcal_sub hπ')
    have hV_le : proxyVInit 2 (Measure.dirac false) f' π' ≤ 2 :=
      proxyVInit_epi_le_two hf' (hPcal_sub hπ')
    have hRHS_le : ∀ D, episodicVACObjective epiMDP (Measure.dirac false) (linearQClass epiPhi)
        α D f' π' ≤ 2 := fun D ↦ by
      rw [episodicVACObjective_apply]; linarith [mul_nonneg hα_nn (hloss_nn D)]
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · have hloss0 : episodicEmpiricalLoss epiMDP (linearQClass epiPhi) (fun _ ↦ [])
          epiQ0 epiPi0 = 0 := by
        rw [episodicEmpiricalLoss_apply]
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        rw [episodicStageLoss_def]
        have hne : (linearQClass epiPhi h).Nonempty := ⟨epiQ0 h, epiQ0_mem h (Set.mem_univ h)⟩
        have himg : (fun _ : Bool × Bool → ℝ ↦ (0 : ℝ)) '' linearQClass epiPhi h = {0} := by
          ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
          exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ let ⟨g₀, hg₀⟩ := hne; ⟨g₀, hg₀, hy.symm⟩⟩
        simp [himg]
      dsimp only
      simp only [List.ofFn_zero]
      conv_rhs => rw [episodicVACObjective_apply, hloss0, mul_zero, sub_zero,
        proxyVInit_epiQ0 isEpisodicPolicy_epiPi0]
      exact hRHS_le _
    · dsimp only
      simp only [List.ofFn_succ, List.ofFn_zero]
      conv_rhs => rw [episodicVACObjective_apply,
        episodicEmpiricalLoss_epiQ1_eq_zero ω.1 (hPcal_sub (hπ₁_mem ω.1.1)), mul_zero, sub_zero,
        proxyVInit_epiQ1 ω.1.1 (hPcal_sub (hπ₁_mem ω.1.1))]
      exact hRHS_le _
  measurable_ξ t ht h := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · let f₀ : Bool × Bool → (Bool × Bool) × Bool := fun p ↦ epiTraj p h
      exact (Measurable.of_discrete (f := f₀)).comp
        (Measurable.of_comap_le le_rfl (f := Prod.fst))
    · exact @Measurable.of_discrete _ _ Prod.instMeasurableSpace _ _ _
  adapted_visitation t ht h g _ _ := by
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · dsimp only
      exact stronglyMeasurable_const
        (b := ∫ sa, g sa ∂episodicVisitationMeasure epiMDP (Measure.dirac false) epiPi0
          isEpisodicPolicy_epiPi0 h)
    · let F : Bool × Bool → ℝ := fun p ↦ ∫ sa, g sa ∂(episodicVisitationMeasure epiMDP
          (Measure.dirac false) (π₁ p.1) (hPcal_sub (hπ₁_mem p.1)) h)
      exact (Measurable.of_discrete (f := F)).stronglyMeasurable.comp_measurable
        (Measurable.of_comap_le le_rfl (f := Prod.fst))
  condExp_ξ t ht h g _ hg_bdd := by
    let κ := discreteMarkovKernel (fun p : Bool × Bool ↦ epiTrajMeas (π₁ p.1))
    have : IsMarkovKernel κ := isMarkovKernel_discreteMarkovKernel _ fun p ↦
      isProbabilityMeasure_epiTrajMeas (hPcal_sub (hπ₁_mem p.1))
    have : IsProbabilityMeasure (epiTrajMeas epiPi0) :=
      isProbabilityMeasure_epiTrajMeas isEpisodicPolicy_epiPi0
    let μ := (epiTrajMeas epiPi0).compProd κ
    have : IsProbabilityMeasure μ := inferInstance
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · rw [show (witnessFilt (Bool × Bool) (Bool × Bool) 0 :
          MeasurableSpace ((Bool × Bool) × (Bool × Bool))) = ⊥ from rfl, MeasureTheory.condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      change ∫ ω, g (epiTraj ω.1 h) ∂μ = _
      rw [Measure.integral_compProd Integrable.of_finite]
      have hκ_int : (fun p : Bool × Bool ↦ ∫ _ : Bool × Bool, g (epiTraj p h) ∂(κ p)) =
          fun p ↦ g (epiTraj p h) := by ext p; simp
      rw [hκ_int, ← integral_epiVisitationCompProd isEpisodicPolicy_epiPi0 h hg_bdd]
    · have hce := condExp_comap_fst_compProd (epiTrajMeas epiPi0) κ
        (fun ω : (Bool × Bool) × (Bool × Bool) ↦ g (epiTraj ω.2 h))
      filter_upwards [hce] with ω hω
      change μ[fun ω' : (Bool × Bool) × (Bool × Bool) ↦ g (epiTraj ω'.2 h) |
        witnessFilt (Bool × Bool) (Bool × Bool) 1] ω = _
      dsimp only [μ]
      rw [show witnessFilt (Bool × Bool) (Bool × Bool) 1 =
        MeasurableSpace.comap Prod.fst inferInstance from rfl, hω]
      dsimp only [κ, discreteMarkovKernel]
      exact (integral_epiVisitationCompProd (hPcal_sub (hπ₁_mem ω.1.1)) h hg_bdd).symm

end EpisodicWitnessSetup

/-! ### 3. General Function Approximation Joint Witness (`thm:Q_opt_regret_general_fa`) -/

section GeneralFAWitness

/-- **Joint non-vacuity witness for `general_fa_vac_regret_bound`**: on `S = Bool`, `A = Bool`,
`H = 2`, `T = 2`, `ρ = Measure.dirac false`, and `δ = 1 / 2`, there exist a non-degenerate linear
MDP `M`, function class `Qcal`, policy class `Pcal = generalFAPolicyClass Qcal B`, and an
`EpisodicVACRun` at the exact theorem hyperparameters `(B, α)` jointly satisfying all hypotheses of
`general_fa_vac_regret_bound` (and its regret conclusion), with strictly positive TD loss on the
non-empty round-`1` dataset `D₁ = [ξ₀]` and genuinely data-dependent updates `(f₁, π₁)`. -/
theorem exists_general_fa_joint_witness :
    ∃ (M : EpisodicMDP Bool Bool 2) (Qcal : Fin 2 → Set (Bool × Bool → ℝ))
      (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
        (generalFAPolicyClass Qcal ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ))) →
        IsEpisodicPolicy π)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (run : EpisodicVACRun M (Measure.dirac false) Qcal
        (generalFAPolicyClass Qcal ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ)))
        hPcal_sub
        (Real.sqrt (max 1 (gecDimension M (Measure.dirac false) Qcal
            (generalFAPolicyClass Qcal ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ)))
            hPcal_sub 2 (Real.sqrt ((2 : ℝ) / (2 : ℝ)))) /
          ((2 : ℝ) * (2 : ℝ) ^ 3 *
            (Real.log ((qClassSupCoveringMax Qcal
              ⟨1 / ((2 : ℝ) * max 1 ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ))),
                by positivity⟩).toNat : ℝ) +
              Real.log (Real.exp 1 + (2 : ℝ) * (2 : ℝ) / (1 / 2 : ℝ))))))
        2 μ ℱ),
      (∃ sa₁ sa₂, M.r 0 sa₁ ≠ M.r 0 sa₂) ∧ (∃ sa₁ sa₂, M.P 0 sa₁ ≠ M.P 0 sa₂) ∧
      IsGeneralFAQClass M Qcal
        (generalFAPolicyClass Qcal ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ))) ∧
      HasLowGEC M (Measure.dirac false) Qcal
        (generalFAPolicyClass Qcal ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ)))
        hPcal_sub 2 ∧
      HasFiniteSupCovering Qcal ∧
      (∀ ω : Ω, 0 < episodicEmpiricalLoss M Qcal
        (fun h ↦ List.ofFn (fun i : Fin 1 ↦ run.ξ i.1 h ω)) (run.f 0 ω) (run.π 0 ω)) ∧
      (∀ ω : Ω, run.f 1 ω ≠ run.f 0 ω) ∧
      (∃ ω₁ ω₂ : Ω, run.f 1 ω₁ ≠ run.f 1 ω₂ ∧ run.π 1 ω₁ ≠ run.π 1 ω₂) ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω | episodicRegret M (Measure.dirac false) 2
          (fun t ↦ run.π t ω) ≤
        (581 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (2 : ℝ) *
          Real.sqrt ((Real.log ((qClassSupCoveringMax Qcal
              ⟨1 / ((2 : ℝ) * max 1 ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ))),
                by positivity⟩).toNat : ℝ) +
            Real.log (Real.exp 1 + (2 : ℝ) * (2 : ℝ) / (1 / 2 : ℝ))) *
            max 1 (gecDimension M (Measure.dirac false) Qcal
              (generalFAPolicyClass Qcal ((2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ)))
              hPcal_sub 2 (Real.sqrt ((2 : ℝ) / (2 : ℝ)))))} := by
  let B : ℝ := (2 : ℝ) * Real.log (Fintype.card Bool) / (2 : ℝ)
  let hPsub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (generalFAPolicyClass (linearQClass epiPhi) B) →
      IsEpisodicPolicy π := fun _ hπ ↦ isEpisodicPolicy_of_mem_generalFAPolicyClass
    (fun h _ hf ↦ measurable_of_mem_linearQClass (isEpisodicLinearMDP_epiMDP.measurable_φ h) hf) hπ
  let hQ : IsGeneralFAQClass epiMDP (linearQClass epiPhi)
      (generalFAPolicyClass (linearQClass epiPhi) B) :=
    { realizable := isEpisodicLinearMDP_epiMDP.episodicOptQVal_mem_linearQClass
      bellman_complete := fun _ hπ _ hf ↦
        isEpisodicLinearMDP_epiMDP.episodicBellmanOp_mem_linearQClass (hPsub hπ) hf
      measurable_mem := fun h _ hf ↦
        measurable_of_mem_linearQClass (isEpisodicLinearMDP_epiMDP.measurable_φ h) hf
      norm_le := fun _ _ hf sa ↦ abs_le_of_mem_linearQClass hf sa }
  let hgec : HasLowGEC epiMDP (Measure.dirac false) (linearQClass epiPhi)
      (generalFAPolicyClass (linearQClass epiPhi) B) hPsub 2 := epi_hasLowGEC_of_subset hPsub
  let hcov : HasFiniteSupCovering (linearQClass epiPhi) :=
    isEpisodicLinearMDP_epiMDP.hasFiniteSupCovering
  let α : ℝ := Real.sqrt (max 1 (gecDimension epiMDP (Measure.dirac false) (linearQClass epiPhi)
      (generalFAPolicyClass (linearQClass epiPhi) B) hPsub 2 (Real.sqrt ((2 : ℝ) / (2 : ℝ)))) /
    ((2 : ℝ) * (2 : ℝ) ^ 3 *
      (Real.log ((qClassSupCoveringMax (linearQClass epiPhi)
        ⟨1 / ((2 : ℝ) * max 1 B), by positivity⟩).toNat : ℝ) +
        Real.log (Real.exp 1 + (2 : ℝ) * (2 : ℝ) / (1 / 2 : ℝ)))))
  let π₁ : Bool → Fin 2 → Bool → Bool → ℝ := fun a₀ h ↦ boltzmannStagePolicy B (epiQ1 a₀ h)
  have hπ₀_mem : epiPi0 ∈ Set.pi Set.univ (generalFAPolicyClass (linearQClass epiPhi) B) :=
    fun h _ ↦ mem_generalFAPolicyClass_iff.mpr
      ⟨0, zero_mem_linearQClass epiPhi h, (epiPi0_eq_boltzmann_zero B h).symm⟩
  have hπ₁_mem : ∀ a₀, π₁ a₀ ∈ Set.pi Set.univ (generalFAPolicyClass (linearQClass epiPhi) B) :=
    fun a₀ h _ ↦ mem_generalFAPolicyClass_iff.mpr
      ⟨epiQ1 a₀ h, epiQ1_mem a₀ h (Set.mem_univ h), rfl⟩
  let run := mkEpiVACRun hPsub α (Real.sqrt_nonneg _) π₁ hπ₀_mem hπ₁_mem
  refine ⟨epiMDP, linearQClass epiPhi, hPsub, (Bool × Bool) × (Bool × Bool), inferInstance,
    _, witnessFilt (Bool × Bool) (Bool × Bool), run, ?_, ?_, hQ, hgec, hcov, ?_, ?_, ?_, ?_⟩
  · refine ⟨(false, false), (true, false), by norm_num [epiMDP, epiR]⟩
  · refine ⟨(false, false), (true, false), fun h ↦ ?_⟩
    have hP := congrFun (congrArg DFunLike.coe h) {true}
    simp [epiMDP, Kernel.deterministic_apply, epiNext] at hP
  · intro ω
    have hlist : (fun h : Fin 2 ↦ List.ofFn fun i : Fin 1 ↦ run.ξ i.1 h ω) =
        fun h ↦ [epiTraj ω.1 h] := by ext h; simp [run, mkEpiVACRun]
    change 0 < episodicEmpiricalLoss epiMDP (linearQClass epiPhi)
      (fun h ↦ List.ofFn fun i : Fin 1 ↦ run.ξ i.1 h ω) epiQ0 epiPi0
    rw [hlist]; exact epiEmpiricalLoss_epiQ0_pos ω.1
  · intro ω h_eq
    have hv := congrFun (congrFun h_eq 1) (true, false)
    change epiQ1 ω.1.1 1 (true, false) = epiQ0 1 (true, false) at hv
    rw [epiQ1_eval_one_true] at hv; exact absurd hv (by norm_num [epiQ0])
  · refine ⟨((false, false), (false, false)), ((true, false), (false, false)), ?_, ?_⟩
    · intro h_eq
      have hv := congrFun (congrFun h_eq 0) (true, false)
      change epiQ1 false 0 (true, false) = epiQ1 true 0 (true, false) at hv
      have hL : epiQ1 false 0 (true, false) = 0 := by
        simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
      have hR : epiQ1 true 0 (true, false) = 2 := by
        simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
      linarith
    · intro h_eq
      have hv := congrFun (congrFun (congrFun h_eq 0) true) false
      change π₁ false 0 true false = π₁ true 0 true false at hv
      have hB_pos : 0 < B := by
        dsimp only [B]; rw [Fintype.card_bool, Nat.cast_ofNat]
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hpf : π₁ false 0 true false = 1 / (1 + Real.exp (B * 2)) := by
        have heq0 : epiQ1 false 0 (true, false) = 0 := by
          simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
        have heq1 : epiQ1 false 0 (true, true) = 2 := by
          simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
        simp [π₁, boltzmannStagePolicy_apply, Finset.softmax_apply, heq0, heq1]; ring
      have hpt : π₁ true 0 true false = 1 / 2 := by
        have heq0 : epiQ1 true 0 (true, false) = 2 := by
          simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
        have heq1 : epiQ1 true 0 (true, true) = 2 := by
          simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
        simp only [Fin.isValue, boltzmannStagePolicy_apply, Fintype.univ_bool, softmax_apply, heq0,
          mem_singleton, Bool.true_eq_false, not_false_eq_true, sum_insert, heq1, sum_singleton,
          one_div, π₁]
        have hp : 0 < Real.exp (B * 2) := Real.exp_pos _
        field_simp [hp.ne']; ring
      have hlt : 1 < Real.exp (B * 2) := Real.one_lt_exp_iff.mpr (by linarith)
      rw [hpf, hpt] at hv
      have : 1 + Real.exp (B * 2) = 2 := by
        have hpos : 0 < 1 + Real.exp (B * 2) := by positivity
        field_simp [hpos.ne'] at hv; linarith
      linarith
  · exact general_fa_vac_regret_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hQ hgec hcov run

end GeneralFAWitness

/-! ### 4. Episodic Linear MDP Joint Witness (`thm:Q_opt_regret_finite`) -/

section EpisodicLinearWitness

/-- **Joint non-vacuity witness for `episodic_linear_vac_regret_bound`**: on `S = Bool`, `A = Bool`,
`H = 2`, `d = 3`, `T = 2`, `ρ = Measure.dirac false`, and `δ = 1 / 2`, there exist a
non-degenerate `3`-dimensional episodic linear MDP and an `EpisodicVACRun` at the exact
hyperparameters `(B, α)` jointly satisfying `IsEpisodicLinearMDP` and the regret conclusion of
`episodic_linear_vac_regret_bound`, with strictly positive TD loss on `D₁ = [ξ₀]` and
data-dependent updates `(f₁, π₁)`. -/
theorem exists_episodic_linear_vac_joint_witness :
    ∃ (M : EpisodicMDP Bool Bool 2) (φ : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 3))
      (ζ : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (μ_s : Fin 2 → Fin 3 → MeasureTheory.SignedMeasure Bool)
      (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
        (logLinearPolicyClass φ ((2 : ℝ) * Real.log (Fintype.card Bool) / ((3 : ℝ) * (2 : ℝ)))) →
        IsEpisodicPolicy π)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (run : EpisodicVACRun M (Measure.dirac false) (linearQClass φ)
        (logLinearPolicyClass φ ((2 : ℝ) * Real.log (Fintype.card Bool) / ((3 : ℝ) * (2 : ℝ))))
        hPcal_sub
        (Real.sqrt (Real.log (1 + (2 : ℝ) ^ (3 / 2 : ℝ) / (3 : ℝ)) /
          ((2 : ℝ) ^ 2 * (2 : ℝ) *
            Real.log (Real.exp 1 + Real.log (Fintype.card Bool) * (2 : ℝ) / (1 / 2 : ℝ)))))
        2 μ ℱ),
      (∃ sa₁ sa₂, M.r 0 sa₁ ≠ M.r 0 sa₂) ∧ (∃ sa₁ sa₂, M.P 0 sa₁ ≠ M.P 0 sa₂) ∧
      IsEpisodicLinearMDP M 3 φ ζ μ_s ∧
      (∀ ω : Ω, 0 < episodicEmpiricalLoss M (linearQClass φ)
        (fun h ↦ List.ofFn (fun i : Fin 1 ↦ run.ξ i.1 h ω)) (run.f 0 ω) (run.π 0 ω)) ∧
      (∀ ω : Ω, run.f 1 ω ≠ run.f 0 ω) ∧
      (∃ ω₁ ω₂ : Ω, run.f 1 ω₁ ≠ run.f 1 ω₂ ∧ run.π 1 ω₁ ≠ run.π 1 ω₂) ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω | episodicRegret M (Measure.dirac false) 2
          (fun t ↦ run.π t ω) ≤
        (2130 : ℝ) * (3 : ℝ) * (2 : ℝ) ^ 2 * Real.sqrt (2 : ℝ) *
          Real.sqrt (Real.log (Real.exp 1 + Real.log (Fintype.card Bool) * (2 : ℝ) / (1 / 2 : ℝ)) *
            Real.log (1 + (2 : ℝ) ^ (3 / 2 : ℝ) / (3 : ℝ)))} := by
  let B : ℝ := (2 : ℝ) * Real.log (Fintype.card Bool) / ((3 : ℝ) * (2 : ℝ))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [Fintype.card_bool, Nat.cast_ofNat]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let hPsub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass epiPhi B) → IsEpisodicPolicy π :=
    fun _ hπ ↦
      isEpisodicPolicy_of_mem_logLinearPolicyClass isEpisodicLinearMDP_epiMDP.measurable_φ hπ
  let α : ℝ := Real.sqrt (Real.log (1 + (2 : ℝ) ^ (3 / 2 : ℝ) / (3 : ℝ)) /
    ((2 : ℝ) ^ 2 * (2 : ℝ) *
      Real.log (Real.exp 1 + Real.log (Fintype.card Bool) * (2 : ℝ) / (1 / 2 : ℝ))))
  let c : ℝ := Real.log 2 / 2
  have hc_pos : 0 < c := half_pos (Real.log_pos (by norm_num))
  let w₁ : Bool → EuclideanSpace ℝ (Fin 3) :=
    fun a₀ ↦ if a₀ then WithLp.toLp 2 ![0, c, 0] else WithLp.toLp 2 ![c, 0, 0]
  have hw₁_mem : ∀ a₀, w₁ a₀ ∈ logLinearParamSet 3 2 B := fun a₀ ↦ by
    rw [mem_logLinearParamSet_iff]
    have hnsq : ‖w₁ a₀‖ ^ 2 = c ^ 2 := by
      cases a₀ <;>
        · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [w₁]
    have hR : B * (2 : ℕ) * Real.sqrt (3 : ℕ) = 2 * Real.log 2 / Real.sqrt 3 := by
      dsimp only [B]; rw [Fintype.card_bool]; push_cast
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [eq_div_iff hsq3]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have hR_sq : (B * (2 : ℕ) * Real.sqrt (3 : ℕ)) ^ 2 = 4 / 3 * (Real.log 2) ^ 2 := by
      rw [hR, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hc_sq : c ^ 2 = 1 / 4 * (Real.log 2) ^ 2 := by dsimp only [c]; ring
    have hsq_le : ‖w₁ a₀‖ ^ 2 ≤ (B * (2 : ℕ) * Real.sqrt (3 : ℕ)) ^ 2 := by
      rw [hnsq, hc_sq, hR_sq]; nlinarith [sq_nonneg (Real.log 2)]
    exact norm_le_of_sq_le _ (by positivity) hsq_le
  let π₁ : Bool → Fin 2 → Bool → Bool → ℝ :=
    fun a₀ h ↦ logLinearStagePolicy (epiPhi h) (w₁ a₀)
  have hπ₀_mem : epiPi0 ∈ Set.pi Set.univ (logLinearPolicyClass epiPhi B) :=
    fun _ _ ↦ mem_logLinearPolicyClass_iff.mpr ⟨0, zero_mem_logLinearParamSet hB_nn, rfl⟩
  have hπ₁_mem : ∀ a₀, π₁ a₀ ∈ Set.pi Set.univ (logLinearPolicyClass epiPhi B) :=
    fun a₀ _ _ ↦ mem_logLinearPolicyClass_iff.mpr ⟨w₁ a₀, hw₁_mem a₀, rfl⟩
  let run := mkEpiVACRun hPsub α (Real.sqrt_nonneg _) π₁ hπ₀_mem hπ₁_mem
  refine ⟨epiMDP, epiPhi, epiZeta, epiMu, hPsub, (Bool × Bool) × (Bool × Bool), inferInstance,
    _, witnessFilt (Bool × Bool) (Bool × Bool), run, ?_, ?_, isEpisodicLinearMDP_epiMDP,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨(false, false), (true, false), by norm_num [epiMDP, epiR]⟩
  · refine ⟨(false, false), (true, false), fun h ↦ ?_⟩
    have hP := congrFun (congrArg DFunLike.coe h) {true}
    simp [epiMDP, Kernel.deterministic_apply, epiNext] at hP
  · intro ω
    have hlist : (fun h : Fin 2 ↦ List.ofFn fun i : Fin 1 ↦ run.ξ i.1 h ω) =
        fun h ↦ [epiTraj ω.1 h] := by ext h; simp [run, mkEpiVACRun]
    change 0 < episodicEmpiricalLoss epiMDP (linearQClass epiPhi)
      (fun h ↦ List.ofFn fun i : Fin 1 ↦ run.ξ i.1 h ω) epiQ0 epiPi0
    rw [hlist]; exact epiEmpiricalLoss_epiQ0_pos ω.1
  · intro ω h_eq
    have hv := congrFun (congrFun h_eq 1) (true, false)
    change epiQ1 ω.1.1 1 (true, false) = epiQ0 1 (true, false) at hv
    rw [epiQ1_eval_one_true] at hv; exact absurd hv (by norm_num [epiQ0])
  · refine ⟨((false, false), (false, false)), ((true, false), (false, false)), ?_, ?_⟩
    · intro h_eq
      have hv := congrFun (congrFun h_eq 0) (true, false)
      change epiQ1 false 0 (true, false) = epiQ1 true 0 (true, false) at hv
      have hL : epiQ1 false 0 (true, false) = 0 := by
        simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
      have hR : epiQ1 true 0 (true, false) = 2 := by
        simp [epiQ1, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, epiPhi]
      linarith
    · intro h_eq
      have hv := congrFun (congrFun (congrFun h_eq 0) false) false
      change π₁ false 0 false false = π₁ true 0 false false at hv
      have hin_ff0 : inner ℝ (epiPhi 0 (false, false)) (w₁ false) = c := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi, w₁]
      have hin_ft0 : inner ℝ (epiPhi 0 (false, true)) (w₁ false) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi, w₁]
      have hin_ff1 : inner ℝ (epiPhi 0 (false, false)) (w₁ true) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi, w₁]
      have hin_ft1 : inner ℝ (epiPhi 0 (false, true)) (w₁ true) = c := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [epiPhi, w₁]
      have hpf : π₁ false 0 false false = Real.exp c / (Real.exp c + 1) := by
        simp only [π₁, logLinearStagePolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
          hin_ff0, hin_ft0, Real.exp_zero]; ring
      have hpt : π₁ true 0 false false = 1 / (Real.exp c + 1) := by
        simp only [π₁, logLinearStagePolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
          hin_ff1, hin_ft1, Real.exp_zero]
      rw [hpf, hpt] at hv
      have hden : 0 < Real.exp c + 1 := by positivity
      have hec : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc_pos
      have : Real.exp c = 1 := by field_simp [hden.ne'] at hv; exact hv
      linarith
  · exact episodic_linear_vac_regret_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) isEpisodicLinearMDP_epiMDP run

end EpisodicLinearWitness

/-! ### 5. Infinite-Horizon Linear MDP Joint Witness (`thm:Q_opt_regret_infinite`) -/

section DiscountedLinearWitness

private def discMDP : DiscountedMDP Bool Bool where
  P := ProbabilityTheory.Kernel.deterministic (epiNext 0) Measurable.of_discrete
  isMarkov := inferInstance
  r := epiR 0
  measurable_r := Measurable.of_discrete
  r_nonneg sa := by rcases sa with ⟨_ | _, _ | _⟩ <;> norm_num [epiR]
  r_le_one sa := by rcases sa with ⟨_ | _, _ | _⟩ <;> norm_num [epiR]
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

private def discPhi : Bool × Bool → EuclideanSpace ℝ (Fin 3) := epiPhi 0
private def discZeta : EuclideanSpace ℝ (Fin 3) := epiZeta 0
private def discMu : Fin 3 → MeasureTheory.SignedMeasure Bool := epiMu 0

private lemma isDiscountedLinearMDP_discMDP :
    IsDiscountedLinearMDP discMDP 3 discPhi discZeta discMu where
  measurable_φ := Measurable.of_discrete
  norm_φ_le := isEpisodicLinearMDP_epiMDP.norm_φ_le 0
  norm_ζ_le := isEpisodicLinearMDP_epiMDP.norm_ζ_le 0
  norm_μ_le := by
    rw [discountedSignedMeasureTVNorm_apply, discMu]
    simpa [signedMeasureTVNorm_apply] using isEpisodicLinearMDP_epiMDP.norm_μ_le 0
  r_linear := isEpisodicLinearMDP_epiMDP.r_linear 0
  P_linear := isEpisodicLinearMDP_epiMDP.P_linear 0

private def discQ0 : Bool × Bool → ℝ := discountedLinearQFunc discPhi (WithLp.toLp 2 ![2, 2, 0])

private def discQ1 (sa₀ : Bool × Bool) : Bool × Bool → ℝ :=
  discountedLinearQFunc discPhi
    (WithLp.toLp 2 (if sa₀ = (true, false) then ![2, 2, 1] else ![2, 2, 2]))

private lemma discQ0_mem : discQ0 ∈ discountedLinearQClass discMDP discPhi := by
  rw [mem_discountedLinearQClass_iff]
  refine ⟨WithLp.toLp 2 ![2, 2, 0], mem_discountedLinearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩,
    rfl⟩
  · refine norm_le_of_sq_le _ (div_nonneg (Real.sqrt_nonneg _) discMDP.one_sub_γ_pos.le) ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, div_pow, Real.sq_sqrt (Nat.cast_nonneg 3)]
    norm_num [discMDP]
  · cases s <;> cases a <;>
      · rw [discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]
        norm_num [discMDP, discPhi, epiPhi]

private lemma discQ1_mem (sa₀ : Bool × Bool) :
    discQ1 sa₀ ∈ discountedLinearQClass discMDP discPhi := by
  rw [mem_discountedLinearQClass_iff]
  refine ⟨WithLp.toLp 2 (if sa₀ = (true, false) then ![2, 2, 1] else ![2, 2, 2]),
    mem_discountedLinearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩, rfl⟩
  · refine norm_le_of_sq_le _ (div_nonneg (Real.sqrt_nonneg _) discMDP.one_sub_γ_pos.le) ?_
    split_ifs <;>
      · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, div_pow, Real.sq_sqrt (Nat.cast_nonneg 3)]
        norm_num [discMDP]
  · split_ifs <;> cases s <;> cases a <;>
      · rw [discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]
        norm_num [discMDP, discPhi, epiPhi]

private lemma discQ0_eval (sa : Bool × Bool) :
    discQ0 sa = if sa = (true, false) then 0 else 2 := by
  rcases sa with ⟨_ | _, _ | _⟩ <;>
    · simp [discQ0, discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, discPhi,
        epiPhi]

private lemma discQ1_eval (sa₀ sa : Bool × Bool) :
    discQ1 sa₀ sa = if sa = (true, false) then (if sa₀ = (true, false) then 1 else 2) else 2 := by
  rcases sa with ⟨_ | _, _ | _⟩ <;> by_cases h : sa₀ = (true, false) <;>
    · simp [discQ1, h, discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, discPhi,
        epiPhi]

private lemma discountedProxyVInit_disc_le_two {f' : Bool × Bool → ℝ}
    (hf' : f' ∈ discountedLinearQClass discMDP discPhi) {π' : Bool → Bool → ℝ}
    (hπ' : IsStationaryPolicy π') :
    discountedProxyVInit (Measure.dirac false) f' π' ≤ 2 := by
  rw [discountedProxyVInit_apply, integral_dirac]
  calc ∑ a : Bool, π' false a * f' (false, a)
      ≤ ∑ a : Bool, π' false a * 2 := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (by
          have h := (abs_le.mp (abs_le_of_mem_discountedLinearQClass hf' (false, a))).2
          have hγ : (1 : ℝ) / (1 - discMDP.γ) = 2 := by norm_num [discMDP]
          linarith) (hπ'.nonneg false a)
    _ = 2 := by rw [← Finset.sum_mul, hπ'.sum_eq_one false, one_mul]

private lemma discountedProxyVInit_discQ0 {π : Bool → Bool → ℝ} (hπ : IsStationaryPolicy π) :
    discountedProxyVInit (Measure.dirac false) discQ0 π = 2 := by
  rw [discountedProxyVInit_apply, integral_dirac, Fintype.sum_bool, discQ0_eval, discQ0_eval]
  simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte]
  have hsum := hπ.sum_eq_one false
  rw [Fintype.sum_bool] at hsum; linarith

private lemma discountedProxyVInit_discQ1 (sa₀ : Bool × Bool) {π : Bool → Bool → ℝ}
    (hπ : IsStationaryPolicy π) :
    discountedProxyVInit (Measure.dirac false) (discQ1 sa₀) π = 2 := by
  rw [discountedProxyVInit_apply, integral_dirac, Fintype.sum_bool, discQ1_eval, discQ1_eval]
  simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte]
  have hsum := hπ.sum_eq_one false
  rw [Fintype.sum_bool] at hsum; linarith

private lemma bddBelow_discS (D : List ((Bool × Bool) × Bool)) (f : Bool × Bool → ℝ)
    {π : Bool → Bool → ℝ} (hπ : IsStationaryPolicy π) :
    BddBelow ((fun g ↦ discountedEmpiricalTDLoss discMDP D f g π) ''
      discountedLinearQClass discMDP discPhi) := ⟨0, by
  rintro _ ⟨g, _, rfl⟩; dsimp only; rw [discountedEmpiricalTDLoss_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨ξ, _, rfl⟩
    rw [discountedExpectedSqTD_apply]
    exact Finset.sum_nonneg fun a' _ ↦ mul_nonneg (hπ.nonneg ξ.2 a') (sq_nonneg _)⟩

private lemma discountedEmpiricalLoss_nonneg_of_mem (D : List ((Bool × Bool) × Bool))
    {f' : Bool × Bool → ℝ} (hf' : f' ∈ discountedLinearQClass discMDP discPhi)
    {π' : Bool → Bool → ℝ} (hπ' : IsStationaryPolicy π') :
    0 ≤ discountedEmpiricalLoss discMDP (discountedLinearQClass discMDP discPhi) D f' π' := by
  rw [discountedEmpiricalLoss_def, sub_nonneg]
  exact csInf_le (bddBelow_discS D f' hπ') ⟨f', hf', rfl⟩

private lemma discountedEmpiricalLoss_discQ1_eq_zero (sa₀ : Bool × Bool)
    {π' : Bool → Bool → ℝ} (hπ' : IsStationaryPolicy π') :
    discountedEmpiricalLoss discMDP (discountedLinearQClass discMDP discPhi)
      [(sa₀, epiNext 0 sa₀)] (discQ1 sa₀) π' = 0 := by
  rw [discountedEmpiricalLoss_def]
  have hzero : discountedEmpiricalTDLoss discMDP [(sa₀, epiNext 0 sa₀)]
      (discQ1 sa₀) (discQ1 sa₀) π' = 0 := by
    rw [discountedEmpiricalTDLoss_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, discountedExpectedSqTD_apply]
    refine Finset.sum_eq_zero fun a' _ ↦ ?_
    rcases sa₀ with ⟨_ | _, _ | _⟩ <;> cases a' <;>
      · simp only [discMDP, epiR, epiNext, discountedTDResidual_apply, discQ1_eval]; norm_num
  let S_fn : (Bool × Bool → ℝ) → ℝ := fun g ↦
    discountedEmpiricalTDLoss discMDP [(sa₀, epiNext 0 sa₀)] (discQ1 sa₀) g π'
  have hbdd := bddBelow_discS [(sa₀, epiNext 0 sa₀)] (discQ1 sa₀) hπ'
  have hinf0 : sInf (S_fn '' discountedLinearQClass discMDP discPhi) = 0 := le_antisymm
    (hzero ▸ csInf_le hbdd ⟨discQ1 sa₀, discQ1_mem sa₀, rfl⟩)
    (le_csInf ⟨0, discQ1 sa₀, discQ1_mem sa₀, hzero⟩ fun _ ⟨_, _, hy⟩ ↦ by
      rw [← hy]; dsimp only [S_fn]; rw [discountedEmpiricalTDLoss_def]
      exact List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨ξ, _, rfl⟩
        rw [discountedExpectedSqTD_apply]
        exact Finset.sum_nonneg fun a' _ ↦ mul_nonneg (hπ'.nonneg ξ.2 a') (sq_nonneg _))
  change discountedEmpiricalTDLoss discMDP [(sa₀, epiNext 0 sa₀)] (discQ1 sa₀) (discQ1 sa₀) π' -
    sInf (S_fn '' discountedLinearQClass discMDP discPhi) = 0
  rw [hzero, hinf0, sub_zero]

private def discPi0 : Bool → Bool → ℝ := discountedLogLinearPolicy discPhi 0

private lemma isStationaryPolicy_discPi0 : IsStationaryPolicy discPi0 :=
  isStationaryPolicy_discountedLogLinearPolicy isDiscountedLinearMDP_discMDP.measurable_φ 0

private lemma discPi0_eval (s a : Bool) : discPi0 s a = 1 / 2 := by
  simp only [discPi0, discountedLogLinearPolicy_apply, Finset.softmax_apply, inner_zero_right,
    Real.exp_zero, Fintype.sum_bool]; norm_num

private lemma discountedEmpiricalLoss_discQ0_pos (sa₀ : Bool × Bool) :
    0 < discountedEmpiricalLoss discMDP (discountedLinearQClass discMDP discPhi)
      [(sa₀, epiNext 0 sa₀)] discQ0 discPi0 := by
  rw [discountedEmpiricalLoss_def]
  let S_fn : (Bool × Bool → ℝ) → ℝ := fun g ↦
    discountedEmpiricalTDLoss discMDP [(sa₀, epiNext 0 sa₀)] discQ0 g discPi0
  have hbdd := bddBelow_discS [(sa₀, epiNext 0 sa₀)] discQ0 isStationaryPolicy_discPi0
  by_cases htf : sa₀ = (true, false)
  · subst htf
    have hlhs : discountedEmpiricalTDLoss discMDP [((true, false), epiNext 0 (true, false))]
        discQ0 discQ0 discPi0 = 1 := by
      simp [discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
        discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval]
    let g_wit : Bool × Bool → ℝ := discountedLinearQFunc discPhi (WithLp.toLp 2 ![0, 0, 1])
    have hg_mem : g_wit ∈ discountedLinearQClass discMDP discPhi := by
      rw [mem_discountedLinearQClass_iff]
      refine ⟨WithLp.toLp 2 ![0, 0, 1], mem_discountedLinearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩,
        rfl⟩
      · refine norm_le_of_sq_le _ (div_nonneg (Real.sqrt_nonneg _) discMDP.one_sub_γ_pos.le) ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, div_pow, Real.sq_sqrt (Nat.cast_nonneg 3)]
        norm_num [discMDP]
      · cases s <;> cases a <;>
          · rw [discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]
            norm_num [discMDP, discPhi, epiPhi]
    have hg_val : S_fn g_wit = 0 := by
      have hgw : g_wit (true, false) = 1 := by
        rw [show g_wit = discountedLinearQFunc discPhi (WithLp.toLp 2 ![0, 0, 1]) from rfl,
          discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]
        simp [discPhi, epiPhi]
      simp [S_fn, discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
        discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval, hgw]
    have hinf_le := csInf_le hbdd ⟨g_wit, hg_mem, hg_val⟩
    change _ - sInf (S_fn '' discountedLinearQClass discMDP discPhi) > 0; linarith
  · have hlhs : discountedEmpiricalTDLoss discMDP [(sa₀, epiNext 0 sa₀)]
        discQ0 discQ0 discPi0 = 1 / 2 := by
      rcases sa₀ with ⟨_ | _, _ | _⟩
      · simp [discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
          discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval]; norm_num
      · simp [discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
          discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval]; norm_num
      · exact absurd rfl htf
      · simp [discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
          discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval]; norm_num
    let g_wit : Bool × Bool → ℝ :=
      discountedLinearQFunc discPhi (WithLp.toLp 2 ![3 / 2, 3 / 2, 0])
    have hg_mem : g_wit ∈ discountedLinearQClass discMDP discPhi := by
      rw [mem_discountedLinearQClass_iff]
      refine ⟨WithLp.toLp 2 ![3 / 2, 3 / 2, 0],
        mem_discountedLinearQParamSet_iff.mpr ⟨?_, fun ⟨s, a⟩ ↦ ?_⟩, rfl⟩
      · refine norm_le_of_sq_le _ (div_nonneg (Real.sqrt_nonneg _) discMDP.one_sub_γ_pos.le) ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, div_pow, Real.sq_sqrt (Nat.cast_nonneg 3)]
        norm_num [discMDP]
      · cases s <;> cases a <;>
          · rw [discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three]
            simp [discPhi, epiPhi]; norm_num [discMDP]
    have hg_val : S_fn g_wit = 1 / 4 := by
      have hgw : g_wit sa₀ = 3 / 2 := by
        rcases sa₀ with ⟨_ | _, _ | _⟩
        · simp [g_wit, discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, discPhi,
            epiPhi]
        · simp [g_wit, discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, discPhi,
            epiPhi]
        · exact absurd rfl htf
        · simp [g_wit, discountedLinearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_three, discPhi,
            epiPhi]
      rcases sa₀ with ⟨_ | _, _ | _⟩
      · simp [S_fn, discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
          discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval, hgw]
        norm_num
      · simp [S_fn, discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
          discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval, hgw]
        norm_num
      · exact absurd rfl htf
      · simp [S_fn, discountedEmpiricalTDLoss_def, discountedExpectedSqTD_apply,
          discPi0_eval, discountedTDResidual_apply, discMDP, epiR, epiNext, discQ0_eval, hgw]
        norm_num
    have hinf_le := csInf_le hbdd ⟨g_wit, hg_mem, hg_val⟩
    change _ - sInf (S_fn '' discountedLinearQClass discMDP discPhi) > 0; linarith

/-- **Joint non-vacuity witness for `discounted_linear_vac_regret_bound`**: on `S = Bool`,
`A = Bool`, `d = 3`, `T = 2`, `γ = 1 / 2`, `ρ = Measure.dirac false`, and `δ = 1 / 2`, there
exist a non-degenerate `3`-dimensional discounted linear MDP and a `DiscountedVACRun` at the
exact hyperparameters `(B, α)` jointly satisfying `IsDiscountedLinearMDP` and the regret
conclusion of `discounted_linear_vac_regret_bound`, with strictly positive TD loss on `D₁ = [ξ₀]`
and data-dependent updates `(f₁, π₁)`. -/
theorem exists_discounted_linear_vac_joint_witness :
    ∃ (M : DiscountedMDP Bool Bool) (φ : Bool × Bool → EuclideanSpace ℝ (Fin 3))
      (ζ : EuclideanSpace ℝ (Fin 3)) (μ_vec : Fin 3 → MeasureTheory.SignedMeasure Bool)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (run : DiscountedVACRun M (Measure.dirac false) (discountedLinearQClass M φ)
        (discountedLogLinearPolicyClass M φ
          ((2 : ℝ) * Real.log (Fintype.card Bool) * (1 - M.γ) / (3 : ℝ)))
        (discountedLogLinearPolicyClass_subset_stationaryPolicySpace M
          (Measurable.of_discrete : Measurable φ)
          ((2 : ℝ) * Real.log (Fintype.card Bool) * (1 - M.γ) / (3 : ℝ)))
        (Real.sqrt (((1 - M.γ) ^ 2 *
          Real.log (1 + (2 : ℝ) ^ (3 / 2 : ℝ) / ((3 : ℝ) * (1 - M.γ) ^ 2))) /
          ((2 : ℝ) * Real.log (Real.exp 1 + Real.log (Fintype.card Bool) * (2 : ℝ) / (1 / 2 : ℝ)))))
        2 μ ℱ),
      M.γ = 1 / 2 ∧
      (∃ sa₁ sa₂, M.r sa₁ ≠ M.r sa₂) ∧ (∃ sa₁ sa₂, M.P sa₁ ≠ M.P sa₂) ∧
      IsDiscountedLinearMDP M 3 φ ζ μ_vec ∧
      (∀ ω : Ω, 0 < discountedEmpiricalLoss M (discountedLinearQClass M φ)
        (List.ofFn (fun i : Fin 1 ↦ run.ξ i.1 ω)) (run.f 0 ω) (run.π 0 ω)) ∧
      (∀ ω : Ω, run.f 1 ω ≠ run.f 0 ω) ∧
      (∃ ω₁ ω₂ : Ω, run.f 1 ω₁ ≠ run.f 1 ω₂ ∧ run.π 1 ω₁ ≠ run.π 1 ω₂) ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω | discountedRegret M (Measure.dirac false) 2
          (fun t ↦ run.π t ω) ≤
        (2709 : ℝ) * (3 : ℝ) * Real.sqrt (2 : ℝ) / (1 - M.γ) ^ 2 *
          Real.sqrt (Real.log (Real.exp 1 + Real.log (Fintype.card Bool) * (2 : ℝ) / (1 / 2 : ℝ)) *
            Real.log (1 + (2 : ℝ) ^ (3 / 2 : ℝ) / ((3 : ℝ) * (1 - M.γ) ^ 2)))} := by
  let B : ℝ := (2 : ℝ) * Real.log (Fintype.card Bool) * (1 - discMDP.γ) / (3 : ℝ)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]; rw [Fintype.card_bool, Nat.cast_ofNat]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1m : 0 ≤ 1 - discMDP.γ := discMDP.one_sub_γ_pos.le
    positivity
  let α : ℝ := Real.sqrt (((1 - discMDP.γ) ^ 2 *
    Real.log (1 + (2 : ℝ) ^ (3 / 2 : ℝ) / ((3 : ℝ) * (1 - discMDP.γ) ^ 2))) /
    ((2 : ℝ) * Real.log (Real.exp 1 + Real.log (Fintype.card Bool) * (2 : ℝ) / (1 / 2 : ℝ))))
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  let c : ℝ := Real.log 2 / 4
  have hc_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let w₁ : Bool × Bool → EuclideanSpace ℝ (Fin 3) :=
    fun sa₀ ↦ if sa₀.1 then WithLp.toLp 2 ![0, c, 0] else WithLp.toLp 2 ![c, 0, 0]
  have hw₁_mem : ∀ sa₀, w₁ sa₀ ∈ discountedLogLinearParamSet discMDP 3 B := fun sa₀ ↦ by
    rw [mem_discountedLogLinearParamSet_iff]
    have hnsq : ‖w₁ sa₀‖ ^ 2 = c ^ 2 := by
      rcases sa₀ with ⟨_ | _, _⟩ <;>
        · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [w₁]
    have hR : B * Real.sqrt (3 : ℕ) / (1 - discMDP.γ) = 2 * Real.log 2 / Real.sqrt 3 := by
      dsimp only [B]; rw [Fintype.card_bool]; push_cast
      have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [eq_div_iff hsq3]; field_simp [discMDP.one_sub_γ_ne_zero]
      rw [Real.sq_sqrt (by norm_num)]
    have hR_sq : (B * Real.sqrt (3 : ℕ) / (1 - discMDP.γ)) ^ 2 = 4 / 3 * (Real.log 2) ^ 2 := by
      rw [hR, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    have hc_sq : c ^ 2 = 1 / 16 * (Real.log 2) ^ 2 := by dsimp only [c]; ring
    have hsq_le : ‖w₁ sa₀‖ ^ 2 ≤ (B * Real.sqrt (3 : ℕ) / (1 - discMDP.γ)) ^ 2 := by
      rw [hnsq, hc_sq, hR_sq]; nlinarith [sq_nonneg (Real.log 2)]
    exact norm_le_of_sq_le _
      (div_nonneg (mul_nonneg hB_nn (Real.sqrt_nonneg (3 : ℕ))) discMDP.one_sub_γ_pos.le) hsq_le
  let π₁ : Bool × Bool → Bool → Bool → ℝ := fun sa₀ ↦ discountedLogLinearPolicy discPhi (w₁ sa₀)
  have hπ₁_mem : ∀ sa₀, π₁ sa₀ ∈ discountedLogLinearPolicyClass discMDP discPhi B :=
    fun sa₀ ↦ mem_discountedLogLinearPolicyClass_iff.mpr ⟨w₁ sa₀, hw₁_mem sa₀, rfl⟩
  have hπ₁_stat : ∀ sa₀, IsStationaryPolicy (π₁ sa₀) := fun sa₀ ↦
    discountedLogLinearPolicyClass_subset_stationaryPolicySpace discMDP
      isDiscountedLinearMDP_discMDP.measurable_φ B (hπ₁_mem sa₀)
  let ν₀ := discountedVisitationMeasure discMDP (Measure.dirac false) discPi0
    isStationaryPolicy_discPi0
  let κ := discreteMarkovKernel (fun sa₀ : Bool × Bool ↦
      discountedVisitationMeasure discMDP (Measure.dirac false) (π₁ sa₀) (hπ₁_stat sa₀))
  have : IsMarkovKernel κ := isMarkovKernel_discreteMarkovKernel _ fun sa₀ ↦
    instIsProbabilityMeasureDiscountedVisitationMeasure discMDP (Measure.dirac false)
      (π₁ sa₀) (hπ₁_stat sa₀)
  let μ := ν₀.compProd κ
  have : IsProbabilityMeasure ν₀ :=
    instIsProbabilityMeasureDiscountedVisitationMeasure discMDP (Measure.dirac false) discPi0
      isStationaryPolicy_discPi0
  have : IsProbabilityMeasure μ := inferInstance
  let run : DiscountedVACRun discMDP (Measure.dirac false)
      (discountedLinearQClass discMDP discPhi)
      (discountedLogLinearPolicyClass discMDP discPhi B)
      (discountedLogLinearPolicyClass_subset_stationaryPolicySpace discMDP
        isDiscountedLinearMDP_discMDP.measurable_φ B) α 2 μ
      (witnessFilt (Bool × Bool) (Bool × Bool)) :=
    { isProb := inferInstance
      f := fun t ω ↦ match t with | 0 => discQ0 | 1 => discQ1 ω.1 | _ + 2 => discQ0
      π := fun t ω ↦ match t with | 0 => discPi0 | 1 => π₁ ω.1 | _ + 2 => discPi0
      ξ := fun t ω ↦ match t with | 0 => (ω.1, epiNext 0 ω.1) | _ + 1 => (ω.2, epiNext 0 ω.2)
      f_mem := fun t ht ω ↦ by
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact discQ0_mem
        · exact discQ1_mem ω.1
      π_mem := fun t ht ω ↦ by
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact mem_discountedLogLinearPolicyClass_iff.mpr
            ⟨0, zero_mem_discountedLogLinearParamSet discMDP 3 hB_nn, rfl⟩
        · exact hπ₁_mem ω.1
      maximizes := fun t ht ω f' hf' π' hπ' ↦ by
        have hπ'_stat := discountedLogLinearPolicyClass_subset_stationaryPolicySpace discMDP
          isDiscountedLinearMDP_discMDP.measurable_φ B hπ'
        have hV_le := discountedProxyVInit_disc_le_two hf' hπ'_stat
        have hloss_nn : ∀ D, 0 ≤ discountedEmpiricalLoss discMDP
            (discountedLinearQClass discMDP discPhi) D f' π' :=
          fun D ↦ discountedEmpiricalLoss_nonneg_of_mem D hf' hπ'_stat
        have hRHS : ∀ D, discountedVACObjective discMDP (Measure.dirac false)
            (discountedLinearQClass discMDP discPhi) α D f' π' ≤ 1 := fun D ↦ by
          rw [discountedVACObjective_apply]
          have h1m : 1 - discMDP.γ = 1 / 2 := by norm_num [discMDP]
          nlinarith [mul_nonneg hα_nn (hloss_nn D)]
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · have hloss0 : discountedEmpiricalLoss discMDP (discountedLinearQClass discMDP discPhi)
              [] discQ0 discPi0 = 0 := by
            rw [discountedEmpiricalLoss_def, discountedEmpiricalTDLoss_nil]
            have himg : (fun g ↦ discountedEmpiricalTDLoss discMDP [] discQ0 g discPi0) ''
                discountedLinearQClass discMDP discPhi = {0} := by
              ext y; simp only [Set.mem_image, discountedEmpiricalTDLoss_nil, Set.mem_singleton_iff]
              exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨discQ0, discQ0_mem, hy.symm⟩⟩
            rw [himg, csInf_singleton, sub_self]
          dsimp only
          simp only [List.ofFn_zero]
          conv_rhs => rw [discountedVACObjective_apply, hloss0, mul_zero, sub_zero,
            discountedProxyVInit_discQ0 isStationaryPolicy_discPi0]
          have h1m : 1 - discMDP.γ = 1 / 2 := by norm_num [discMDP]
          linarith [hRHS []]
        · dsimp only
          simp only [List.ofFn_succ, List.ofFn_zero]
          conv_rhs => rw [discountedVACObjective_apply,
            discountedEmpiricalLoss_discQ1_eq_zero ω.1 (hπ₁_stat ω.1), mul_zero, sub_zero,
            discountedProxyVInit_discQ1 ω.1 (hπ₁_stat ω.1)]
          have h1m : 1 - discMDP.γ = 1 / 2 := by norm_num [discMDP]
          linarith [hRHS [(ω.1, epiNext 0 ω.1)]]
      measurable_ξ := fun t ht ↦ by
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact (Measurable.of_discrete (f := fun sa : Bool × Bool ↦ (sa, epiNext 0 sa))).comp
            (Measurable.of_comap_le le_rfl (f := Prod.fst))
        · exact @Measurable.of_discrete _ _ Prod.instMeasurableSpace _ _ _
      adapted_visitation := fun t ht g _ _ ↦ by
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · dsimp only
          exact stronglyMeasurable_const
            (b := ∫ sa, g sa ∂discountedVisitationMeasure discMDP (Measure.dirac false) discPi0
              isStationaryPolicy_discPi0)
        · let F : Bool × Bool → ℝ := fun sa₀ ↦
            ∫ sa, g sa ∂(discountedVisitationMeasure discMDP (Measure.dirac false) (π₁ sa₀)
              (hπ₁_stat sa₀))
          exact (Measurable.of_discrete (f := F)).stronglyMeasurable.comp_measurable
            (Measurable.of_comap_le le_rfl (f := Prod.fst))
      condExp_ξ := fun t ht g _ hg_bdd ↦ by
        have hcomp_eval : ∀ (π : Bool → Bool → ℝ) (hπ : IsStationaryPolicy π),
            ∫ x, g x ∂(samplerOutputMeasure discMDP (Measure.dirac false) π hπ) =
              ∫ sa, g (sa, epiNext 0 sa)
                ∂(discountedVisitationMeasure discMDP (Measure.dirac false) π hπ) := fun π hπ ↦ by
          obtain ⟨C, hC⟩ := hg_bdd
          rw [samplerOutputMeasure_eq_compProd, Measure.integral_compProd
            (integrable_of_meas_bdd_witness _ Measurable.of_discrete hC)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ ?_)
          change ∫ s', g (sa, s') ∂(Kernel.deterministic (epiNext 0) Measurable.of_discrete sa) = _
          rw [Kernel.deterministic_apply, integral_dirac]
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
        · rw [show (witnessFilt (Bool × Bool) (Bool × Bool) 0 :
              MeasurableSpace ((Bool × Bool) × (Bool × Bool))) = ⊥ from rfl,
            MeasureTheory.condExp_bot]
          refine Filter.Eventually.of_forall fun _ ↦ ?_
          change ∫ ω, g (ω.1, epiNext 0 ω.1) ∂μ = _
          rw [Measure.integral_compProd Integrable.of_finite]
          have hκ_int : (fun p : Bool × Bool ↦ ∫ _ : Bool × Bool, g (p, epiNext 0 p) ∂(κ p)) =
              fun p ↦ g (p, epiNext 0 p) := by ext p; simp
          rw [hκ_int, ← hcomp_eval discPi0 isStationaryPolicy_discPi0]
        · have hce := condExp_comap_fst_compProd ν₀ κ
            (fun ω : (Bool × Bool) × (Bool × Bool) ↦ g (ω.2, epiNext 0 ω.2))
          filter_upwards [hce] with ω hω
          change μ[fun ω' : (Bool × Bool) × (Bool × Bool) ↦ g (ω'.2, epiNext 0 ω'.2) |
            witnessFilt (Bool × Bool) (Bool × Bool) 1] ω = _
          dsimp only [μ, ν₀]
          rw [show witnessFilt (Bool × Bool) (Bool × Bool) 1 =
            MeasurableSpace.comap Prod.fst inferInstance from rfl, hω]
          dsimp only [κ, discreteMarkovKernel]
          exact (hcomp_eval (π₁ ω.1) (hπ₁_stat ω.1)).symm }
  refine ⟨discMDP, discPhi, discZeta, discMu, (Bool × Bool) × (Bool × Bool), inferInstance,
    μ, witnessFilt (Bool × Bool) (Bool × Bool), run, rfl,
    ⟨(false, false), (true, false), by norm_num [discMDP, epiR]⟩,
    ⟨(false, false), (true, false), fun h ↦ ?_⟩,
    isDiscountedLinearMDP_discMDP, ?_, ?_, ?_, ?_⟩
  · have hP := congrFun (congrArg DFunLike.coe h) {true}
    simp [discMDP, Kernel.deterministic_apply, epiNext] at hP
  · intro ω
    have hlist : List.ofFn (fun i : Fin 1 ↦ run.ξ i.1 ω) = [(ω.1, epiNext 0 ω.1)] := rfl
    change 0 < discountedEmpiricalLoss discMDP (discountedLinearQClass discMDP discPhi)
      (List.ofFn (fun i : Fin 1 ↦ run.ξ i.1 ω)) discQ0 discPi0
    rw [hlist]; exact discountedEmpiricalLoss_discQ0_pos ω.1
  · intro ω h_eq
    have hv := congrFun h_eq (true, false)
    change discQ1 ω.1 (true, false) = discQ0 (true, false) at hv
    rw [discQ1_eval, discQ0_eval] at hv
    simp only [↓reduceIte] at hv
    split_ifs at hv <;> norm_num at hv
  · refine ⟨((false, false), (false, false)), ((true, false), (false, false)), ?_, ?_⟩
    · intro h_eq
      have hv := congrFun h_eq (true, false)
      change discQ1 (false, false) (true, false) = discQ1 (true, false) (true, false) at hv
      rw [discQ1_eval, discQ1_eval] at hv
      simp at hv
    · intro h_eq
      have hv := congrFun (congrFun h_eq false) false
      change π₁ (false, false) false false = π₁ (true, false) false false at hv
      have hin_ff0 : inner ℝ (discPhi (false, false)) (w₁ (false, false)) = c := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [discPhi, epiPhi, w₁]
      have hin_ft0 : inner ℝ (discPhi (false, true)) (w₁ (false, false)) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [discPhi, epiPhi, w₁]
      have hin_ff1 : inner ℝ (discPhi (false, false)) (w₁ (true, false)) = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [discPhi, epiPhi, w₁]
      have hin_ft1 : inner ℝ (discPhi (false, true)) (w₁ (true, false)) = c := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [discPhi, epiPhi, w₁]
      have hpf : π₁ (false, false) false false = Real.exp c / (Real.exp c + 1) := by
        simp only [π₁, discountedLogLinearPolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
          hin_ff0, hin_ft0, Real.exp_zero]; ring
      have hpt : π₁ (true, false) false false = 1 / (Real.exp c + 1) := by
        simp only [π₁, discountedLogLinearPolicy_apply, Finset.softmax_apply, Fintype.sum_bool,
          hin_ff1, hin_ft1, Real.exp_zero]
      rw [hpf, hpt] at hv
      have hden : 0 < Real.exp c + 1 := by positivity
      have hec : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc_pos
      have : Real.exp c = 1 := by field_simp [hden.ne'] at hv; exact hv
      linarith
  · exact discounted_linear_vac_regret_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) isDiscountedLinearMDP_discMDP run

end DiscountedLinearWitness

end Papers.arxiv_2506_22401
