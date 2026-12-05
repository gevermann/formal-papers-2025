module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19478.DoubleEvalBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Convergence

/-!
# Conditional Expectation Transport, Cramér–Mean Bounds, and Step-Mean Identities

This module establishes Hunt's bounded dominated convergence theorem for conditional expectations,
fair-coin conditional halving, bounded-support Cramér-to-mean inequalities, mean-evolution
identities along `addqStep`, and conditional reward/greedy-value formulas used in Step 1 and Step 2
of Theorems 3.1 and F.2 of `arXiv:2506.19478v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_19478.condExp_tendsto_zero_of_tendsto_ae_bdd`: Hunt's lemma for uniformly
  bounded processes converging almost surely to zero.
* `Papers.arxiv_2506_19478.condExp_ite_indep_coin_eq_half`: conditional expectation halving over
  an independent fair Bernoulli indicator.
* `Papers.arxiv_2506_19478.integral_id_convexComb`,
  `Papers.arxiv_2506_19478.integral_id_addqStep_fst`,
  `Papers.arxiv_2506_19478.integral_id_addqStep_snd`: mean evolution of `ηA` and `ηB` along
  `addqStep`.
* `Papers.arxiv_2506_19478.abs_integral_id_sub_integral_id_le_cramerDist`: mean difference on
  `[a, b]` bounded by `√(b - a) * cramerDist`.
* `Papers.arxiv_2506_19478.condExp_R_eq_meanReward`,
  `Papers.arxiv_2506_19478.condExp_greedy_Q_eq`,
  `Papers.arxiv_2506_19478.condExp_abs_le_of_bdd`: conditional reward, greedy next-state value,
  and conditional triangle bounds.

## Source correspondence

* Appendix F Proof of Theorem F.2, Step 1 (`main.tex`,
  lines 1727–1827) and Section 3.2 Theorem 3.1 (`main.tex`, lines 457–467).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Hunt's Lemma and Fair-Coin Conditional Halving -/

section ConditionalExpectationTools

/-- Hunt's lemma: if `(Z_t)` is uniformly bounded and converges almost surely to `0`, then
`P[Z_t | ℱ_t] → 0` almost surely. -/
theorem condExp_tendsto_zero_of_tendsto_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hZ_meas : ∀ t, StronglyMeasurable (Z t))
    (hZ_bdd : ∀ t ω, |Z t ω| ≤ C)
    (hZ_zero : ∀ᵐ ω ∂P, Tendsto (fun t ↦ Z t ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ P[Z t | ℱ t] ω) atTop (𝓝 0) := by
  let W : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ ⨆ k : ℕ, if N ≤ k then ENNReal.ofReal |Z k ω| else 0
  let U : ℕ → Ω → ℝ := fun N ω ↦ (W N ω).toReal
  have hW_meas : ∀ N, Measurable (W N) := fun N ↦ by
    refine Measurable.iSup fun k ↦ ?_
    by_cases h : N ≤ k
    · simp only [h, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hZ_meas k).measurable)
    · simp only [h, ↓reduceIte]
      exact measurable_const
  have hU_meas : ∀ N, StronglyMeasurable (U N) := fun N ↦
    (ENNReal.measurable_toReal.comp (hW_meas N)).stronglyMeasurable
  have hW_le : ∀ N ω, W N ω ≤ ENNReal.ofReal C := fun N ω ↦ iSup_le fun k ↦ by
    by_cases h : N ≤ k
    · simp only [h, ↓reduceIte]; exact ENNReal.ofReal_le_ofReal (hZ_bdd k ω)
    · simp only [h, ↓reduceIte]; exact zero_le
  have hW_ne_top : ∀ N ω, W N ω ≠ ⊤ := fun N ω ↦
    ne_of_lt (lt_of_le_of_lt (hW_le N ω) ENNReal.ofReal_lt_top)
  have hU_nn : ∀ N ω, 0 ≤ U N ω := fun _ _ ↦ ENNReal.toReal_nonneg
  have hU_le : ∀ N ω, U N ω ≤ C := fun N ω ↦
    ENNReal.toReal_le_of_le_ofReal hC (hW_le N ω)
  have hZ_int : ∀ t, Integrable (Z t) P := fun t ↦
    Integrable.of_bound (hZ_meas t).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_bdd t ω)
  have hU_int : ∀ N, Integrable (U N) P := fun N ↦
    Integrable.of_bound (hU_meas N).aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hU_nn N ω)]; exact hU_le N ω)
  have hZ_le_U : ∀ N t, N ≤ t → ∀ ω, |Z t ω| ≤ U N ω := fun N t hNt ω ↦ by
    have hle : ENNReal.ofReal |Z t ω| ≤ W N ω := by
      have hterm : ENNReal.ofReal |Z t ω| = if N ≤ t then ENNReal.ofReal |Z t ω| else 0 := by
        simp [hNt]
      rw [hterm]
      exact le_iSup (fun k : ℕ ↦ if N ≤ k then ENNReal.ofReal |Z k ω| else 0) t
    exact ENNReal.ofReal_le_iff_le_toReal (hW_ne_top N ω) |>.mp hle
  have hce_abs_le : ∀ᵐ ω ∂P, ∀ N t, N ≤ t → |P[Z t | ℱ t] ω| ≤ P[U N | ℱ t] ω := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro t
    by_cases hNt : N ≤ t
    · have hhi : P[Z t | ℱ t] ≤ᵐ[P] P[U N | ℱ t] :=
        condExp_mono (hZ_int t) (hU_int N)
          (Eventually.of_forall fun ω ↦ (abs_le.mp (hZ_le_U N t hNt ω)).2)
      have hlo : P[fun ω ↦ -U N ω | ℱ t] ≤ᵐ[P] P[Z t | ℱ t] :=
        condExp_mono (hU_int N).neg (hZ_int t)
          (Eventually.of_forall fun ω ↦ (abs_le.mp (hZ_le_U N t hNt ω)).1)
      have hneg : P[fun ω ↦ -U N ω | ℱ t] =ᵐ[P] -P[U N | ℱ t] := condExp_neg (U N) (ℱ t)
      filter_upwards [hhi, hlo, hneg] with ω h1 h2 h3 _
      exact abs_le.mpr ⟨by simpa [Pi.neg_apply] using h3.symm.trans_le h2, h1⟩
    · exact Eventually.of_forall fun _ h ↦ False.elim (hNt h)
  have hU_zero : ∀ᵐ ω ∂P, Tendsto (fun N ↦ U N ω) atTop (𝓝 0) := by
    filter_upwards [hZ_zero] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω) (ε / 2) (half_pos hε)
    refine ⟨N, fun M hM ↦ ?_⟩
    have hWM : W M ω ≤ ENNReal.ofReal (ε / 2) := iSup_le fun k ↦ by
      by_cases hMk : M ≤ k
      · simp only [hMk, ↓reduceIte]
        have hk := hN k (hM.trans hMk)
        rw [Real.dist_eq, sub_zero] at hk
        exact ENNReal.ofReal_le_ofReal hk.le
      · simp only [hMk, ↓reduceIte]; exact zero_le
    have hUM : U M ω ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hWM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hU_nn M ω)]
    linarith
  have hU_int_tend : Tendsto (fun N ↦ ∫ ω, U N ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun N ↦ (hU_meas N).aestronglyMeasurable) (integrable_const C)
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hU_nn N ω)]; exact hU_le N ω)
      hU_zero
  let ℱinf : MeasurableSpace Ω := ⨆ n, ℱ n
  have hℱinf_le : ℱinf ≤ mΩ := iSup_le ℱ.le
  let S : ℕ → Set Ω := fun k ↦ ⋂ N : ℕ, {ω | 1 / ((k : ℝ) + 1) ≤ P[U N | ℱinf] ω}
  have hS_null : ∀ k : ℕ, P (S k) = 0 := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hS_meas : MeasurableSet[mΩ] (S k) := MeasurableSet.iInter fun N ↦ by
      have heq : {ω | 1 / ((k : ℝ) + 1) ≤ P[U N | ℱinf] ω} =
          (P[U N | ℱinf]) ⁻¹' Set.Ici (1 / ((k : ℝ) + 1)) := by
        ext ω; simp [Set.mem_ofPred_eq]
      rw [heq]
      exact hℱinf_le _ (stronglyMeasurable_condExp.measurable measurableSet_Ici)
    have hbound : ∀ N : ℕ, (1 / ((k : ℝ) + 1)) * P.real (S k) ≤ ∫ ω, U N ω ∂P := fun N ↦ by
      let g : Ω → ℝ := fun ω ↦ max (P[U N | ℱinf] ω) 0
      have hg_int : Integrable g P := integrable_condExp.pos_part
      have hce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[U N | ℱinf] :=
        condExp_nonneg (Eventually.of_forall (hU_nn N))
      have hg_ae : g =ᵐ[P] P[U N | ℱinf] := hce_nn.mono fun ω hω ↦ max_eq_left hω
      have hg_markov := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ le_max_right (P[U N | ℱinf] ω) 0) hg_int
        (1 / ((k : ℝ) + 1))
      have hsub : S k ⊆ {ω | 1 / ((k : ℝ) + 1) ≤ g ω} := fun ω hω ↦
        Set.mem_ofPred_eq.mpr
          (le_max_of_le_left (Set.mem_ofPred_eq.mp (Set.mem_iInter.mp hω N)))
      have hmono : P.real (S k) ≤ P.real {ω | 1 / ((k : ℝ) + 1) ≤ g ω} :=
        measureReal_mono hsub
      calc (1 / ((k : ℝ) + 1)) * P.real (S k)
          ≤ (1 / ((k : ℝ) + 1)) * P.real {ω | 1 / ((k : ℝ) + 1) ≤ g ω} :=
            mul_le_mul_of_nonneg_left hmono hk_pos.le
        _ ≤ ∫ ω, g ω ∂P := hg_markov
        _ = ∫ ω, P[U N | ℱinf] ω ∂P := integral_congr_ae hg_ae
        _ = ∫ ω, U N ω ∂P := integral_condExp hℱinf_le
    have hle0 : (1 / ((k : ℝ) + 1)) * P.real (S k) ≤ 0 :=
      ge_of_tendsto hU_int_tend (Eventually.of_forall hbound)
    have hreal0 : P.real (S k) = 0 :=
      le_antisymm (by nlinarith [hk_pos, measureReal_nonneg (μ := P) (s := S k)])
        measureReal_nonneg
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hreal0
  have hS_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ N : ℕ, P[U N | ℱinf] ω < 1 / ((k : ℝ) + 1) := by
    have hunion : P (⋃ k : ℕ, S k) = 0 := measure_iUnion_null hS_null
    have hnot_mem : ∀ᵐ ω ∂P, ∀ k : ℕ, ω ∉ S k := by
      rw [ae_iff]
      convert hunion using 2
      ext ω
      simp [Set.mem_iUnion]
    filter_upwards [hnot_mem] with ω hω k
    have hnot : ω ∉ S k := hω k
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hnot
    exact hnot
  have hmart : ∀ᵐ ω ∂P, ∀ N : ℕ,
      Tendsto (fun t ↦ P[U N | ℱ t] ω) atTop (𝓝 (P[U N | ℱinf] ω)) :=
    ae_all_iff.mpr fun N ↦ MeasureTheory.tendsto_ae_condExp (U N)
  filter_upwards [hce_abs_le, hS_ae, hmart] with ω hce hinf htend
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hinf k
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((tendsto_order.mp (htend N)).2 (1 / ((k : ℝ) + 1)) hN)
  refine ⟨max N T0, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact ((hce N t ((le_max_left N T0).trans ht)).trans_lt
    (hT0 t ((le_max_right N T0).trans ht))).trans hk

/-- Conditional expectation halving over an independent fair Bernoulli indicator: if
`m₀ ≤ mPast ≤ mΩ`, `coin` is independent of `mPast` with `P {coin = true} = 1 / 2`, and `T` is
`mPast`-measurable and integrable, then
`P[if coin = b then T else 0 | m₀] =ᵐ[P] (1 / 2) * P[T | m₀]`. -/
theorem condExp_ite_indep_coin_eq_half {Ω : Type*} {m₀ mPast mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₀ : m₀ ≤ mPast) (hmPast : mPast ≤ mΩ)
    {coin : Ω → Bool} (hcoin_meas : Measurable[mΩ] coin)
    (hcoin_indep : Indep mPast (MeasurableSpace.comap coin inferInstance) P)
    (hcoin_half : P {ω | coin ω = true} = 1 / 2)
    (b : Bool) {T : Ω → ℝ} (hT_meas : StronglyMeasurable[mPast] T) (hT_int : Integrable T P) :
    P[fun ω ↦ if coin ω = b then T ω else 0 | m₀] =ᵐ[P] fun ω ↦ (1 / 2 : ℝ) * P[T | m₀] ω := by
  let ind : Ω → ℝ := fun ω ↦ if coin ω = b then 1 else 0
  have hind_mCoin : Measurable[MeasurableSpace.comap coin inferInstance] ind := by
    have hc : Measurable[MeasurableSpace.comap coin inferInstance] coin :=
      measurable_iff_comap_le.mpr le_rfl
    exact Measurable.ite (hc (measurableSet_singleton b)) measurable_const measurable_const
  have hind_mΩ : Measurable[mΩ] ind := hind_mCoin.mono hcoin_meas.comap_le le_rfl
  have hind_int : Integrable ind P :=
    Integrable.of_bound hind_mΩ.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp only [ind]; split_ifs <;> norm_num)
  have hprod_int : Integrable (fun ω ↦ T ω * ind ω) P :=
    hT_int.norm.mono' (hT_int.aestronglyMeasurable.mul hind_mΩ.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (by dsimp only [ind]; split_ifs <;> norm_num))
  have hmul := condExp_mul_of_stronglyMeasurable_left hT_meas
    (show Integrable (T * ind) P from hprod_int) hind_int
  have hindep_eq := condExp_indep_eq hcoin_meas.comap_le hmPast hind_mCoin.stronglyMeasurable
    hcoin_indep.symm
  have hfalse : P {ω | coin ω = false} = 1 / 2 := by
    have hc : {ω | coin ω = false} = {ω | coin ω = true}ᶜ := by
      ext ω; cases coin ω <;> simp
    have hm1 : MeasurableSet[mΩ] {ω | coin ω = true} := hcoin_meas (measurableSet_singleton true)
    rw [hc, measure_compl hm1 (measure_ne_top P _), measure_univ, hcoin_half, one_div]
    exact ENNReal.one_sub_inv_two
  have hint_ind : ∫ ω, ind ω ∂P = 1 / 2 := by
    have heq : ind = (coin ⁻¹' {b}).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : coin ω = b <;> simp [ind, h]
    have hpre_f : coin ⁻¹' {false} = {ω | coin ω = false} := rfl
    have hpre_t : coin ⁻¹' {true} = {ω | coin ω = true} := rfl
    rw [heq, integral_indicator_one (hcoin_meas (measurableSet_singleton b)), measureReal_def]
    cases b
    · rw [hpre_f, hfalse]; norm_num
    · rw [hpre_t, hcoin_half]; norm_num
  have hpast_eq : P[T * ind | mPast] =ᵐ[P] (1 / 2 : ℝ) • T := by
    filter_upwards [hmul, hindep_eq] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, hint_ind, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hite_eq : (fun ω ↦ if coin ω = b then T ω else 0) = T * ind := by
    ext ω; dsimp only [ind, Pi.mul_apply]; split_ifs <;> ring
  have htower : P[P[T * ind | mPast] | m₀] =ᵐ[P] P[T * ind | m₀] :=
    condExp_condExp_of_le hm₀ hmPast
  have hcongr := condExp_congr_ae hpast_eq (m := m₀)
  have hsmul : P[(1 / 2 : ℝ) • T | m₀] =ᵐ[P] (1 / 2 : ℝ) • P[T | m₀] :=
    condExp_smul (m₀ := mΩ) (1 / 2 : ℝ) T m₀
  filter_upwards [htower, hcongr, hsmul] with ω h1 h2 h3
  rw [hite_eq, ← h1, h2, h3, Pi.smul_apply, smul_eq_mul]

end ConditionalExpectationTools

/-! ### 2. Bounded-Support Mean Transport and Cramér-to-Mean Inequality -/

section BoundedMeanAndCramer

/-- Mean linearity under convex measure combination `(1 - α) • μ₁ + α • μ₂` on `[a, b]`. -/
theorem integral_id_convexComb {a b α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Set.Icc a b)ᶜ = 0) (hμ₂ : μ₂ (Set.Icc a b)ᶜ = 0) :
    ∫ z, z ∂(ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) =
      (1 - α) * (∫ z, z ∂μ₁) + α * ∫ z, z ∂μ₂ := by
  have h1 := integrable_id_of_compl_Icc hμ₁
  have h2 := integrable_id_of_compl_Icc hμ₂
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα₁), ENNReal.toReal_ofReal hα₀]

/-- Mean evolution of the `A`-side return distribution along `addqStep`. -/
theorem integral_id_addqStep_fst {S A : Type*} [DecidableEq S] [DecidableEq A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {Rmin Rmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRmin : θ 0 ≤ Rmin / (1 - γ)) (hRmax : Rmax / (1 - γ) ≤ θ (Fin.last m))
    {updA : Bool} {α βA βB r : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hβA : βA ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc Rmin Rmax)
    {ηA ηB : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (ηA sa)] [∀ sa, IsProbabilityMeasure (ηB sa)]
    (hηA_supp : ∀ sa, ηA sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hηB_supp : ∀ sa, ηB sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (saUpd sa : S × A) (s' : S) (aStar bStar : A) :
    let αA := if updA ∧ sa = saUpd then α else 0
    ∫ z, z ∂(addqStep (categoricalCramerProj θ hθ) updA α βA βB γ r ηA ηB saUpd s'
        aStar bStar).1 sa =
      (1 - αA) * (∫ z, z ∂ηA sa) +
        αA * (r + γ * (βA * (∫ z, z ∂ηA (s', aStar)) + (1 - βA) * ∫ z, z ∂ηB (s', aStar))) := by
  intro αA
  rw [addqStep_fst_apply]
  let ν : Measure ℝ := addqTargetMixture βA (ηA (s', aStar)) (ηB (s', aStar))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_addqTargetMixture hβA.1 hβA.2 _ _
  have hν_supp : ν (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
    addqTargetMixture_compl_Icc_eq_zero (hηA_supp _) (hηB_supp _)
  have hboot_supp : bootstrapPushforward r γ ν (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
    bootstrapPushforward_compl_Icc_eq_zero hγ₀ hγ₁ hRmin hRmax hr hν_supp
  have hproj_supp : categoricalCramerProj θ hθ (bootstrapPushforward r γ ν)
      (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := by
    rw [categoricalCramerProj_def]
    exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
  have hαA : 0 ≤ αA ∧ αA ≤ 1 := by
    dsimp only [αA]; split_ifs <;> [exact hα; exact ⟨le_rfl, zero_le_one⟩]
  rw [integral_id_convexComb hαA.1 hαA.2 (hηA_supp sa) hproj_supp,
    integral_id_categoricalCramerProj_of_measure_compl_Icc_eq_zero θ hθ hboot_supp,
    integral_id_bootstrapPushforward r γ hν_supp,
    integral_id_addqTargetMixture hβA.1 hβA.2 (hηA_supp _) (hηB_supp _)]

/-- Mean evolution of the `B`-side return distribution along `addqStep`. -/
theorem integral_id_addqStep_snd {S A : Type*} [DecidableEq S] [DecidableEq A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {Rmin Rmax γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRmin : θ 0 ≤ Rmin / (1 - γ)) (hRmax : Rmax / (1 - γ) ≤ θ (Fin.last m))
    {updA : Bool} {α βA βB r : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (hβB : βB ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc Rmin Rmax)
    {ηA ηB : S × A → Measure ℝ}
    [∀ sa, IsProbabilityMeasure (ηA sa)] [∀ sa, IsProbabilityMeasure (ηB sa)]
    (hηA_supp : ∀ sa, ηA sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hηB_supp : ∀ sa, ηB sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (saUpd sa : S × A) (s' : S) (aStar bStar : A) :
    let αB := if !updA ∧ sa = saUpd then α else 0
    ∫ z, z ∂(addqStep (categoricalCramerProj θ hθ) updA α βA βB γ r ηA ηB saUpd s'
        aStar bStar).2 sa =
      (1 - αB) * (∫ z, z ∂ηB sa) +
        αB * (r + γ * (βB * (∫ z, z ∂ηB (s', bStar)) + (1 - βB) * ∫ z, z ∂ηA (s', bStar))) := by
  intro αB
  rw [addqStep_snd_apply]
  let ν : Measure ℝ := addqTargetMixture βB (ηB (s', bStar)) (ηA (s', bStar))
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_addqTargetMixture hβB.1 hβB.2 _ _
  have hν_supp : ν (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
    addqTargetMixture_compl_Icc_eq_zero (hηB_supp _) (hηA_supp _)
  have hboot_supp : bootstrapPushforward r γ ν (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
    bootstrapPushforward_compl_Icc_eq_zero hγ₀ hγ₁ hRmin hRmax hr hν_supp
  have hproj_supp : categoricalCramerProj θ hθ (bootstrapPushforward r γ ν)
      (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := by
    rw [categoricalCramerProj_def]
    exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
  have hαB : 0 ≤ αB ∧ αB ≤ 1 := by
    dsimp only [αB]; split_ifs <;> [exact hα; exact ⟨le_rfl, zero_le_one⟩]
  rw [integral_id_convexComb hαB.1 hαB.2 (hηB_supp sa) hproj_supp,
    integral_id_categoricalCramerProj_of_measure_compl_Icc_eq_zero θ hθ hboot_supp,
    integral_id_bootstrapPushforward r γ hν_supp,
    integral_id_addqTargetMixture hβB.1 hβB.2 (hηB_supp _) (hηA_supp _)]

private lemma integral_id_eq_sub_integral_cdf_Ioc {a b : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc a b)ᶜ = 0) :
    ∫ x, x ∂μ = b - ∫ z in Set.Ioc a b, cdf μ z := by
  let μIoc : Measure ℝ := volume.restrict (Set.Ioc a b)
  have _ : IsFiniteMeasure μIoc :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then 1 else 0
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  have hF_int : Integrable F (μIoc.prod μ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by dsimp only [F]; split_ifs <;> norm_num)
  have hL : ∫ z, (∫ x, F (z, x) ∂μ) ∂μIoc = ∫ z in Set.Ioc a b, cdf μ z := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have heq : (fun x ↦ F (z, x)) = (Set.Iic z).indicator (1 : ℝ → ℝ) := by
      ext x; simp [F, Set.indicator_apply]
    rw [heq, integral_indicator_one measurableSet_Iic, measureReal_def, cdf_eq_real,
      measureReal_def]
  have hR : ∫ x, (∫ z, F (z, x) ∂μIoc) ∂μ = b - ∫ x, x ∂μ := by
    have hae : ∀ᵐ x ∂μ, ∫ z, F (z, x) ∂μIoc = b - x := by
      filter_upwards [ae_iff.mpr hμ] with x hx
      have heq : (fun z ↦ F (z, x)) = (Set.Ici x).indicator (1 : ℝ → ℝ) := by
        ext z; simp [F, Set.indicator_apply]
      rw [heq, integral_indicator_one measurableSet_Ici, measureReal_def]
      dsimp only [μIoc]
      rw [Measure.restrict_apply' measurableSet_Ioc]
      have hsub1 : Set.Ioc x b ⊆ Set.Ici x ∩ Set.Ioc a b := fun z hz ↦
        ⟨hz.1.le, hx.1.trans_lt hz.1, hz.2⟩
      have hsub2 : Set.Ici x ∩ Set.Ioc a b ⊆ Set.Icc x b := fun z ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩
      have hvol : volume (Set.Ici x ∩ Set.Ioc a b) = ENNReal.ofReal (b - x) :=
        le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
          (Real.volume_Ioc.symm.trans_le (measure_mono hsub1))
      rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
    rw [integral_congr_ae hae, integral_sub (integrable_const b) (integrable_id_of_compl_Icc hμ),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hfub := integral_prod_symm F hF_int
  rw [integral_prod F hF_int] at hfub
  rw [hL, hR] at hfub
  linarith

private lemma sq_setIntegral_Ioc_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioc a b) volume)
    (hf_sq : IntegrableOn (fun z ↦ f z ^ 2) (Set.Ioc a b) volume) :
    (∫ z in Set.Ioc a b, f z) ^ 2 ≤ (b - a) * ∫ z in Set.Ioc a b, f z ^ 2 := by
  let μIoc : Measure ℝ := volume.restrict (Set.Ioc a b)
  have _ : IsFiniteMeasure μIoc :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hm_nn : ∀ t : ℝ, 0 ≤ ∫ z, (t + f z) ^ 2 ∂μIoc := fun _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _
  have hdisc : ∀ t : ℝ, 0 ≤ (b - a) * t ^ 2 + 2 * (∫ z, f z ∂μIoc) * t + ∫ z, f z ^ 2 ∂μIoc :=
    fun t ↦ by
      have hexp : (fun z ↦ (t + f z) ^ 2) = fun z ↦ t ^ 2 + (2 * t * f z + f z ^ 2) := by
        ext z; ring
      have h1 : Integrable (fun z ↦ t ^ 2) μIoc := integrable_const _
      have h2 : Integrable (fun z ↦ 2 * t * f z + f z ^ 2) μIoc := (hf_int.const_mul _).add hf_sq
      have heq : ∫ z, (t + f z) ^ 2 ∂μIoc =
          (b - a) * t ^ 2 + 2 * (∫ z, f z ∂μIoc) * t + ∫ z, f z ^ 2 ∂μIoc := by
        rw [hexp, integral_add h1 h2, integral_add (hf_int.const_mul _) hf_sq, integral_const,
          smul_eq_mul, integral_const_mul]
        dsimp only [μIoc]
        rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        ring
      linarith [hm_nn t]
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hab_lt
    have h0 := hdisc (-(∫ z, f z ∂μIoc) / (b - a))
    have hsim : (b - a) * (-(∫ z, f z ∂μIoc) / (b - a)) ^ 2 +
        2 * (∫ z, f z ∂μIoc) * (-(∫ z, f z ∂μIoc) / (b - a)) + ∫ z, f z ^ 2 ∂μIoc =
        ∫ z, f z ^ 2 ∂μIoc - (∫ z, f z ∂μIoc) ^ 2 / (b - a) := by
      field_simp [hba.ne']; ring
    rw [hsim] at h0
    nlinarith [div_mul_cancel₀ ((∫ z, f z ∂μIoc) ^ 2) hba.ne']

/-- Mean difference between `[a, b]`-supported probability measures is controlled by Cramér
distance: `|∫ x ∂μ - ∫ x ∂ν| ≤ √(b - a) * cramerDist μ ν`. -/
theorem abs_integral_id_sub_integral_id_le_cramerDist {a b : ℝ} (hab : a ≤ b)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc a b)ᶜ = 0) (hν : ν (Set.Icc a b)ᶜ = 0) :
    |∫ x, x ∂μ - ∫ x, x ∂ν| ≤ Real.sqrt (b - a) * cramerDist μ ν := by
  rw [integral_id_eq_sub_integral_cdf_Ioc hμ, integral_id_eq_sub_integral_cdf_Ioc hν]
  have hnorm_μ := hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero hμ
  have hnorm_ν := hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero hν
  have hint_sq : Integrable (fun z ↦ (cdf μ z - cdf ν z) ^ 2) volume :=
    hnorm_μ.integrable_cdf_sub_sq hnorm_ν
  let μIoc : Measure ℝ := volume.restrict (Set.Ioc a b)
  have _ : IsFiniteMeasure μIoc :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hcdf_int : ∀ (ρ : Measure ℝ), Integrable (fun z ↦ cdf ρ z) μIoc := fun ρ ↦
    Integrable.of_bound (monotone_cdf ρ).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg ρ z)]; exact cdf_le_one ρ z)
  have hsub_eq : (b - ∫ z in Set.Ioc a b, cdf μ z) - (b - ∫ z in Set.Ioc a b, cdf ν z) =
      -(∫ z in Set.Ioc a b, (cdf μ z - cdf ν z)) := by
    rw [integral_sub (hcdf_int μ) (hcdf_int ν)]; ring
  rw [hsub_eq, abs_neg]
  have hsq : (∫ z in Set.Ioc a b, (cdf μ z - cdf ν z)) ^ 2 ≤
      (b - a) * cramerDistSq μ ν := by
    have h1 := sq_setIntegral_Ioc_le hab ((hcdf_int μ).sub (hcdf_int ν)) hint_sq.integrableOn
    have h2 : ∫ z in Set.Ioc a b, (cdf μ z - cdf ν z) ^ 2 ≤ cramerDistSq μ ν := by
      rw [cramerDistSq_apply]
      exact setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hab))
  calc |∫ z in Set.Ioc a b, (cdf μ z - cdf ν z)|
      = Real.sqrt ((∫ z in Set.Ioc a b, (cdf μ z - cdf ν z)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((b - a) * cramerDistSq μ ν) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (b - a) * cramerDist μ ν := by
        rw [Real.sqrt_mul (sub_nonneg.mpr hab), cramerDist_apply]

end BoundedMeanAndCramer

/-! ### 3. Conditional Expected Rewards, Greedy Action Values, and Triangle Bounds -/

section ConditionalMdpTransport

private lemma sum_integral_rewardSubmeasure {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : S → A → Measure (ℝ × S))
    [∀ s a, IsProbabilityMeasure (κ s a)] (s : S) (a : A) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ) {C : ℝ} (hφ_bdd : ∀ r, |φ r| ≤ C) :
    ∑ s' : S, ∫ r, φ r ∂rewardSubmeasure κ s a s' = ∫ rs : ℝ × S, φ rs.1 ∂κ s a := by
  have hκ_eq : κ s a = ∑ s' : S, (κ s a).restrict (Set.univ ×ˢ ({s'} : Set S)) := by
    refine Measure.ext fun E hE ↦ ?_
    rw [_root_.sum_apply]
    have hdisj : Pairwise fun s₁ s₂ : S ↦
        Disjoint ((Set.univ : Set ℝ) ×ˢ ({s₁} : Set S))
          ((Set.univ : Set ℝ) ×ˢ ({s₂} : Set S)) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        hne ((Set.mem_singleton_iff.mp hx1.2).symm.trans (Set.mem_singleton_iff.mp hx2.2))
    have hunion : (⋃ s' : S, (Set.univ ×ˢ ({s'} : Set S) ∩ E)) = E := by
      ext ⟨r, t⟩; simp
    simp_rw [Measure.restrict_apply hE, Set.inter_comm E]
    have hts : ∑' s' : S, (κ s a) ((Set.univ : Set ℝ) ×ˢ ({s'} : Set S) ∩ E) =
        ∑ s' : S, (κ s a) ((Set.univ : Set ℝ) ×ˢ ({s'} : Set S) ∩ E) := tsum_fintype _
    rw [← hts, ← measure_iUnion (fun _ _ hne ↦ (hdisj hne).mono Set.inter_subset_left
        Set.inter_subset_left) (fun s' ↦ (MeasurableSet.univ.prod
        (measurableSet_singleton s')).inter hE), hunion]
  have hint_sub : ∀ s' : S, Integrable (fun rs : ℝ × S ↦ φ rs.1)
      ((κ s a).restrict (Set.univ ×ˢ ({s'} : Set S))) := fun s' ↦
    Integrable.of_bound (hφ_meas.comp measurable_fst).aestronglyMeasurable C
      (Eventually.of_forall fun rs ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd rs.1)
  have hsum_int : ∀ T : Finset S, ∫ rs : ℝ × S, φ rs.1 ∂(∑ s' ∈ T,
      (κ s a).restrict (Set.univ ×ˢ ({s'} : Set S))) =
      ∑ s' ∈ T, ∫ rs : ℝ × S, φ rs.1 ∂((κ s a).restrict (Set.univ ×ˢ ({s'} : Set S))) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert s' T hs' ih =>
      have hrem : Integrable (fun rs : ℝ × S ↦ φ rs.1)
          (∑ u ∈ T, (κ s a).restrict (Set.univ ×ˢ ({u} : Set S))) :=
        Integrable.of_bound (hφ_meas.comp measurable_fst).aestronglyMeasurable C
          (Eventually.of_forall fun rs ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd rs.1)
      rw [Finset.sum_insert hs', Finset.sum_insert hs',
        integral_add_measure (hint_sub s') hrem, ih]
  symm
  calc ∫ rs : ℝ × S, φ rs.1 ∂κ s a
      = ∑ s' : S, ∫ rs : ℝ × S, φ rs.1 ∂((κ s a).restrict (Set.univ ×ˢ ({s'} : Set S))) := by
        conv_lhs => rw [hκ_eq]
        exact hsum_int Finset.univ
    _ = ∑ s' : S, ∫ r, φ r ∂rewardSubmeasure κ s a s' := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [rewardSubmeasure_def, integral_map measurable_fst.aemeasurable
          hφ_meas.aestronglyMeasurable]

/-- Conditional expected one-step reward `P[R | m₀]` equals `meanReward κ (s ω) (a ω)` a.s. -/
theorem condExp_R_eq_meanReward {S A : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    {Rmin Rmax : ℝ} {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ)
    {s : Ω → S} {a : Ω → A} {R : Ω → ℝ} {S_next : Ω → S}
    (hs : Measurable[m₀] s) (ha : Measurable[m₀] a)
    (hR : Measurable[mΩ] R) (hR_bdd : ∀ ω, R ω ∈ Set.Icc Rmin Rmax) (hSn : Measurable[mΩ] S_next)
    (hlaw : ∀ (B : Set ℝ) s', MeasurableSet B →
      P[Set.indicator {ω | R ω ∈ B ∧ S_next ω = s'} 1 | m₀] =ᵐ[P]
        fun ω ↦ (κ (s ω) (a ω)).real (B ×ˢ {s'})) :
    P[R | m₀] =ᵐ[P] fun ω ↦ meanReward κ (s ω) (a ω) := by
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite A
  have hnonempty : Nonempty Ω := by
    by_contra hemp
    have _ : IsEmpty Ω := not_nonempty_iff.mp hemp
    have h1 : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hnonempty
  let a₀ : A := a ω₀
  have hRle : Rmin ≤ Rmax := (hR_bdd ω₀).1.trans (hR_bdd ω₀).2
  let clampR : ℝ → ℝ := fun r ↦ max Rmin (min Rmax r)
  have hclamp_meas : Measurable clampR := by fun_prop
  have hclamp_bdd : ∀ r, |clampR r| ≤ max |Rmin| |Rmax| := fun r ↦ by
    have hlo : Rmin ≤ clampR r := le_max_left _ _
    have hhi : clampR r ≤ Rmax := max_le hRle (min_le_left _ _)
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le Rmin, le_max_left |Rmin| |Rmax|],
      by linarith [le_abs_self Rmax, le_max_right |Rmin| |Rmax|]⟩
  have hR_eq : R = fun ω ↦ clampR (R ω) := by
    ext ω; dsimp only [clampR]
    rw [min_eq_right (hR_bdd ω).2, max_eq_right (hR_bdd ω).1]
  have hlaw_a₀ : ∀ (B : Set ℝ) (s' : S) (a' : A), MeasurableSet B →
      P[Set.indicator {ω | R ω ∈ B ∧ S_next ω = s' ∧ a₀ = a'} 1 | m₀] =ᵐ[P]
        fun ω ↦ (κ (s ω) (a ω)).real (B ×ˢ {s'}) * ((PMF.pure a₀ : PMF A) a').toReal := by
    intro B s' a' hB
    by_cases ha' : a' = a₀
    · subst ha'
      simpa [PMF.pure_apply] using hlaw B s' hB
    · have hset : {ω | R ω ∈ B ∧ S_next ω = s' ∧ a₀ = a'} = ∅ := by
        ext ω; simp [Ne.symm ha']
      rw [hset, Set.indicator_empty, condExp_const hm₀ (0 : ℝ)]
      exact Eventually.of_forall fun ω ↦ by simp [PMF.pure_apply, ha']
  have hcomp := condExp_comp_rsa_eq κ (fun _ : S ↦ PMF.pure a₀) hm₀ hs ha hR hSn
    (measurable_const : Measurable fun _ : Ω ↦ a₀) hlaw_a₀
    (φ := fun r _ _ ↦ clampR r) (fun _ _ ↦ hclamp_meas) (fun r _ _ ↦ hclamp_bdd r)
  have hnull_s' : ∀ s' : S, ∀ᵐ ω ∂P,
      (κ (s ω) (a ω)).real ((Set.Icc Rmin Rmax)ᶜ ×ˢ {s'}) = 0 := fun s' ↦ by
    have hset : {ω | R ω ∈ (Set.Icc Rmin Rmax)ᶜ ∧ S_next ω = s'} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hr
      exact (hr (hR_bdd ω)).elim
    have hl := hlaw (Set.Icc Rmin Rmax)ᶜ s' measurableSet_Icc.compl
    rw [hset, Set.indicator_empty, condExp_const hm₀ (0 : ℝ)] at hl
    exact hl.mono fun _ h ↦ h.symm
  have hnull_all : ∀ᵐ ω ∂P, ∀ s' : S,
      (κ (s ω) (a ω)).real ((Set.Icc Rmin Rmax)ᶜ ×ˢ {s'}) = 0 := ae_all_iff.mpr hnull_s'
  filter_upwards [hcomp, hnull_all] with ω hω hnull
  have hsum_a : ∀ s' : S,
      (∑ a' : A, ((PMF.pure a₀ : PMF A) a').toReal *
        ∫ r, clampR r ∂rewardSubmeasure κ (s ω) (a ω) s') =
        ∫ r, clampR r ∂rewardSubmeasure κ (s ω) (a ω) s' := fun s' ↦ by
    rw [Finset.sum_eq_single a₀]
    · simp [PMF.pure_apply]
    · intro a' _ ha'; simp [PMF.pure_apply, ha']
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hR_eq]
  change P[fun ω' ↦ clampR (R ω') | m₀] ω = meanReward κ (s ω) (a ω)
  rw [hω]
  simp_rw [hsum_a]
  rw [sum_integral_rewardSubmeasure κ (s ω) (a ω) hclamp_meas hclamp_bdd]
  have hκ_null : κ (s ω) (a ω) ((Set.Icc Rmin Rmax)ᶜ ×ˢ Set.univ) = 0 := by
    have hunion : (Set.Icc Rmin Rmax)ᶜ ×ˢ (Set.univ : Set S) =
        ⋃ s' : S, (Set.Icc Rmin Rmax)ᶜ ×ˢ ({s'} : Set S) := by
      ext ⟨r, t⟩; simp
    rw [hunion]
    refine measure_iUnion_null fun s' ↦ ?_
    have hs0 := hnull s'
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
      or_iff_left (measure_ne_top (κ (s ω) (a ω)) _)] at hs0
  have hae : ∀ᵐ rs : ℝ × S ∂κ (s ω) (a ω), clampR rs.1 = rs.1 := by
    have hcomp_null : κ (s ω) (a ω) {rs : ℝ × S | rs.1 ∈ Set.Icc Rmin Rmax}ᶜ = 0 := by
      convert hκ_null using 2; ext ⟨r, t⟩; simp
    filter_upwards [ae_iff.mpr hcomp_null] with rs hrs
    dsimp only [clampR]
    rw [min_eq_right hrs.2, max_eq_right hrs.1]
  rw [meanReward_def]
  exact integral_congr_ae hae

/-- Pointwise `Finset.sup'` over a nonempty finite family preserves measurability with respect to
any explicit sub-σ-algebra `m`. -/
theorem measurable_finset_sup' {Ω I : Type*} {m : MeasurableSpace Ω}
    {s : Finset I} (hs : s.Nonempty) {f : I → Ω → ℝ}
    (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (s.sup' hs f) :=
  @Finset.measurable_sup' ℝ inferInstance Ω m _ _ I s hs f hf

/-- Conditional expected greedy next-state value `P[max_{a'} Q(S_next, a') | m₀]`. -/
theorem condExp_greedy_Q_eq {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Fintype A] [Nonempty A]
    (κ : S → A → Measure (ℝ × S))
    {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₀ : m₀ ≤ mΩ)
    {s : Ω → S} {a : Ω → A} {R : Ω → ℝ} {S_next : Ω → S} {Q : Ω → S × A → ℝ}
    (hQ_meas : ∀ sa, Measurable[m₀] fun ω ↦ Q ω sa) (hQ_bdd : ∃ M : ℝ, ∀ ω sa, |Q ω sa| ≤ M)
    (hSn : Measurable[mΩ] S_next)
    (hlaw : ∀ (B : Set ℝ) s', MeasurableSet B →
      P[Set.indicator {ω | R ω ∈ B ∧ S_next ω = s'} 1 | m₀] =ᵐ[P]
        fun ω ↦ (κ (s ω) (a ω)).real (B ×ˢ {s'})) :
    P[fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q ω (S_next ω, a')) | m₀] =ᵐ[P]
      fun ω ↦ ∑ s' : S, stateTransProb κ (s ω) (a ω) s' *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q ω (s', a')) := by
  classical
  obtain ⟨M, hM⟩ := hQ_bdd
  have hM0 : 0 ≤ M := by
    by_contra hlt
    have _ : IsEmpty Ω := ⟨fun ω ↦ by
      have := hM ω (s ω, Classical.arbitrary A)
      linarith [abs_nonneg (Q ω (s ω, Classical.arbitrary A))]⟩
    have h1 : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
    exact zero_ne_one h1
  let supQ : S → Ω → ℝ := fun s' ω ↦
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q ω (s', a'))
  let indS : S → Ω → ℝ := fun s' ω ↦ if S_next ω = s' then 1 else 0
  have hsup_meas : ∀ s', Measurable[m₀] (supQ s') := fun s' ↦ by
    have heq : supQ s' = Finset.univ.sup' Finset.univ_nonempty (fun a' ω ↦ Q ω (s', a')) := by
      ext ω
      exact (Finset.sup'_apply (s := (Finset.univ : Finset A)) Finset.univ_nonempty
        (fun a' ω ↦ Q ω (s', a')) ω).symm
    rw [heq]
    exact measurable_finset_sup' Finset.univ_nonempty (fun a' _ ↦ hQ_meas (s', a'))
  have hsup_bdd : ∀ s' ω, |supQ s' ω| ≤ M := fun s' ω ↦ by
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a' ↦ Q ω (s', a'))
    change |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q ω (s', a'))| ≤ M
    rw [ha₀]
    exact hM ω (s', a₀)
  have hindS_meas : ∀ s', Measurable[mΩ] (indS s') := fun s' ↦
    Measurable.ite (hSn (measurableSet_singleton s')) measurable_const measurable_const
  have hindS_int : ∀ s', Integrable (indS s') P := fun s' ↦
    Integrable.of_bound (hindS_meas s').aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp only [indS]; split_ifs <;> norm_num)
  have hterm_int : ∀ s', Integrable (fun ω ↦ supQ s' ω * indS s' ω) P := fun s' ↦
    Integrable.of_bound
      ((((hsup_meas s').mono hm₀ le_rfl).mul (hindS_meas s')).aestronglyMeasurable) M
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hi : |indS s' ω| ≤ 1 := by dsimp only [indS]; split_ifs <;> norm_num
        nlinarith [abs_nonneg (supQ s' ω), hsup_bdd s' ω])
  have hindS_cond : ∀ s', P[indS s' | m₀] =ᵐ[P] fun ω ↦ stateTransProb κ (s ω) (a ω) s' :=
    fun s' ↦ by
      have heq : indS s' = Set.indicator {ω | R ω ∈ (Set.univ : Set ℝ) ∧ S_next ω = s'} 1 := by
        ext ω; simp [indS, Set.indicator_apply]
      rw [heq]
      refine (hlaw Set.univ s' MeasurableSet.univ).trans (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [stateTransProb_def]
  have hterm_cond : ∀ s', P[fun ω ↦ supQ s' ω * indS s' ω | m₀] =ᵐ[P]
      fun ω ↦ stateTransProb κ (s ω) (a ω) s' * supQ s' ω := fun s' ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (hsup_meas s').stronglyMeasurable
      (hterm_int s') (hindS_int s')
    filter_upwards [hpull, hindS_cond s'] with ω h1 h2
    dsimp only [Pi.mul_apply] at h1
    change P[fun ω' ↦ supQ s' ω' * indS s' ω' | m₀] ω = supQ s' ω * P[indS s' | m₀] ω at h1
    rw [h1, h2, mul_comm]
  have hdecomp : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q ω (S_next ω, a'))) =
      ∑ s' : S, fun ω ↦ supQ s' ω * indS s' ω := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (S_next ω)]
    · simp [supQ, indS]
    · intro s' _ hs'; simp [indS, hs'.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hdecomp]
  have hsum := condExp_finsetSum (s := Finset.univ) (fun s' _ ↦ hterm_int s') m₀
  have hall : ∀ᵐ ω ∂P, ∀ s' : S, P[fun ω' ↦ supQ s' ω' * indS s' ω' | m₀] ω =
      stateTransProb κ (s ω) (a ω) s' * supQ s' ω := ae_all_iff.mpr hterm_cond
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun s' _ ↦ h2 s'

/-- Conditional Jensen / triangle inequality `|P[f | m]| ≤ P[|f| | m]` a.s. for bounded `f`. -/
theorem condExp_abs_le_of_bdd {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} {C : ℝ} (hf_meas : StronglyMeasurable f) (hf_bdd : ∀ ω, |f ω| ≤ C) :
    ∀ᵐ ω ∂P, |P[f | m] ω| ≤ P[fun ω' ↦ |f ω'| | m] ω := by
  have hf_int : Integrable f P :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd ω)
  have habs_int : Integrable (fun ω ↦ |f ω|) P := hf_int.abs
  have hhi : P[f | m] ≤ᵐ[P] P[fun ω' ↦ |f ω'| | m] :=
    condExp_mono hf_int habs_int (Eventually.of_forall fun ω ↦ le_abs_self (f ω))
  have hlo : P[fun ω' ↦ -|f ω'| | m] ≤ᵐ[P] P[f | m] :=
    condExp_mono habs_int.neg hf_int (Eventually.of_forall fun ω ↦ neg_abs_le (f ω))
  have hneg : P[fun ω' ↦ -|f ω'| | m] =ᵐ[P] -P[fun ω' ↦ |f ω'| | m] :=
    condExp_neg (fun ω' ↦ |f ω'|) m
  filter_upwards [hhi, hlo, hneg] with ω h1 h2 h3
  exact abs_le.mpr ⟨by simpa [Pi.neg_apply] using h3.symm.trans_le h2, h1⟩

end ConditionalMdpTransport

end Papers.arxiv_2506_19478

end
