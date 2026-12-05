module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21887.MartingaleEquiv

import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Proof of Theorem 2.1, Remark 2.2, and the $t = 0$ Identity

This module completes Section 4 (lines 984–1017), Theorem 2.1, and Remark 2.2 of
Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`) on the full infinite Ulam–Harris tree:

1. **Summability and Bochner integrability**: `summable_integral_norm_innovation_term`,
   `integrable_nermanInnovationSum`, `integrable_nermanMartingale`, and
   `integrable_nermanComingSum`.
2. **Dynkin $\pi$-$\lambda$ increment orthogonality and Theorem 2.1**:
   `setIntegral_nermanInnovationSum_sub_eq_zero`, `thm_martingale`,
   `condExp_nermanMartingale_ancestorSigma` (repaired Eq. (2.16)),
   `integral_nermanMartingale_eq`, and `integral_nermanInnovationSum_eq`.
3. **Remark 2.2 and the $t = 0$ errata identity**:
   `classicalNermanMartingale`, `remark_2_2_martingale_eq_classical`,
   `nermanInnovationSum_zero_eq`, and `nermanInnovationSum_zero_eq_initial_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### Private Matrix and Integration Helpers -/

private lemma hasSum_matrix_iff {ι : Type*} {k p : ℕ}
    {f : ι → Matrix (Fin k) (Fin p) ℂ} {M : Matrix (Fin k) (Fin p) ℂ} :
    HasSum f M ↔ ∀ i j, HasSum (fun c ↦ f c i j) (M i j) := by
  constructor
  · intro hf i j
    exact hf.map (AddMonoidHom.mk' (fun A : Matrix (Fin k) (Fin p) ℂ ↦ A i j) fun _ _ ↦ rfl)
      (Continuous.matrix_elem continuous_id i j)
  · intro hf
    have hf' : (fun c ↦ ∑ i : Fin k, ∑ j : Fin p, (f c i j) • Matrix.single i j (1 : ℂ)) =
        f := by
      ext c i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro hb; exact (hb (Finset.mem_univ j)).elim
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro ha; exact (ha (Finset.mem_univ i)).elim
    have hM' : (∑ i : Fin k, ∑ j : Fin p, (M i j) • Matrix.single i j (1 : ℂ)) = M := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro hb; exact (hb (Finset.mem_univ j)).elim
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro ha; exact (ha (Finset.mem_univ i)).elim
    rw [← hf', ← hM']
    exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦
      (hf i j).smul_const (Matrix.single i j (1 : ℂ))

private lemma exists_norm_expMatrix_neg_le_of_le (k : ℕ) (lam : ℂ) (t : ℝ) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s → s ≤ max t 0 → ‖expMatrix k lam (-s)‖ ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_hsNorm_expMatrix_neg_rpow_le k lam one_pos one_pos
  refine ⟨C₀ * Real.exp (|lam.re - 1| * max t 0),
    mul_pos hC₀_pos (Real.exp_pos _), fun s hs0 hst ↦ ?_⟩
  have h1 : ‖expMatrix k lam (-s)‖ ≤ hsNorm (expMatrix k lam (-s)) := l2_opNorm_le_hsNorm _
  have h2 : hsNorm (expMatrix k lam (-s)) ≤ C₀ * Real.exp (-1 * (lam.re - 1) * s) := by
    simpa using hC₀ s hs0
  have hexp : -1 * (lam.re - 1) * s ≤ |lam.re - 1| * max t 0 := by
    have ha : -1 * (lam.re - 1) * s ≤ |lam.re - 1| * s := by
      calc -1 * (lam.re - 1) * s = -(lam.re - 1) * s := by ring
        _ ≤ |-(lam.re - 1)| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
        _ = |lam.re - 1| * s := by rw [abs_neg]
    exact ha.trans (mul_le_mul_of_nonneg_left hst (abs_nonneg _))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC₀_pos.le))

private lemma integral_tsum_of_summable_integral_norm {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → Ω → E} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂μ) :
    ∫ ω, (∑' i, F i ω) ∂μ = ∑' i, ∫ ω, F i ω ∂μ := by
  refine integral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable) ?_
  have hterm (i : ι) : ∫⁻ ω, ‖F i ω‖ₑ ∂μ = ‖∫ ω, ‖F i ω‖ ∂μ‖ₑ := by
    simp only [eNorm_eq_nnNorm]
    rw [lintegral_coe_eq_integral _ (hF_int i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (F i ω))]
    simp only [coe_nnNorm]
  simp_rw [hterm]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-! ### 1. Integrability and Series Summability (Section 4, lines 987–998) -/

private def innovationTerm (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (u : List ℕ) (ω : Ω) : Matrix (Fin k) (Fin p) ℂ :=
  {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
    (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
      B.reprodY lam A u ω') ω

private lemma innovationTerm_apply (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (u : List ℕ) (ω : Ω) :
    B.innovationTerm lam A t u ω =
      {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
        (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
          B.reprodY lam A u ω') ω := rfl

private lemma integrable_innovationTerm {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ) :
    Integrable (B.innovationTerm lam A t u) P ∧
      ∃ C > 0, ∀ ω, ‖B.innovationTerm lam A t u ω‖ ≤
        C * ({ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
          (fun _ ↦ (1 : ℝ)) ω) * ‖B.reprodY lam A u ω‖ := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam t
  let S : Set Ω := {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}
  have hS : MeasurableSet[B.prefixNodeSigma u] S := by
    have hEqS : S = {ω' : Ω | B.birthTime u ω' < ⊤} ∩
        {ω' : Ω | B.birthTime u ω' ≤ ENNReal.ofReal t} := by
      ext ω; simp [S, mem_familyTree_iff]
    rw [hEqS]
    exact ((B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iio).inter
      ((B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iic)
  have hpref_sm : StronglyMeasurable[B.prefixNodeSigma u]
      (S.indicator fun ω ↦
        kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω)) :=
    (B.stronglyMeasurable_kroneckerRow_expMatrix u k lam
      (B.measurable_birthTime_prefixNodeSigma u)
      (B.measurable_nodeType_prefixNodeSigma u)).indicator hS
  have hY_sm : StronglyMeasurable (B.reprodY lam A u) :=
    (B.stronglyMeasurable_reprodY_nodeSigma lam A u).mono (B.nodeSigma_le u)
  have hT_sm : StronglyMeasurable (B.innovationTerm lam A t u) := by
    have hEq : B.innovationTerm lam A t u = fun ω ↦
        (S.indicator (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
          (B.nodeType u ω')) ω) * B.reprodY lam A u ω := by
      ext ω r j
      by_cases h : ω ∈ S
      · rw [innovationTerm, Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [innovationTerm, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
          Matrix.zero_mul, Matrix.zero_apply]
    rw [hEq]
    exact stronglyMeasurable_matrix_mul (hpref_sm.mono (B.prefixNodeSigma_le u)) hY_sm
  have hbound : ∀ ω : Ω, ‖B.innovationTerm lam A t u ω‖ ≤
      C * (S.indicator (fun _ ↦ (1 : ℝ)) ω) * ‖B.reprodY lam A u ω‖ := fun ω ↦ by
    by_cases h : ω ∈ S
    · have h0 : 0 ≤ (B.birthTime u ω).toReal := ENNReal.toReal_nonneg
      have hle_max : (B.birthTime u ω).toReal ≤ max t 0 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans ENNReal.toReal_ofReal'.le
      have hnorm : ‖kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
          (B.nodeType u ω)‖ ≤ C :=
        (norm_kroneckerRow_le _ _).trans (hC _ h0 hle_max)
      rw [innovationTerm, Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    · rw [innovationTerm, Set.indicator_of_notMem h, norm_zero, Set.indicator_of_notMem h,
        mul_zero, zero_mul]
  have hint_Y := B.integrable_reprodY hLaw hlam A u
  have hint_T : Integrable (B.innovationTerm lam A t u) P := by
    refine (hint_Y.norm.const_mul C).mono' hT_sm.aestronglyMeasurable ?_
    filter_upwards with ω
    refine (hbound ω).trans ?_
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, mul_one]
    · rw [Set.indicator_of_notMem h, mul_zero, zero_mul]
      exact mul_nonneg hC_pos.le (norm_nonneg _)
  exact ⟨hint_T, C, hC_pos, hbound⟩

/-- Summability of $\sum_{u \in \mathcal{I}} \mathbf{E}[\|\mathbf{1}_{\{u \in \mathcal{T},\,
S(u) \le t\}} (\exp(\lambda, -S(u)) \otimes \mathsf{e}_{\tau(u)}) Y_u(\lambda)\|]$
(`arXiv:2507.21887v1`, Section 4, lines 988–998). -/
theorem summable_integral_norm_innovation_term {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    Summable fun u : List ℕ ↦
      ∫ ω, ‖{ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
        (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal))
          (B.nodeType u ω') * B.reprodY lam A u ω') ω‖ ∂P := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨C, _, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam t
  let C_Y : ℝ := ∫ ω, ‖B.reprodY lam A [] ω‖ ∂P
  have hle_u : ∀ u : List ℕ,
      ∫ ω, ‖B.innovationTerm lam A t u ω‖ ∂P ≤
        C * C_Y * (P {ω : Ω | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t}).toReal := by
    intro u
    obtain ⟨hint_T, _, _, _⟩ := B.integrable_innovationTerm hLaw hlam A t u
    let S : Set Ω := {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}
    have hS_pref : MeasurableSet[B.prefixNodeSigma u] S := by
      have hEqS : S = {ω' : Ω | B.birthTime u ω' < ⊤} ∩
          {ω' : Ω | B.birthTime u ω' ≤ ENNReal.ofReal t} := by
        ext ω; simp [S, mem_familyTree_iff]
      rw [hEqS]
      exact ((B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iio).inter
        ((B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iic)
    have hS_mΩ : MeasurableSet S := B.prefixNodeSigma_le u S hS_pref
    let f₁ : Ω → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    let f₂ : Ω → ℝ := fun ω ↦ ‖B.reprodY lam A u ω‖
    have hf₁_m : Measurable[B.prefixNodeSigma u] f₁ := measurable_const.indicator hS_pref
    have hf₂_m : Measurable[MeasurableSpace.comap (B.reproduction u) inferInstance] f₂ :=
      continuous_norm.measurable.comp (B.stronglyMeasurable_reprodY_comap lam A u).measurable
    have hind : f₁ ⟂ᵢ[P] f₂ := (IndepFun_iff_Indep _ _ P).mpr
      (indep_of_indep_of_le (B.indep_prefixNodeSigma_reproduction hLaw u) hf₁_m.comap_le
        hf₂_m.comap_le)
    have hf₁_int : Integrable f₁ P := (integrable_const (1 : ℝ)).indicator hS_mΩ
    have hf₂_int : Integrable f₂ P := (B.integrable_reprodY hLaw hlam A u).norm
    have hmul_int : Integrable (fun ω ↦ C * (f₁ ω * f₂ ω)) P :=
      (hind.integrable_mul hf₁_int hf₂_int).const_mul C
    have hmul_eq : ∫ ω, f₁ ω * f₂ ω ∂P = (∫ ω, f₁ ω ∂P) * (∫ ω, f₂ ω ∂P) :=
      hind.integral_fun_mul_eq_mul_integral hf₁_int.aestronglyMeasurable
        hf₂_int.aestronglyMeasurable
    have hf₁_eq : ∫ ω, f₁ ω ∂P = (P S).toReal := by
      rw [integral_indicator hS_mΩ, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have hf₂_eq : ∫ ω, f₂ ω ∂P = C_Y :=
      ((B.identDistrib_reprodY hLaw lam A u).comp continuous_norm.measurable).integral_eq
    have hpt : ∀ ω, ‖B.innovationTerm lam A t u ω‖ ≤ C * (f₁ ω * f₂ ω) := fun ω ↦ by
      by_cases h : ω ∈ S
      · have h0 : 0 ≤ (B.birthTime u ω).toReal := ENNReal.toReal_nonneg
        have hle_max : (B.birthTime u ω).toReal ≤ max t 0 :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans ENNReal.toReal_ofReal'.le
        have hnorm : ‖kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
            (B.nodeType u ω)‖ ≤ C :=
          (norm_kroneckerRow_le _ _).trans (hC _ h0 hle_max)
        rw [innovationTerm, Set.indicator_of_mem h]
        have hf1 : f₁ ω = 1 := Set.indicator_of_mem h _
        rw [hf1, one_mul]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      · rw [innovationTerm, Set.indicator_of_notMem h, norm_zero]
        dsimp [f₁]
        rw [Set.indicator_of_notMem h, zero_mul, mul_zero]
    calc ∫ ω, ‖B.innovationTerm lam A t u ω‖ ∂P
        ≤ ∫ ω, C * (f₁ ω * f₂ ω) ∂P := integral_mono hint_T.norm hmul_int hpt
      _ = C * ((∫ ω, f₁ ω ∂P) * (∫ ω, f₂ ω ∂P)) := by rw [integral_const_mul, hmul_eq]
      _ = C * C_Y * (P S).toReal := by rw [hf₁_eq, hf₂_eq]; ring
  have htsum_P : ∑' u : List ℕ,
      P {ω : Ω | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t} < ⊤ := by
    have hmeas : ∀ u : List ℕ,
        MeasurableSet {ω : Ω | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t} := by
      intro u
      have hEq : {ω : Ω | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t} =
          {ω : Ω | B.birthTime u ω < ⊤} ∩ {ω : Ω | B.birthTime u ω ≤ ENNReal.ofReal t} := by
        ext ω; simp [mem_familyTree_iff]
      rw [hEq]
      exact ((B.measurable_birthTime u) measurableSet_Iio).inter
        ((B.measurable_birthTime u) measurableSet_Iic)
    have hlt := B.lintegral_countBirths_le_lt_top hLaw hA2 t
    have hswap : ∫⁻ ω, ∑' u : List ℕ,
        {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ∂P =
        ∑' u : List ℕ, ∫⁻ ω,
          {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
            (1 : Ω → ℝ≥0∞) ω ∂P :=
      lintegral_tsum fun u ↦ (measurable_const.indicator (hmeas u)).aemeasurable
    rw [hswap] at hlt
    have hterm_eq : ∀ u : List ℕ, ∫⁻ ω,
        {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
          (1 : Ω → ℝ≥0∞) ω ∂P =
        P {ω : Ω | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t} :=
      fun u ↦ lintegral_indicator_one (hmeas u)
    simp_rw [hterm_eq] at hlt
    exact hlt
  have hsumm_nn : Summable fun u : List ℕ ↦
      (P {ω : Ω | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t}).toReal :=
    ENNReal.summable_toReal htsum_P.ne
  exact Summable.of_nonneg_of_le (fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    hle_u (hsumm_nn.mul_left (C * C_Y))

/-- Integrability of `B.nermanInnovationSum lam A t` under **(A2)**
(`arXiv:2507.21887v1`, Section 4, lines 987–998). -/
theorem integrable_nermanInnovationSum {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    Integrable (B.nermanInnovationSum lam A t) P := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  by_cases ht : 0 ≤ t
  · have hanc_sm : StronglyMeasurable (fun ω ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A) := by
      refine stronglyMeasurable_matrix_of_apply fun r j ↦ ?_
      exact ((Measurable.of_discrete (f := fun i : Fin p ↦
        (kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) i * stackPoleMatrices A) r j)).comp
          B.measurable_ancestorType).stronglyMeasurable
    have hanc_int : Integrable (fun ω ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
          stackPoleMatrices A) P :=
      Integrable.of_bound hanc_sm.aestronglyMeasurable
        (‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * ‖stackPoleMatrices A‖)
        (Eventually.of_forall fun ω ↦ (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (norm_kroneckerRow_le 1 (B.ancestorType ω))
            (norm_nonneg _)))
    have htsum_int : Integrable (fun ω ↦ ∑' u : List ℕ, B.innovationTerm lam A t u ω) P :=
      integrable_tsum_of_summable_integral_norm
        (fun u ↦ (B.integrable_innovationTerm hLaw hlam A t u).1)
        (B.summable_integral_norm_innovation_term hLaw hA2 hlam A t)
    have hEq : B.nermanInnovationSum lam A t = fun ω ↦
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A +
          ∑' u : List ℕ, B.innovationTerm lam A t u ω := by
      ext ω r j
      rw [nermanInnovationSum_def]
      simp only [ht, ↓reduceIte]
      rfl
    rw [hEq]
    exact hanc_int.add htsum_int
  · have hEq : B.nermanInnovationSum lam A t = 0 := by
      ext ω r j
      rw [nermanInnovationSum_def]
      simp only [ht, ↓reduceIte, Pi.zero_apply, Matrix.zero_apply]
    rw [hEq]; exact integrable_zero _ _ _

/-- Integrability of `B.nermanMartingale lam A t` under **(A2)**. -/
theorem integrable_nermanMartingale {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    Integrable (B.nermanMartingale lam A t) P :=
  (B.integrable_nermanInnovationSum hLaw hA2 hlam A t).congr
    (B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hlam A t).symm

/-- Integrability of `B.nermanComingSum lam A t` under **(A2)**. -/
theorem integrable_nermanComingSum {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) :
    Integrable (B.nermanComingSum lam A t) P :=
  (B.integrable_nermanInnovationSum hLaw hA2 hlam A t).congr
    (B.nermanComingSum_ae_eq_nermanInnovationSum hLaw hA2 hlam A t).symm

/-! ### 2. Dynkin $\pi$-$\lambda$ Martingale Property & Theorem 2.1 -/

/-- **Dynkin $\pi$-$\lambda$ increment orthogonality** (`arXiv:2507.21887v1`, Section 4,
lines 1000–1016): for every $0 \le s \le t$ and every $E \in \mathcal{F}_s$,
$\int_E (W_t(\lambda) - W_s(\lambda))\,\mathrm{d}P = 0$. -/
theorem setIntegral_nermanInnovationSum_sub_eq_zero {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) {s t : ℝ≥0} (hst : s ≤ t)
    {E : Set Ω} (hE : MeasurableSet[B.cmjFiltration s] E) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω in E, (B.nermanInnovationSum lam A (t : ℝ) ω -
        B.nermanInnovationSum lam A (s : ℝ) ω) ∂P = 0 := by
  classical
  intro A
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  let D : List ℕ → Ω → Matrix (Fin k) (Fin p) ℂ := fun u ω ↦
    {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧ B.birthTime u ω' ≤ (t : ℝ≥0∞)}.indicator
      (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
        B.reprodY lam A u ω') ω
  have hD_eq : ∀ u : List ℕ, ∀ ω : Ω,
      D u ω = B.innovationTerm lam A (t : ℝ) u ω - B.innovationTerm lam A (s : ℝ) u ω := by
    intro u ω
    by_cases hgt : (s : ℝ≥0∞) < B.birthTime u ω
    · by_cases hle : B.birthTime u ω ≤ (t : ℝ≥0∞)
      · have hfam : u ∈ B.familyTree ω :=
          (B.mem_familyTree_iff).mpr (lt_of_le_of_lt hle ENNReal.coe_lt_top)
        have h1 : ω ∈ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
            B.birthTime u ω' ≤ (t : ℝ≥0∞)} := ⟨hgt, hle⟩
        have h2 : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧
            B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := by
          rw [ENNReal.ofReal_coe_nnreal]; exact ⟨hfam, hle⟩
        have h3 : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
            B.birthTime u ω' ≤ ENNReal.ofReal (s : ℝ)} := by
          rw [Set.mem_ofPred_eq, ENNReal.ofReal_coe_nnreal]
          exact fun h ↦ not_le.mpr hgt h.2
        dsimp [D, innovationTerm]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3, sub_zero]
      · have h1 : ω ∉ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
            B.birthTime u ω' ≤ (t : ℝ≥0∞)} := fun h ↦ hle h.2
        have h2 : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
            B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := by
          rw [Set.mem_ofPred_eq, ENNReal.ofReal_coe_nnreal]
          exact fun h ↦ hle h.2
        have h3 : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
            B.birthTime u ω' ≤ ENNReal.ofReal (s : ℝ)} := by
          rw [Set.mem_ofPred_eq, ENNReal.ofReal_coe_nnreal]
          exact fun h ↦ not_le.mpr hgt h.2
        dsimp [D, innovationTerm]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          sub_self]
    · have hle_s : B.birthTime u ω ≤ (s : ℝ≥0∞) := not_lt.mp hgt
      have hle_t : B.birthTime u ω ≤ (t : ℝ≥0∞) := hle_s.trans (ENNReal.coe_le_coe.mpr hst)
      have hfam : u ∈ B.familyTree ω :=
        (B.mem_familyTree_iff).mpr (lt_of_le_of_lt hle_s ENNReal.coe_lt_top)
      have h1 : ω ∉ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
          B.birthTime u ω' ≤ (t : ℝ≥0∞)} := fun h ↦ hgt h.1
      have h2 : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧
          B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := by
        rw [ENNReal.ofReal_coe_nnreal]; exact ⟨hfam, hle_t⟩
      have h3 : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧
          B.birthTime u ω' ≤ ENNReal.ofReal (s : ℝ)} := by
        rw [ENNReal.ofReal_coe_nnreal]; exact ⟨hfam, hle_s⟩
      dsimp [D, innovationTerm]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3, sub_self]
  have hD_int : ∀ u : List ℕ, Integrable (D u) P := fun u ↦ by
    have hfn : D u = fun ω ↦
        B.innovationTerm lam A (t : ℝ) u ω - B.innovationTerm lam A (s : ℝ) u ω :=
      funext (hD_eq u)
    rw [hfn]
    exact (B.integrable_innovationTerm hLaw hlam A (t : ℝ) u).1.sub
      (B.integrable_innovationTerm hLaw hlam A (s : ℝ) u).1
  have hD_sum : Summable fun u : List ℕ ↦ ∫ ω, ‖D u ω‖ ∂P := by
    have hnorm_le : ∀ u : List ℕ, ∫ ω, ‖D u ω‖ ∂P ≤
        (∫ ω, ‖B.innovationTerm lam A (t : ℝ) u ω‖ ∂P) +
          ∫ ω, ‖B.innovationTerm lam A (s : ℝ) u ω‖ ∂P := fun u ↦ by
      have ht_int := (B.integrable_innovationTerm hLaw hlam A (t : ℝ) u).1
      have hs_int := (B.integrable_innovationTerm hLaw hlam A (s : ℝ) u).1
      rw [← integral_add ht_int.norm hs_int.norm]
      refine integral_mono (hD_int u).norm (ht_int.norm.add hs_int.norm) fun ω ↦ ?_
      rw [hD_eq u ω]
      exact norm_sub_le _ _
    exact Summable.of_nonneg_of_le (fun u ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hnorm_le ((B.summable_integral_norm_innovation_term hLaw hA2 hlam A (t : ℝ)).add
        (B.summable_integral_norm_innovation_term hLaw hA2 hlam A (s : ℝ)))
  have hsum_ae : (fun ω ↦ B.nermanInnovationSum lam A (t : ℝ) ω -
        B.nermanInnovationSum lam A (s : ℝ) ω) =ᵐ[P] fun ω ↦ ∑' u : List ℕ, D u ω := by
    filter_upwards [B.ae_finite_birthTime_le hLaw hA2 (t : ℝ)] with ω hfin
    have hsub_s : {u : List ℕ | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal (s : ℝ)} ⊆
        {u : List ℕ | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal (t : ℝ)} := by
      intro u hu
      exact ⟨hu.1, hu.2.trans (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr hst))⟩
    have hsumm_t : Summable fun u : List ℕ ↦ B.innovationTerm lam A (t : ℝ) u ω := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun u hu ↦ ?_
      have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
          B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := hfin.mem_toFinset.not.mp hu
      dsimp [innovationTerm]; rw [Set.indicator_of_notMem hnot]
    have hsumm_s : Summable fun u : List ℕ ↦ B.innovationTerm lam A (s : ℝ) u ω := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun u hu ↦ ?_
      have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
          B.birthTime u ω' ≤ ENNReal.ofReal (s : ℝ)} :=
        fun h ↦ hfin.mem_toFinset.not.mp hu (hsub_s h)
      dsimp [innovationTerm]; rw [Set.indicator_of_notMem hnot]
    rw [nermanInnovationSum_def, nermanInnovationSum_def]
    simp only [t.coe_nonneg, s.coe_nonneg, ↓reduceIte]
    change (kroneckerRow 1 (B.ancestorType ω) * stackPoleMatrices A +
        ∑' u : List ℕ, B.innovationTerm lam A (t : ℝ) u ω) -
      (kroneckerRow 1 (B.ancestorType ω) * stackPoleMatrices A +
        ∑' u : List ℕ, B.innovationTerm lam A (s : ℝ) u ω) = ∑' u : List ℕ, D u ω
    rw [add_sub_add_left_eq_sub, ← hsumm_t.tsum_sub hsumm_s]
    exact tsum_congr fun u ↦ (hD_eq u ω).symm
  have hE_mΩ : MeasurableSet E := B.cmjFiltration.le s E hE
  have hint_ae : ∫ ω in E, (B.nermanInnovationSum lam A (t : ℝ) ω -
        B.nermanInnovationSum lam A (s : ℝ) ω) ∂P =
      ∫ ω in E, ∑' u : List ℕ, D u ω ∂P :=
    setIntegral_congr_ae hE_mΩ (hsum_ae.mono fun _ h _ ↦ h)
  have hD_sum_E : Summable fun u : List ℕ ↦ ∫ ω in E, ‖D u ω‖ ∂P :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun u ↦ integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hD_int u).norm) hD_sum
  have hswap : ∫ ω in E, ∑' u : List ℕ, D u ω ∂P = ∑' u : List ℕ, ∫ ω in E, D u ω ∂P :=
    integral_tsum_of_summable_integral_norm (fun u ↦ (hD_int u).integrableOn) hD_sum_E
  obtain ⟨C, _, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam (t : ℝ)
  have hpi_zero : ∀ u : List ℕ, ∀ F : Set Ω, F ∈ B.cmjPiSystem s → ∫ ω in F, D u ω ∂P = 0 := by
    intro u F hF
    rcases B.cmjPiSystem_indep_or_disjoint_of_birthTime_gt hLaw s t u hF with
      hdisj | ⟨S, _, _, hF_S, hI_S, hbt_S, hnt_S, hind⟩
    · refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
      have hnot : ω ∉ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
          B.birthTime u ω' ≤ (t : ℝ≥0∞)} := fun h ↦ by
        have hmem : ω ∈ F ∩ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
            B.birthTime u ω' ≤ (t : ℝ≥0∞)} := ⟨hω, h⟩
        rw [hdisj] at hmem
        exact hmem
      dsimp [D]
      exact Set.indicator_of_notMem hnot _
    · let M : Ω → Matrix (Fin k) (Fin k × Fin p) ℂ :=
        (F ∩ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
          B.birthTime u ω' ≤ (t : ℝ≥0∞)}).indicator
          (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω'))
      have hM_sm : StronglyMeasurable[B.reproSetSigma S] M :=
        (B.stronglyMeasurable_kroneckerRow_expMatrix u k lam hbt_S hnt_S).indicator
          (hF_S.inter hI_S)
      have hM_bdd : ∀ ω, ‖M ω‖ ≤ max C 0 := fun ω ↦ by
        dsimp [M]
        by_cases hω : ω ∈ F ∩ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
            B.birthTime u ω' ≤ (t : ℝ≥0∞)}
        · rw [Set.indicator_of_mem hω]
          have h0 : 0 ≤ (B.birthTime u ω).toReal := ENNReal.toReal_nonneg
          have hle_max : (B.birthTime u ω).toReal ≤ max (t : ℝ) 0 := by
            have hle_r : B.birthTime u ω ≤ ENNReal.ofReal (t : ℝ) := by
              rw [ENNReal.ofReal_coe_nnreal]; exact hω.2.2
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_r).trans ENNReal.toReal_ofReal'.le
          exact ((norm_kroneckerRow_le _ _).trans (hC _ h0 hle_max)).trans (le_max_left C 0)
        · rw [Set.indicator_of_notMem hω, norm_zero]; exact le_max_right C 0
      have hMY0 := (B.integral_mul_reprodY_eq_zero_of_indep hLaw hA2 hlam hdet0 u
        (B.reproSetSigma_le S) hind hM_sm hM_bdd).2
      have hEq : (fun ω ↦ M ω * B.reprodY lam A u ω) = F.indicator (D u) := by
        ext ω r j
        by_cases hωF : ω ∈ F
        · by_cases hωI : (s : ℝ≥0∞) < B.birthTime u ω ∧ B.birthTime u ω ≤ (t : ℝ≥0∞)
          · have h1 : ω ∈ F ∩ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
                B.birthTime u ω' ≤ (t : ℝ≥0∞)} := ⟨hωF, hωI⟩
            dsimp [M, D]
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem hωF, Set.indicator_of_mem hωI]
          · have h1 : ω ∉ F ∩ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
                B.birthTime u ω' ≤ (t : ℝ≥0∞)} := fun h ↦ hωI h.2
            dsimp [M, D]
            rw [Set.indicator_of_notMem h1, Matrix.zero_mul, Set.indicator_of_mem hωF,
              Set.indicator_of_notMem hωI]
        · have h1 : ω ∉ F ∩ {ω' : Ω | (s : ℝ≥0∞) < B.birthTime u ω' ∧
              B.birthTime u ω' ≤ (t : ℝ≥0∞)} := fun h ↦ hωF h.1
          dsimp [M]
          rw [Set.indicator_of_notMem h1, Matrix.zero_mul, Set.indicator_of_notMem hωF]
      rw [hEq, integral_indicator (B.reproSetSigma_le S F hF_S)] at hMY0
      exact hMY0
  have hterm_zero : ∀ u : List ℕ, ∫ ω in E, D u ω ∂P = 0 := by
    intro u
    have huniv : ∫ ω, D u ω ∂P = 0 := by
      simpa using hpi_zero u Set.univ (B.mem_cmjPiSystem_univ s)
    refine MeasurableSpace.induction_on_inter
      (m := B.cmjFiltration s) (s := B.cmjPiSystem s)
      (C := fun F _ ↦ ∫ ω in F, D u ω ∂P = 0)
      (B.cmjFiltration_eq_generateFrom_cmjPiSystem s)
      (B.isPiSystem_cmjPiSystem s)
      (by simp)
      (fun F hF ↦ hpi_zero u F hF)
      (fun F hFm hF0 ↦ by
        rw [setIntegral_compl ((B.cmjFiltration.le s) F hFm) (hD_int u), huniv, hF0, sub_self])
      (fun f hdisj hfm hf0 ↦ by
        rw [integral_iUnion (fun i ↦ (B.cmjFiltration.le s) (f i) (hfm i)) hdisj
          (hD_int u).integrableOn]
        simp_rw [hf0, tsum_zero])
      E hE
  rw [hint_ae, hswap]
  simp_rw [hterm_zero, tsum_zero]

/-- **Theorem 2.1 (`\label{Thm: martingale}`, `arXiv:2507.21887v1`, lines 691–705)**:
Under Standing Assumption **(A2)** (which automatically implies **(A1)** by
`hasSubcriticalInstantOffspring_of_isMalthusianParameter`), for every
$\lambda \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ satisfying
$\det(\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(\lambda)) = 0$, the matrix-valued process
$(W_t(\lambda))_{t \ge 0}$ is a martingale with respect to $(\mathcal{F}_t)_{t \ge 0}$. -/
theorem thm_martingale {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    Martingale (fun t : ℝ≥0 ↦ B.nermanMartingale lam A (t : ℝ)) B.cmjFiltration P := by
  intro A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have _ : B.HasSubcriticalInstantOffspring P :=
    B.hasSubcriticalInstantOffspring_of_isMalthusianParameter hA2
  have hM_innov : Martingale (fun t : ℝ≥0 ↦ B.nermanInnovationSum lam A (t : ℝ))
      B.cmjFiltration P := by
    refine ⟨B.stronglyAdapted_nermanInnovationSum lam A, fun s t hst ↦ ?_⟩
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (B.cmjFiltration.le s)
      (B.integrable_nermanInnovationSum hLaw hA2 hlam A (t : ℝ))
      (fun E _ _ ↦ (B.integrable_nermanInnovationSum hLaw hA2 hlam A (s : ℝ)).integrableOn)
      (fun E hE _ ↦ ?_)
      (B.stronglyAdapted_nermanInnovationSum lam A s).aestronglyMeasurable
    have h0 := B.setIntegral_nermanInnovationSum_sub_eq_zero hLaw hA2 hlam hdet0 hst hE
    dsimp only at h0
    rw [integral_sub
        (B.integrable_nermanInnovationSum hLaw hA2 hlam A (t : ℝ)).integrableOn
        (B.integrable_nermanInnovationSum hLaw hA2 hlam A (s : ℝ)).integrableOn,
      sub_eq_zero] at h0
    exact h0.symm
  exact hM_innov.congr (B.stronglyAdapted_nermanMartingale lam A)
    (fun t ↦ (B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hlam A (t : ℝ)).symm)

/-- **Repaired conditional expectation identity (2.16)** (`arXiv:2507.21887v1`, Theorem 2.1,
Eq. (2.16), line 696): for every $t \ge 0$,
$\mathbf{E}[W_t(\lambda) \mid \tau(\varnothing)] = (\mathbf{I}_{\mathtt{k}_\lambda} \otimes
\mathsf{e}_{\tau(\varnothing)}) \vec{\mathbf{A}}_\lambda$ $P$-a.s. -/
theorem condExp_nermanMartingale_ancestorSigma {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (t : ℝ≥0) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    P[B.nermanMartingale lam A (t : ℝ) | B.ancestorSigma] =ᵐ[P]
      fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A := by
  intro k A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  let W0 : Ω → Matrix (Fin k) (Fin p) ℂ := fun ω ↦
    kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A
  have hanc0 : Measurable[B.ancestorSigma] B.ancestorType := by
    rw [B.ancestorSigma_def]; exact comap_measurable B.ancestorType
  have hK_sm : StronglyMeasurable[B.ancestorSigma]
      (fun ω ↦ kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω)) := by
    refine stronglyMeasurable_matrix_of_apply fun r ⟨l, i⟩ ↦ ?_
    exact ((Measurable.of_discrete (f := fun q : Fin p ↦
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) q r (l, i))).comp hanc0).stronglyMeasurable
  have hW0_sm : StronglyMeasurable[B.ancestorSigma] W0 :=
    stronglyMeasurable_matrix_mul hK_sm stronglyMeasurable_const
  have hW0_int : Integrable W0 P :=
    Integrable.of_bound (hW0_sm.mono B.ancestorSigma_le).aestronglyMeasurable
      (‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ * ‖stackPoleMatrices A‖)
      (Eventually.of_forall fun ω ↦ (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (norm_kroneckerRow_le 1 (B.ancestorType ω)) (norm_nonneg _)))
  obtain ⟨C, _, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam (t : ℝ)
  have hW_innov_cond : P[B.nermanInnovationSum lam A (t : ℝ) | B.ancestorSigma] =ᵐ[P] W0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq B.ancestorSigma_le
      (B.integrable_nermanInnovationSum hLaw hA2 hlam A (t : ℝ))
      (fun _ _ _ ↦ hW0_int.integrableOn) (fun E hE _ ↦ ?_)
      hW0_sm.aestronglyMeasurable
    have hE_mΩ : MeasurableSet E := B.ancestorSigma_le E hE
    have hdiff_eq : (fun ω ↦ B.nermanInnovationSum lam A (t : ℝ) ω - W0 ω) =
        fun ω ↦ ∑' u : List ℕ, B.innovationTerm lam A (t : ℝ) u ω := by
      ext ω r j
      rw [nermanInnovationSum_def]
      simp only [t.coe_nonneg, ↓reduceIte]
      change (W0 ω + ∑' u : List ℕ, B.innovationTerm lam A (t : ℝ) u ω - W0 ω) r j = _
      rw [add_sub_cancel_left]
    have hsum_E : Summable fun u : List ℕ ↦
        ∫ ω in E, ‖B.innovationTerm lam A (t : ℝ) u ω‖ ∂P :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun u ↦ integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (B.integrable_innovationTerm hLaw hlam A (t : ℝ) u).1.norm)
        (B.summable_integral_norm_innovation_term hLaw hA2 hlam A (t : ℝ))
    have hswap : ∫ ω in E, ∑' u : List ℕ, B.innovationTerm lam A (t : ℝ) u ω ∂P =
        ∑' u : List ℕ, ∫ ω in E, B.innovationTerm lam A (t : ℝ) u ω ∂P :=
      integral_tsum_of_summable_integral_norm
        (fun u ↦ (B.integrable_innovationTerm hLaw hlam A (t : ℝ) u).1.integrableOn) hsum_E
    have hu_zero : ∀ u : List ℕ, ∫ ω in E, B.innovationTerm lam A (t : ℝ) u ω ∂P = 0 := by
      intro u
      have hanc_pref : B.ancestorSigma ≤ B.prefixNodeSigma u := by
        rw [prefixNodeSigma_def, reproSetSigma_def]; exact le_sup_left
      let S_u : Set Ω :=
        {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)}
      have hS_pref : MeasurableSet[B.prefixNodeSigma u] S_u := by
        have hEqS : S_u = {ω' : Ω | B.birthTime u ω' < ⊤} ∩
            {ω' : Ω | B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := by
          ext ω; simp [S_u, mem_familyTree_iff]
        rw [hEqS]
        exact ((B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iio).inter
          ((B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iic)
      let M : Ω → Matrix (Fin k) (Fin k × Fin p) ℂ :=
        (E ∩ S_u).indicator
          (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω'))
      have hM_sm : StronglyMeasurable[B.prefixNodeSigma u] M :=
        (B.stronglyMeasurable_kroneckerRow_expMatrix u k lam
          (B.measurable_birthTime_prefixNodeSigma u)
          (B.measurable_nodeType_prefixNodeSigma u)).indicator
          ((hanc_pref E hE).inter hS_pref)
      have hM_bdd : ∀ ω, ‖M ω‖ ≤ max C 0 := fun ω ↦ by
        dsimp [M]
        by_cases hω : ω ∈ E ∩ S_u
        · rw [Set.indicator_of_mem hω]
          have h0 : 0 ≤ (B.birthTime u ω).toReal := ENNReal.toReal_nonneg
          have hle_max : (B.birthTime u ω).toReal ≤ max (t : ℝ) 0 :=
            (ENNReal.toReal_mono ENNReal.ofReal_ne_top hω.2.2).trans ENNReal.toReal_ofReal'.le
          exact ((norm_kroneckerRow_le _ _).trans (hC _ h0 hle_max)).trans (le_max_left C 0)
        · rw [Set.indicator_of_notMem hω, norm_zero]; exact le_max_right C 0
      have hMY0 := (B.integral_mul_reprodY_eq_zero_of_indep hLaw hA2 hlam hdet0 u
        (B.prefixNodeSigma_le u) (B.indep_prefixNodeSigma_reproduction hLaw u) hM_sm hM_bdd).2
      have hEq : (fun ω ↦ M ω * B.reprodY lam A u ω) =
          E.indicator (B.innovationTerm lam A (t : ℝ) u) := by
        ext ω r j
        by_cases hωE : ω ∈ E
        · by_cases hωS : ω ∈ S_u
          · have h1 : ω ∈ E ∩ S_u := ⟨hωE, hωS⟩
            have hS : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧
                B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := hωS
            dsimp [M]
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem hωE, innovationTerm_apply,
              Set.indicator_of_mem hS]
          · have h1 : ω ∉ E ∩ S_u := fun h ↦ hωS h.2
            have hS : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧
                B.birthTime u ω' ≤ ENNReal.ofReal (t : ℝ)} := hωS
            dsimp [M]
            rw [Set.indicator_of_notMem h1, Matrix.zero_mul, Set.indicator_of_mem hωE,
              innovationTerm_apply, Set.indicator_of_notMem hS]
        · have h1 : ω ∉ E ∩ S_u := fun h ↦ hωE h.1
          dsimp [M]
          rw [Set.indicator_of_notMem h1, Matrix.zero_mul, Set.indicator_of_notMem hωE]
      rw [hEq, integral_indicator hE_mΩ] at hMY0
      exact hMY0
    have hdiff0 : ∫ ω in E, (B.nermanInnovationSum lam A (t : ℝ) ω - W0 ω) ∂P = 0 := by
      rw [hdiff_eq, hswap]
      simp_rw [hu_zero, tsum_zero]
    rw [integral_sub
        (B.integrable_nermanInnovationSum hLaw hA2 hlam A (t : ℝ)).integrableOn
        hW0_int.integrableOn,
      sub_eq_zero] at hdiff0
    exact hdiff0.symm
  exact (condExp_congr_ae
    (B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hlam A (t : ℝ))).trans hW_innov_cond

/-- Unconditional expectation identity for `B.nermanMartingale`:
$\mathbf{E}[W_t(\lambda)] = \mathbf{E}[(\mathbf{I}_{\mathtt{k}_\lambda} \otimes
\mathsf{e}_{\tau(\varnothing)}) \vec{\mathbf{A}}_\lambda]$. -/
theorem integral_nermanMartingale_eq {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (t : ℝ≥0) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω, B.nermanMartingale lam A (t : ℝ) ω ∂P =
      ∫ ω, kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A ∂P := by
  intro k A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hcond := B.condExp_nermanMartingale_ancestorSigma hLaw hA2 hlam hdet0 t
  rw [← integral_condExp B.ancestorSigma_le]
  exact integral_congr_ae hcond

/-- Unconditional expectation identity for `B.nermanInnovationSum`. -/
theorem integral_nermanInnovationSum_eq {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0) (t : ℝ≥0) :
    let k := resolventPoleOrder (B.laplaceMatrix P) lam
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω, B.nermanInnovationSum lam A (t : ℝ) ω ∂P =
      ∫ ω, kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) *
        stackPoleMatrices A ∂P := by
  intro k A
  rw [← integral_congr_ae
    (B.nermanMartingale_ae_eq_nermanInnovationSum hLaw hA2 hlam A (t : ℝ))]
  exact B.integral_nermanMartingale_eq hLaw hA2 hlam hdet0 t

/-! ### 3. Remark 2.2 and the $t = 0$ Evaluation Identity -/

/-- Classical scalar Nerman martingale $V_t = \sum_{u \in \mathcal{C}_t} v_{\tau(u)} e^{-\alpha
S(u)}$ (`arXiv:2507.21887v1`, Remark 2.2, line 713). -/
def classicalNermanMartingale (v : Fin p → ℝ) (α t : ℝ) (ω : Ω) : ℝ :=
  if 0 ≤ t then
    ∑' w : List ℕ,
      {ω' : Ω | w ∈ B.comingGeneration t ω'}.indicator
        (fun ω' ↦ v (B.nodeType w ω') * Real.exp (-α * (B.birthTime w ω').toReal)) ω
  else 0

theorem classicalNermanMartingale_def (v : Fin p → ℝ) (α t : ℝ) (ω : Ω) :
    B.classicalNermanMartingale v α t ω =
      if 0 ≤ t then
        ∑' w : List ℕ,
          {ω' : Ω | w ∈ B.comingGeneration t ω'}.indicator
            (fun ω' ↦ v (B.nodeType w ω') * Real.exp (-α * (B.birthTime w ω').toReal)) ω
      else 0 := by rfl

/-- **Remark 2.2** (`arXiv:2507.21887v1`, lines 709–736):
under `[NeZero p]`, **(A2)** with $\alpha \in \mathrm{int}\,\mathcal{D}(\mathcal{L}
\boldsymbol{\mu})$, and primitivity of $\mathcal{L}\boldsymbol{\mu}(\alpha)$, the pole order at
$\alpha$ is $\mathtt{k}_\alpha = 1$, $A_{\alpha, 1} = a\,\mathbf{v}\mathbf{w}$ for the normalized
positive Perron eigenvectors $\mathbf{v}, \mathbf{w}$ ($\mathbf{w} \cdot \mathbf{v} = 1$), and
$W_t(\alpha)_{0, j} = a\, V_t\, w_j$ $P$-a.s. for every $t \ge 0$ and $j \in [p]$. -/
theorem remark_2_2_martingale_eq_classical [NeZero p] {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    (hdom : (α : ℂ) ∈ interior (B.laplaceDomain P))
    (hPrim : (B.laplaceRealMatrix P α).IsPrimitive) :
    resolventPoleOrder (B.laplaceMatrix P) (α : ℂ) = 1 ∧
      ∃ (v w : Fin p → ℝ) (a : ℝ),
      (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
      B.laplaceRealMatrix P α *ᵥ v = v ∧ w ᵥ* B.laplaceRealMatrix P α = w ∧
      (∀ hk_pos : 0 < resolventPoleOrder (B.laplaceMatrix P) (α : ℂ),
        resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ) ⟨0, hk_pos⟩ =
          (a : ℂ) • (Matrix.vecMulVec v w).map Complex.ofReal) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ hk_pos : 0 < resolventPoleOrder (B.laplaceMatrix P) (α : ℂ),
        ∀ j : Fin p,
          B.nermanMartingale (α : ℂ) (resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ))
              (t : ℝ) ω ⟨0, hk_pos⟩ j =
            (a : ℂ) * (B.classicalNermanMartingale v α (t : ℝ) ω : ℂ) * (w j : ℂ) := by
  have hA1 := B.hasSubcriticalInstantOffspring_of_isMalthusianParameter hA2
  obtain ⟨_, _, hk1, v, w, a, hv_pos, hw_pos, hwv, hMv, hwM, hA_eq⟩ :=
    B.remark_2_2_primitive_pole hA1 hA2 hdom hPrim
  refine ⟨hk1, v, w, a, hv_pos, hw_pos, hwv, hMv, hwM, hA_eq, fun t ↦ ?_⟩
  let A := resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ)
  let k := resolventPoleOrder (B.laplaceMatrix P) (α : ℂ)
  have hk_pos : 0 < k := by omega
  have hA0 : A ⟨0, hk_pos⟩ = (a : ℂ) • (Matrix.vecMulVec v w).map Complex.ofReal := hA_eq hk_pos
  have hEq_W : B.nermanMartingale (α : ℂ) A (t : ℝ) =ᵐ[P]
      B.nermanComingSum (α : ℂ) A (t : ℝ) :=
    B.nermanMartingale_ae_eq_nermanComingSum hLaw hA2 hdom A (t : ℝ)
  filter_upwards [hEq_W, B.ae_lintegral_offspringPointProcess_lt_top hLaw k hdom,
    B.ae_finite_birthTime_le hLaw hA2 (t : ℝ)] with ω hW_eq hlint hfin
  intro hk_pos' j
  have hidx : (⟨0, hk_pos'⟩ : Fin k) = ⟨0, hk_pos⟩ := Fin.ext rfl
  rw [hidx, hW_eq]
  have hcome_all := B.hasSum_nermanComingSum_of_finite (α : ℂ) A (t : ℝ) t.coe_nonneg ω hlint hfin
  have hterm_val : ∀ (u : List ℕ) (b : Fin p),
      ({ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦ kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime u ω').toReal))
            (B.nodeType u ω') * stackPoleMatrices A) ω) ⟨0, hk_pos⟩ b =
        (a : ℂ) * ((({ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦ v (B.nodeType u ω') * Real.exp (-α * (B.birthTime u ω').toReal)) ω : ℝ) : ℂ)) *
          (w b : ℂ) := by
    intro u b
    by_cases h : u ∈ B.comingGeneration (t : ℝ) ω
    · have hmem : ω ∈ {ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'} := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, kroneckerRow_mul_apply]
      have huniq : Finset.univ.sum (fun m : Fin k ↦
          expMatrix k (α : ℂ) (-(B.birthTime u ω).toReal) ⟨0, hk_pos⟩ m *
            stackPoleMatrices A (m, B.nodeType u ω) b) =
          expMatrix k (α : ℂ) (-(B.birthTime u ω).toReal) ⟨0, hk_pos⟩ ⟨0, hk_pos⟩ *
            A ⟨0, hk_pos⟩ (B.nodeType u ω) b := by
        rw [Finset.sum_eq_single ⟨0, hk_pos⟩]
        · rw [stackPoleMatrices_apply]
        · intro m _ hm
          exfalso; apply hm; ext; have := m.2; omega
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [huniq, expMatrix_apply_of_le (α : ℂ) (-(B.birthTime u ω).toReal) (le_refl 0),
        Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, hA0,
        Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.vecMulVec_apply]
      push_cast
      rw [mul_neg, ← neg_mul]
      ring
    · have hnot : ω ∉ {ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'} := h
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]
      simp
  by_cases ha : a = 0
  · have hW0 : B.nermanComingSum (α : ℂ) A (t : ℝ) ω ⟨0, hk_pos⟩ j = 0 := by
      have hs0 := (hasSum_matrix_iff.mp hcome_all) ⟨0, hk_pos⟩ j
      have hfn0 : (fun _ : List ℕ ↦ (0 : ℂ)) = fun u ↦
          ({ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
            (fun ω' ↦ kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime u ω').toReal))
              (B.nodeType u ω') * stackPoleMatrices A) ω) ⟨0, hk_pos⟩ j := by
        ext u; rw [hterm_val u j, ha]; simp
      rw [← hfn0] at hs0
      exact hs0.unique hasSum_zero
    rw [hW0, ha]; simp
  · have haw0 : (a : ℂ) * (w 0 : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) (Complex.ofReal_ne_zero.mpr (hw_pos 0).ne')
    have hs0 := (hasSum_matrix_iff.mp hcome_all) ⟨0, hk_pos⟩ 0
    have hV_c : HasSum (fun u : List ℕ ↦
        (({ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦ v (B.nodeType u ω') * Real.exp (-α * (B.birthTime u ω').toReal)) ω : ℝ) : ℂ))
        (B.nermanComingSum (α : ℂ) A (t : ℝ) ω ⟨0, hk_pos⟩ 0 / ((a : ℂ) * (w 0 : ℂ))) := by
      have hs_div := hs0.div_const ((a : ℂ) * (w 0 : ℂ))
      refine hs_div.congr_fun fun u ↦ ?_
      rw [hterm_val u 0, mul_assoc, mul_comm ((_ : ℝ) : ℂ) (w 0 : ℂ), ← mul_assoc,
        mul_div_cancel_left₀ _ haw0]
    have hV_re : HasSum (fun u : List ℕ ↦
        {ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦ v (B.nodeType u ω') * Real.exp (-α * (B.birthTime u ω').toReal)) ω)
        ((B.nermanComingSum (α : ℂ) A (t : ℝ) ω ⟨0, hk_pos⟩ 0 /
          ((a : ℂ) * (w 0 : ℂ))).re) :=
      (hV_c.map Complex.reCLM Complex.reCLM.continuous).congr_fun fun u ↦ by simp
    have hV_tsum : (B.classicalNermanMartingale v α (t : ℝ) ω : ℂ) =
        ((B.nermanComingSum (α : ℂ) A (t : ℝ) ω ⟨0, hk_pos⟩ 0 /
          ((a : ℂ) * (w 0 : ℂ))).re : ℂ) := by
      rw [classicalNermanMartingale_def]
      simp only [t.coe_nonneg, ↓reduceIte]
      exact congrArg Complex.ofReal hV_re.tsum_eq
    have hV_has_c : HasSum (fun u : List ℕ ↦
        (({ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦ v (B.nodeType u ω') * Real.exp (-α * (B.birthTime u ω').toReal)) ω : ℝ) : ℂ))
        (B.classicalNermanMartingale v α (t : ℝ) ω : ℂ) := by
      rw [hV_tsum]
      exact hV_re.map Complex.ofRealCLM Complex.ofRealCLM.continuous
    have hsj := (hasSum_matrix_iff.mp hcome_all) ⟨0, hk_pos⟩ j
    have hsj' : HasSum (fun u : List ℕ ↦
        ({ω' : Ω | u ∈ B.comingGeneration (t : ℝ) ω'}.indicator
          (fun ω' ↦ kroneckerRow (expMatrix k (α : ℂ) (-(B.birthTime u ω').toReal))
            (B.nodeType u ω') * stackPoleMatrices A) ω) ⟨0, hk_pos⟩ j)
        ((a : ℂ) * (B.classicalNermanMartingale v α (t : ℝ) ω : ℂ) * (w j : ℂ)) := by
      have hmul := (hV_has_c.mul_left (a : ℂ)).mul_right (w j : ℂ)
      refine hmul.congr_fun fun u ↦ hterm_val u j
    exact hsj.unique hsj'

/-- **Exact $t = 0$ evaluation of the innovation series under strictly positive birth delays**
(`arXiv:2507.21887v1`, Errata Section 1, Eq. (2.16) & Example 3.1): when $S(u) > 0$ for every
non-root node $u \ne \varnothing$,
$W_0(\lambda) = (\mathbf{I}_{\mathtt{k}_\lambda} \otimes \mathsf{e}_{\tau(\varnothing)})
\vec{\mathbf{A}}_\lambda + (\mathbf{I}_{\mathtt{k}_\lambda} \otimes
\mathsf{e}_{\tau(\varnothing)}) Y_\varnothing(\lambda)$. -/
theorem nermanInnovationSum_zero_eq (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (ω : Ω)
    (hpos : ∀ u : List ℕ, u ≠ [] → 0 < B.birthTime u ω) :
    B.nermanInnovationSum lam A 0 ω =
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A +
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * B.reprodY lam A [] ω := by
  rw [nermanInnovationSum_def]
  simp only [le_refl, ↓reduceIte]
  congr 1
  rw [tsum_eq_single ([] : List ℕ)]
  · have hmem : ω ∈ {ω' : Ω | ([] : List ℕ) ∈ B.familyTree ω' ∧
        B.birthTime [] ω' ≤ ENNReal.ofReal 0} := by
      simp [mem_familyTree_iff, B.birthTime_nil, ENNReal.zero_lt_top]
    rw [Set.indicator_of_mem hmem, B.birthTime_nil, ENNReal.toReal_zero, neg_zero, expMatrix_zero,
      B.nodeType_nil]
  · intro u hu
    have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal 0} := by
      rintro ⟨_, hle⟩
      simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
      exact (hpos u hu).ne' hle
    rw [Set.indicator_of_notMem hnot]

/-- Necessary and sufficient condition for $W_0(\lambda) = (\mathbf{I}_{\mathtt{k}_\lambda}
\otimes \mathsf{e}_{\tau(\varnothing)}) \vec{\mathbf{A}}_\lambda$ at $\omega$ when birth
delays are strictly positive: it holds if and only if $(\mathbf{I}_{\mathtt{k}_\lambda} \otimes
\mathsf{e}_{\tau(\varnothing)}) Y_\varnothing(\lambda) = 0$. -/
theorem nermanInnovationSum_zero_eq_initial_iff (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (ω : Ω)
    (hpos : ∀ u : List ℕ, u ≠ [] → 0 < B.birthTime u ω) :
    B.nermanInnovationSum lam A 0 ω =
        kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * stackPoleMatrices A ↔
      kroneckerRow (1 : Matrix (Fin k) (Fin k) ℂ) (B.ancestorType ω) * B.reprodY lam A [] ω =
        0 := by
  rw [B.nermanInnovationSum_zero_eq lam A ω hpos, add_eq_left]

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
