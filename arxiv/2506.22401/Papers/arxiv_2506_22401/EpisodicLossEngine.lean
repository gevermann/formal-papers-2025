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

public import Papers.arxiv_2506_22401.GeneralFADefs

/-!
# Reusable Finite-Net Episodic Empirical Loss-Difference Engine

This module proves the simultaneous finite-net Freedman concentration bound
`episodic_finite_net_loss_diff_uniform` and `episodic_finite_net_loss_diff_bound`, together with
its general function approximation specializations `general_fa_loss_diff_bound` and
`general_fa_loss_diff_bound_of_one_le` (`lm:loss_diff_general_fa` in Appendix C of
`arXiv:2506.22401v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

private theorem integrable_of_meas_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
  (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private theorem abs_integral_le_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have hi := integrable_of_meas_abs_le (μ := μ) hg hC
  exact abs_le.mpr
    ⟨by simpa using integral_mono (integrable_const (-C)) hi fun x ↦ (abs_le.mp (hC x)).1,
      (integral_mono hi (integrable_const C) fun x ↦ (abs_le.mp (hC x)).2).trans_eq (by simp)⟩

/-! ### 3. Reusable Finite-Net Episodic Loss-Difference Engine and Covering Specialization -/

section FiniteNetLossDiff
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H : ℕ}

section Helpers
variable {M : EpisodicMDP S A H} {Qcal : Fin H → Set (S × A → ℝ)} {Pcal : Fin H → Set (S → A → ℝ)}

private noncomputable def tdSqDiffSample (M : EpisodicMDP S A H)
    (f_next f_curr : Fin H → S × A → ℝ) (π : Fin H → S → A → ℝ) (h : Fin H) (ξ : (S × A) × S) :
    ℝ := ∑ a' : A, stageNextPolicy π h ξ.2 a' * (episodicTDResidual M f_next f_curr h ξ a' ^ 2 -
      episodicTDResidual M f_next (episodicBellmanOp M π f_next) h ξ a' ^ 2)

private theorem tdSqDiffSample_eq_mul (M : EpisodicMDP S A H) (f_next f_curr : Fin H → S × A → ℝ)
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) (s' : S) :
    tdSqDiffSample M f_next f_curr π h (sa, s') = (episodicBellmanOp M π f_next h sa -
      f_curr h sa) * ((episodicBellmanOp M π f_next h sa - f_curr h sa) + 2 *
        (nextStageVal f_next π h s' - ∫ s'', nextStageVal f_next π h s'' ∂(M.P h sa))) := by
  let Δ := episodicBellmanOp M π f_next h sa - f_curr h sa
  let μ_nsv := ∫ s'', nextStageVal f_next π h s'' ∂(M.P h sa)
  have h_term : ∀ a' : A, episodicTDResidual M f_next f_curr h (sa, s') a' ^ 2 -
      episodicTDResidual M f_next (episodicBellmanOp M π f_next) h (sa, s') a' ^ 2 = Δ ^ 2 + 2 * Δ *
        ((if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (s', a') else 0) - μ_nsv) := fun a' ↦
    by rw [eq_add_of_sub_eq (episodicTDResidual_sub_bellmanOp M f_next f_curr π h (sa, s') a'),
      episodicTDResidual_bellmanOp]; ring
  dsimp only [tdSqDiffSample]; simp_rw [h_term]
  rw [show (∑ a' : A, stageNextPolicy π h s' a' * (Δ ^ 2 + 2 * Δ *
          ((if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (s', a') else 0) - μ_nsv))) =
      (∑ a' : A, stageNextPolicy π h s' a' * (Δ ^ 2 - 2 * Δ * μ_nsv)) + 2 * Δ * ∑ a' : A,
        stageNextPolicy π h s' a' *
          (if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (s', a') else 0) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← Finset.sum_mul,
    (isStagePolicy_stageNextPolicy hπ h).sum_eq_one s', one_mul,
    sum_stageNextPolicy_mul_eq_nextStageVal]; ring

private theorem abs_stage_succ_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) {h : Fin H}
    (hlt : h.1 + 1 < H) (sa : S × A) : |f ⟨h.1 + 1, hlt⟩ sa| ≤ (H : ℝ) - 1 := by
  have hh : (1 : ℝ) ≤ ((⟨h.1 + 1, hlt⟩ : Fin H).1 : ℝ) := by
    change (1 : ℝ) ≤ ((h.1 + 1 : ℕ) : ℝ); exact_mod_cast Nat.succ_le_succ (Nat.zero_le h.1)
  linarith [hQ.abs_le_sub hf ⟨h.1 + 1, hlt⟩ sa]

private theorem abs_nextStageVal_le_sub_one (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) (s' : S) : |nextStageVal f π h s'| ≤ (H : ℝ) - 1 := by
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt h.2)
  rw [nextStageVal_apply]; split_ifs with hlt
  · rw [proxyVStage_apply]
    exact (hπ.stage ⟨h.1 + 1, hlt⟩).abs_sum_mul_le fun a' ↦ abs_stage_succ_le hQ hf hlt (s', a')
  · rw [abs_zero]; linarith

private theorem abs_integral_nextStageVal_le_sub_one (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) :
    |∫ s'', nextStageVal f π h s'' ∂(M.P h sa)| ≤ (H : ℝ) - 1 :=
  abs_integral_le_of_bdd (measurable_nextStageVal (hQ.measurable_of_mem hf) hπ h)
    (abs_nextStageVal_le_sub_one hQ hf hπ h)

private theorem abs_bellman_diff_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f_next f_curr : Fin H → S × A → ℝ} (hf_next : f_next ∈ Set.pi Set.univ Qcal)
    (hf_curr : f_curr ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) (sa : S × A) : |episodicBellmanOp M π f_next h sa - f_curr h sa| ≤ 2 * (H : ℝ) := by
  have hμ := abs_le.mp (abs_integral_nextStageVal_le_sub_one hQ hf_next hπ h sa)
  have hf := abs_le.mp (hQ.abs_le_horizon hf_curr h sa); rw [episodicBellmanOp_apply]
  exact abs_le.mpr ⟨by linarith [M.r_nonneg h sa], by linarith [M.r_le_one h sa]⟩

private theorem abs_td_factor_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f_next f_curr : Fin H → S × A → ℝ} (hf_next : f_next ∈ Set.pi Set.univ Qcal)
    (hf_curr : f_curr ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) (sa : S × A) (s' : S) :
    |(episodicBellmanOp M π f_next h sa - f_curr h sa) + 2 * (nextStageVal f_next π h s' -
      ∫ s'', nextStageVal f_next π h s'' ∂(M.P h sa))| ≤ 4 * (H : ℝ) := by
  have hv := abs_le.mp (abs_nextStageVal_le_sub_one hQ hf_next hπ h s')
  have hμ := abs_le.mp (abs_integral_nextStageVal_le_sub_one hQ hf_next hπ h sa)
  have hf := abs_le.mp (hQ.abs_le_horizon hf_curr h sa); rw [episodicBellmanOp_apply]
  exact abs_le.mpr ⟨by linarith [M.r_nonneg h sa], by linarith [M.r_le_one h sa]⟩

private theorem abs_tdSqDiffSample_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f_next f_curr : Fin H → S × A → ℝ} (hf_next : f_next ∈ Set.pi Set.univ Qcal)
    (hf_curr : f_curr ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) (ξ : (S × A) × S) : |tdSqDiffSample M f_next f_curr π h ξ| ≤ 4 * (H : ℝ) ^ 2 := by
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt h.2)
  refine (isStagePolicy_stageNextPolicy hπ h).abs_sum_mul_le (g := fun sa : S × A ↦
    episodicTDResidual M f_next f_curr h ξ sa.2 ^ 2 -
      episodicTDResidual M f_next (episodicBellmanOp M π f_next) h ξ sa.2 ^ 2)
    (s := ξ.2) fun a' ↦ ?_
  have h1 : -((H : ℝ) - 1) ≤ (if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0)
      ∧ (if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) ≤ (H : ℝ) - 1 := by
    split_ifs with hlt
    · exact abs_le.mp (abs_stage_succ_le hQ hf_next hlt (ξ.2, a'))
    · exact ⟨by linarith, by linarith⟩
  have h2 := abs_le.mp (hQ.abs_le_horizon hf_curr h ξ.1)
  have h3 := abs_le.mp (abs_integral_nextStageVal_le_sub_one hQ hf_next hπ h ξ.1)
  have hsq : ∀ {x : ℝ}, |x| ≤ 2 * (H : ℝ) → x ^ 2 ≤ 4 * (H : ℝ) ^ 2 := fun {x} hx ↦ by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2; rw [sq_abs] at this; linarith
  have hu := hsq (x := episodicTDResidual M f_next f_curr h ξ a') (by
    rw [episodicTDResidual_apply]
    exact abs_le.mpr ⟨by linarith [M.r_nonneg h ξ.1], by linarith [M.r_le_one h ξ.1]⟩)
  have hv := hsq (x := episodicTDResidual M f_next (episodicBellmanOp M π f_next) h ξ a') (by
    rw [episodicTDResidual_bellmanOp]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (episodicTDResidual M f_next f_curr h ξ a')],
    by nlinarith [sq_nonneg (episodicTDResidual M f_next (episodicBellmanOp M π f_next) h ξ a')]⟩

private theorem sq_tdSqDiffSample_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f_next f_curr : Fin H → S × A → ℝ} (hf_next : f_next ∈ Set.pi Set.univ Qcal)
    (hf_curr : f_curr ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) (ξ : (S × A) × S) : (tdSqDiffSample M f_next f_curr π h ξ) ^ 2 ≤
      16 * (H : ℝ) ^ 2 * (episodicBellmanOp M π f_next h ξ.1 - f_curr h ξ.1) ^ 2 := by
  rcases ξ with ⟨sa, s'⟩; rw [tdSqDiffSample_eq_mul M f_next f_curr hπ h sa s', mul_pow]
  have hfac := pow_le_pow_left₀ (abs_nonneg _) (abs_td_factor_le hQ hf_next hf_curr hπ h sa s') 2
  rw [sq_abs] at hfac; nlinarith [sq_nonneg (episodicBellmanOp M π f_next h sa - f_curr h sa)]

private theorem integral_tdSqDiffSample (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f_next f_curr : Fin H → S × A → ℝ} (hf_next : f_next ∈ Set.pi Set.univ Qcal)
    {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π) (h : Fin H) (sa : S × A) :
    ∫ s', tdSqDiffSample M f_next f_curr π h (sa, s') ∂(M.P h sa) =
      (episodicBellmanOp M π f_next h sa - f_curr h sa) ^ 2 := by
  simp_rw [tdSqDiffSample_eq_mul M f_next f_curr hπ h sa]
  have hint := integrable_of_meas_abs_le (measurable_nextStageVal (hQ.measurable_of_mem hf_next)
    hπ h) (C := (H : ℝ)) (abs_nextStageVal_le hπ (Nat.cast_nonneg H)
    (hQ.abs_le_horizon hf_next) h) (μ := M.P h sa)
  let Δ := episodicBellmanOp M π f_next h sa - f_curr h sa
  let μ_nsv := ∫ s'', nextStageVal f_next π h s'' ∂(M.P h sa)
  have h1 : Integrable (fun s' ↦ 2 * (nextStageVal f_next π h s' - μ_nsv)) (M.P h sa) :=
    (hint.sub (integrable_const μ_nsv)).const_mul 2
  have h2 : ∫ s', (Δ + 2 * (nextStageVal f_next π h s' - μ_nsv)) ∂(M.P h sa) = Δ := by
    rw [integral_add (integrable_const Δ) h1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hint (integrable_const μ_nsv), integral_const,
      probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  change ∫ s', Δ * (Δ + 2 * (nextStageVal f_next π h s' - μ_nsv)) ∂(M.P h sa) = Δ ^ 2
  rw [integral_const_mul, h2]; ring

private theorem measurable_tdSqDiffSample (M : EpisodicMDP S A H)
    {f_next f_curr : Fin H → S × A → ℝ} (hf_next : ∀ h, Measurable (f_next h))
    (hf_curr : ∀ h, Measurable (f_curr h)) {π : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π)
    (h : Fin H) : Measurable (tdSqDiffSample M f_next f_curr π h) := by
  have hnext_a : ∀ a' : A, Measurable (fun ξ : (S × A) × S ↦
      if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) := fun a' ↦ by
    by_cases hlt : h.1 + 1 < H
    · simp only [hlt, ↓reduceDIte]; exact (hf_next _).comp (measurable_snd.prodMk measurable_const)
    · simp only [hlt, ↓reduceDIte]; exact measurable_const
  refine Finset.measurable_sum Finset.univ fun a' _ ↦
    (((isStagePolicy_stageNextPolicy hπ h).measurable a').comp measurable_snd).mul ?_
  have hr : ∀ {g : S × A → ℝ}, Measurable g → Measurable (fun ξ : (S × A) × S ↦ M.r h ξ.1 +
      (if hlt : h.1 + 1 < H then f_next ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) - g ξ.1) := fun hg ↦
    (((M.measurable_r h).comp measurable_fst).add (hnext_a a')).sub (hg.comp measurable_fst)
  simp_rw [episodicTDResidual_apply]
  exact ((hr (hf_curr h)).pow_const 2).sub
    ((hr (measurable_episodicBellmanOp M hπ hf_next h)).pow_const 2)

section Perturb
variable (hQ : IsGeneralFAQClass M Qcal Pcal) {f₁ f₂ : Fin H → S × A → ℝ}
  (hf₁ : f₁ ∈ Set.pi Set.univ Qcal) (hf₂ : f₂ ∈ Set.pi Set.univ Qcal)
  {π₁ π₂ : Fin H → S → A → ℝ} (hπ₁ : IsEpisodicPolicy π₁) (hπ₂ : IsEpisodicPolicy π₂)
  {ε : ℝ} (hε : 0 ≤ ε) (hf_diff : ∀ h' sa', |f₁ h' sa' - f₂ h' sa'| ≤ ε)
  (hπ_diff : ∀ h' s'', ∑ a' : A, |π₁ h' s'' a' - π₂ h' s'' a'| ≤ 2 * ε)

include hQ hf₂ hπ₁ hε hf_diff hπ_diff in
private theorem abs_nextStageVal_sub_le (h : Fin H) (s' : S) :
    |nextStageVal f₁ π₁ h s' - nextStageVal f₂ π₂ h s'| ≤ 2 * (H : ℝ) * ε := by
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt h.2)
  rw [nextStageVal_apply, nextStageVal_apply]; split_ifs with hlt
  · let h' : Fin H := ⟨h.1 + 1, hlt⟩
    rw [proxyVStage_apply, proxyVStage_apply, show (∑ a' : A, π₁ h' s' a' * f₁ h' (s', a')) -
        (∑ a' : A, π₂ h' s' a' * f₂ h' (s', a')) =
      (∑ a' : A, π₁ h' s' a' * (f₁ h' (s', a') - f₂ h' (s', a'))) +
        ∑ a' : A, (π₁ h' s' a' - π₂ h' s' a') * f₂ h' (s', a') by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have ht1 : |∑ a' : A, π₁ h' s' a' * (f₁ h' (s', a') - f₂ h' (s', a'))| ≤ ε :=
      (hπ₁.stage h').abs_sum_mul_le (g := fun sa ↦ f₁ h' sa - f₂ h' sa) fun a' ↦ hf_diff h' (s', a')
    have ht2 : |∑ a' : A, (π₁ h' s' a' - π₂ h' s' a') * f₂ h' (s', a')| ≤
        ((H : ℝ) - 1) * (2 * ε) := (Finset.abs_sum_le_sum_abs _ _).trans <| by
      calc ∑ a' : A, |(π₁ h' s' a' - π₂ h' s' a') * f₂ h' (s', a')|
          ≤ ∑ a' : A, |π₁ h' s' a' - π₂ h' s' a'| * ((H : ℝ) - 1) :=
            Finset.sum_le_sum fun a' _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_stage_succ_le hQ hf₂ hlt (s', a')) (abs_nonneg _)
        _ = (∑ a' : A, |π₁ h' s' a' - π₂ h' s' a'|) * ((H : ℝ) - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * ε) * ((H : ℝ) - 1) := mul_le_mul_of_nonneg_right (hπ_diff h' s') (by linarith)
        _ = ((H : ℝ) - 1) * (2 * ε) := by ring
    exact (abs_add_le _ _).trans (by nlinarith [add_le_add ht1 ht2])
  · rw [sub_self, abs_zero]; positivity

include hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_integral_nextStageVal_sub_le (h : Fin H) (sa : S × A) :
    |(∫ s'', nextStageVal f₁ π₁ h s'' ∂(M.P h sa)) -
        ∫ s'', nextStageVal f₂ π₂ h s'' ∂(M.P h sa)| ≤ 2 * (H : ℝ) * ε := by
  have hi1 := integrable_of_meas_abs_le (measurable_nextStageVal (hQ.measurable_of_mem hf₁) hπ₁ h)
    (C := (H : ℝ)) (abs_nextStageVal_le hπ₁ (Nat.cast_nonneg H) (hQ.abs_le_horizon hf₁) h)
    (μ := M.P h sa)
  have hi2 := integrable_of_meas_abs_le (measurable_nextStageVal (hQ.measurable_of_mem hf₂) hπ₂ h)
    (C := (H : ℝ)) (abs_nextStageVal_le hπ₂ (Nat.cast_nonneg H) (hQ.abs_le_horizon hf₂) h)
    (μ := M.P h sa)
  rw [← integral_sub hi1 hi2]
  exact abs_integral_le_of_bdd ((measurable_nextStageVal (hQ.measurable_of_mem hf₁) hπ₁ h).sub
    (measurable_nextStageVal (hQ.measurable_of_mem hf₂) hπ₂ h))
    (abs_nextStageVal_sub_le hQ hf₂ hπ₁ hε hf_diff hπ_diff h)

include hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_bellman_diff_sub_le (h : Fin H) (sa : S × A) :
    |(episodicBellmanOp M π₁ f₁ h sa - f₁ h sa) -
      (episodicBellmanOp M π₂ f₂ h sa - f₂ h sa)| ≤ 3 * (H : ℝ) * ε := by
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt h.2)
  rw [show (episodicBellmanOp M π₁ f₁ h sa - f₁ h sa) -
      (episodicBellmanOp M π₂ f₂ h sa - f₂ h sa) =
    ((∫ s'', nextStageVal f₁ π₁ h s'' ∂(M.P h sa)) -
      ∫ s'', nextStageVal f₂ π₂ h s'' ∂(M.P h sa)) - (f₁ h sa - f₂ h sa) by
    rw [episodicBellmanOp_apply, episodicBellmanOp_apply]; ring]
  have h1 := abs_integral_nextStageVal_sub_le hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff h sa
  have h2 := hf_diff h sa; exact (abs_sub _ _).trans (by nlinarith)

include hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_episodicSqBellmanErr_sub_le (h : Fin H) (sa : S × A) :
    |episodicSqBellmanErr M f₁ h sa π₁ - episodicSqBellmanErr M f₂ h sa π₂| ≤
      12 * (H : ℝ) ^ 2 * ε := by
  let Δ₁ := episodicBellmanOp M π₁ f₁ h sa - f₁ h sa
  let Δ₂ := episodicBellmanOp M π₂ f₂ h sa - f₂ h sa
  have hΔ_sum : |Δ₁ + Δ₂| ≤ 4 * (H : ℝ) := (abs_add_le _ _).trans (by
    linarith [abs_bellman_diff_le hQ hf₁ hf₁ hπ₁ h sa, abs_bellman_diff_le hQ hf₂ hf₂ hπ₂ h sa])
  have hΔ_diff := abs_bellman_diff_sub_le hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff h sa
  rw [episodicSqBellmanErr_apply, episodicSqBellmanErr_apply,
    show Δ₁ ^ 2 - Δ₂ ^ 2 = (Δ₁ + Δ₂) * (Δ₁ - Δ₂) by ring, abs_mul]
  exact (mul_le_mul hΔ_sum hΔ_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)

include hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff in
private theorem abs_episodicExcessLossSample_sub_le (h : Fin H) (ξ : (S × A) × S) :
    |episodicExcessLossSample M f₁ π₁ h ξ - episodicExcessLossSample M f₂ π₂ h ξ| ≤
      26 * (H : ℝ) ^ 2 * ε := by
  rcases ξ with ⟨sa, s'⟩; have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt h.2)
  rw [episodicExcessLossSample_eq_mul M f₁ hπ₁ h sa s',
    episodicExcessLossSample_eq_mul M f₂ hπ₂ h sa s']
  let Δ₁ := episodicBellmanOp M π₁ f₁ h sa - f₁ h sa
  let Δ₂ := episodicBellmanOp M π₂ f₂ h sa - f₂ h sa
  let B₁ := Δ₁ + 2 * (nextStageVal f₁ π₁ h s' - ∫ s'', nextStageVal f₁ π₁ h s'' ∂(M.P h sa))
  let B₂ := Δ₂ + 2 * (nextStageVal f₂ π₂ h s' - ∫ s'', nextStageVal f₂ π₂ h s'' ∂(M.P h sa))
  have hV := abs_le.mp (abs_nextStageVal_sub_le hQ hf₂ hπ₁ hε hf_diff hπ_diff h s')
  have hμ := abs_le.mp (abs_integral_nextStageVal_sub_le hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff h sa)
  have hf_d := abs_le.mp (hf_diff h sa)
  have hΔ := abs_bellman_diff_sub_le hQ hf₁ hf₂ hπ₁ hπ₂ hε hf_diff hπ_diff h sa
  have hB : |B₁ - B₂| ≤ 7 * (H : ℝ) * ε := by
    rw [show B₁ - B₂ = 2 * (nextStageVal f₁ π₁ h s' - nextStageVal f₂ π₂ h s') -
        ((∫ s'', nextStageVal f₁ π₁ h s'' ∂(M.P h sa)) -
          ∫ s'', nextStageVal f₂ π₂ h s'' ∂(M.P h sa)) - (f₁ h sa - f₂ h sa) by
      dsimp only [B₁, B₂, Δ₁, Δ₂]; rw [episodicBellmanOp_apply, episodicBellmanOp_apply]; ring]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  change |Δ₁ * B₁ - Δ₂ * B₂| ≤ 26 * (H : ℝ) ^ 2 * ε
  rw [show Δ₁ * B₁ - Δ₂ * B₂ = Δ₁ * (B₁ - B₂) + (Δ₁ - Δ₂) * B₂ by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (abs_bellman_diff_le hQ hf₁ hf₁ hπ₁ h sa) hB (abs_nonneg _)
    (by positivity)) (mul_le_mul hΔ (abs_td_factor_le hQ hf₂ hf₂ hπ₂ h sa s') (abs_nonneg _)
      (by positivity))).trans_eq (by ring)

end Perturb

private theorem abs_tdSqDiffSample_opt_sub_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {g₁ g₂ : Fin H → S × A → ℝ} (hg₁ : g₁ ∈ Set.pi Set.univ Qcal)
    (hg₂ : g₂ ∈ Set.pi Set.univ Qcal) {π_tilde : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π_tilde) {ε : ℝ} (h' : Fin H)
    (hg_diff : ∀ sa, |g₁ h' sa - g₂ h' sa| ≤ ε) (ξ : (S × A) × S) :
    |tdSqDiffSample M (episodicOptQVal M) g₁ π_tilde h' ξ -
        tdSqDiffSample M (episodicOptQVal M) g₂ π_tilde h' ξ| ≤ 4 * (H : ℝ) * ε := by
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt h'.2)
  let R_next : A → ℝ := fun a' ↦ M.r h' ξ.1 +
    (if hlt : h'.1 + 1 < H then episodicOptQVal M ⟨h'.1 + 1, hlt⟩ (ξ.2, a') else 0)
  rw [show tdSqDiffSample M (episodicOptQVal M) g₁ π_tilde h' ξ -
      tdSqDiffSample M (episodicOptQVal M) g₂ π_tilde h' ξ =
      ∑ a' : A, stageNextPolicy π_tilde h' ξ.2 a' *
        ((2 * R_next a' - g₁ h' ξ.1 - g₂ h' ξ.1) * (g₂ h' ξ.1 - g₁ h' ξ.1)) by
    dsimp only [tdSqDiffSample]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a' _ ↦ by simp only [episodicTDResidual_apply, R_next]; ring]
  refine (isStagePolicy_stageNextPolicy hπ h').abs_sum_mul_le (g := fun sa : S × A ↦
    (2 * R_next sa.2 - g₁ h' ξ.1 - g₂ h' ξ.1) * (g₂ h' ξ.1 - g₁ h' ξ.1)) (s := ξ.2) fun a' ↦ ?_
  rw [abs_mul, abs_sub_comm (g₂ h' ξ.1)]
  have hR : -((H : ℝ) - 1) ≤
        (if hlt : h'.1 + 1 < H then episodicOptQVal M ⟨h'.1 + 1, hlt⟩ (ξ.2, a') else 0) ∧
      (if hlt : h'.1 + 1 < H then episodicOptQVal M ⟨h'.1 + 1, hlt⟩ (ξ.2, a') else 0) ≤
        (H : ℝ) - 1 := by
    split_ifs with hlt
    · exact abs_le.mp (abs_stage_succ_le hQ hQ.realizable hlt (ξ.2, a'))
    · exact ⟨by linarith, by linarith⟩
  have hg1 := abs_le.mp (hQ.abs_le_horizon hg₁ h' ξ.1)
  have hg2 := abs_le.mp (hQ.abs_le_horizon hg₂ h' ξ.1)
  exact mul_le_mul (abs_le.mpr ⟨by linarith [M.r_nonneg h' ξ.1], by linarith [M.r_le_one h' ξ.1]⟩)
    (hg_diff ξ.1) (abs_nonneg _) (by positivity)

private theorem abs_episodicExcessLossSample_opt_le (hQ : IsGeneralFAQClass M Qcal Pcal)
    {π_tilde : Fin H → S → A → ℝ} (hπ : IsEpisodicPolicy π_tilde) {B : ℝ} (hB : 0 < B)
    (hgap : ∀ h' s',
      0 ≤ episodicOptVVal M h'.castSucc s' - proxyVStage (episodicOptQVal M) π_tilde h' s' ∧
        episodicOptVVal M h'.castSucc s' - proxyVStage (episodicOptQVal M) π_tilde h' s' ≤
          Real.log (Fintype.card A) / B) (h : Fin H) (ξ : (S × A) × S) :
    |episodicExcessLossSample M (episodicOptQVal M) π_tilde h ξ| ≤
      4 * (H : ℝ) * (Real.log (Fintype.card A) / B) := by
  rcases ξ with ⟨sa, s'⟩
  have hlog_nn : 0 ≤ Real.log (Fintype.card A) / B :=
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)) hB.le
  rw [episodicExcessLossSample_eq_mul M (episodicOptQVal M) hπ h sa s', abs_mul]
  have hng : nextGreedyVal (episodicOptQVal M) h = episodicOptVVal M h.succ := by
    ext s''; rw [nextGreedyVal_apply]; split_ifs with hlt
    · rw [greedyVStage_apply, ← episodicOptVVal_castSucc]; rfl
    · rw [show h.succ = Fin.last H by ext; change h.1 + 1 = H; omega, episodicOptVVal_last]
  have hΔ : |episodicBellmanOp M π_tilde (episodicOptQVal M) h sa - episodicOptQVal M h sa| ≤
      Real.log (Fintype.card A) / B := by
    have hopt := (isBellmanOptFeasible_iff M).mp (isBellmanOptFeasible_episodicOptQVal M) h sa
    rw [episodicBellmanOp_apply, hopt, show M.r h sa +
        (∫ s'', nextStageVal (episodicOptQVal M) π_tilde h s'' ∂(M.P h sa)) -
        (M.r h sa + ∫ s'', nextGreedyVal (episodicOptQVal M) h s'' ∂(M.P h sa)) =
      (∫ s'', nextStageVal (episodicOptQVal M) π_tilde h s'' ∂(M.P h sa)) -
        ∫ s'', nextGreedyVal (episodicOptQVal M) h s'' ∂(M.P h sa) by ring]
    have hi1 := integrable_of_meas_abs_le (measurable_nextStageVal (measurable_episodicOptQVal M)
      hπ h) (C := (H : ℝ)) (abs_nextStageVal_le hπ (Nat.cast_nonneg H)
      (hQ.abs_le_horizon hQ.realizable) h) (μ := M.P h sa)
    have hm2 : Measurable (nextGreedyVal (episodicOptQVal M) h) := by
      rw [hng]; exact measurable_episodicOptVVal M h.succ
    have hi2 := integrable_of_meas_abs_le hm2 (C := (H : ℝ)) (fun s'' ↦ by
      rw [hng, abs_of_nonneg (episodicOptVVal_nonneg M h.succ s'')]
      linarith [episodicOptVVal_le M h.succ s'', Nat.cast_nonneg (α := ℝ) h.succ.1])
      (μ := M.P h sa)
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_of_bdd
      ((measurable_nextStageVal (measurable_episodicOptQVal M) hπ h).sub hm2) fun s'' ↦ ?_
    rw [Pi.sub_apply, nextStageVal_apply, hng]; split_ifs with hlt
    · let h' : Fin H := ⟨h.1 + 1, hlt⟩
      rw [show h.succ = h'.castSucc by ext; rfl, abs_sub_comm]
      exact abs_le.mpr ⟨by linarith [(hgap h' s'').1], (hgap h' s'').2⟩
    · rw [show h.succ = Fin.last H by ext; change h.1 + 1 = H; omega, episodicOptVVal_last]
      simpa using hlog_nn
  exact (mul_le_mul hΔ (abs_td_factor_le hQ hQ.realizable hQ.realizable hπ h sa s')
    (abs_nonneg _) hlog_nn).trans_eq (by ring)

omit [Nonempty A] in
private theorem local_congr_bellman_and_excess (M : EpisodicMDP S A H)
    {f₁ f₂ : Fin H → S × A → ℝ} {π₁ π₂ : Fin H → S → A → ℝ} (h : Fin H) (hf_h : f₁ h = f₂ h)
    (hf_next : ∀ hlt : h.1 + 1 < H, f₁ ⟨h.1 + 1, hlt⟩ = f₂ ⟨h.1 + 1, hlt⟩)
    (hπ_next : ∀ hlt : h.1 + 1 < H, π₁ ⟨h.1 + 1, hlt⟩ = π₂ ⟨h.1 + 1, hlt⟩) :
    (∀ sa, episodicSqBellmanErr M f₁ h sa π₁ = episodicSqBellmanErr M f₂ h sa π₂) ∧
      (∀ ξ, episodicExcessLossSample M f₁ π₁ h ξ = episodicExcessLossSample M f₂ π₂ h ξ) := by
  have hnsv : nextStageVal f₁ π₁ h = nextStageVal f₂ π₂ h := by
    ext s'; rw [nextStageVal_apply, nextStageVal_apply]; split_ifs with hlt
    · simp [proxyVStage_apply, hf_next hlt, hπ_next hlt]
    · rfl
  have hbell : episodicBellmanOp M π₁ f₁ h = episodicBellmanOp M π₂ f₂ h := by
    ext sa; rw [episodicBellmanOp_apply, episodicBellmanOp_apply, hnsv]
  have hsnp : stageNextPolicy π₁ h = stageNextPolicy π₂ h := by
    ext s' a'; rw [stageNextPolicy_apply, stageNextPolicy_apply]; split_ifs with hlt
    · simp [hπ_next hlt]
    · rfl
  refine ⟨fun sa ↦ by rw [episodicSqBellmanErr_apply, episodicSqBellmanErr_apply, hbell, hf_h],
    fun ξ ↦ ?_⟩
  rw [episodicExcessLossSample_apply, episodicExcessLossSample_apply]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have hr1 : episodicTDResidual M f₁ f₁ h ξ a' = episodicTDResidual M f₂ f₂ h ξ a' := by
    rw [episodicTDResidual_apply, episodicTDResidual_apply, hf_h]; split_ifs with hlt
    · simp [hf_next hlt]
    · rfl
  have hr2 : episodicTDResidual M f₁ (episodicBellmanOp M π₁ f₁) h ξ a' =
      episodicTDResidual M f₂ (episodicBellmanOp M π₂ f₂) h ξ a' := by
    rw [episodicTDResidual_apply, episodicTDResidual_apply, hbell]; split_ifs with hlt
    · simp [hf_next hlt]
    · rfl
  rw [hsnp, hr1, hr2]

private theorem integrable_episodicSqBellmanErr (hQ : IsGeneralFAQClass M Qcal Pcal)
    {f : Fin H → S × A → ℝ} (hf : f ∈ Set.pi Set.univ Qcal) {π : Fin H → S → A → ℝ}
    (hπ : IsEpisodicPolicy π) (h : Fin H) (ν : Measure (S × A)) [IsFiniteMeasure ν] :
    Integrable (fun sa ↦ episodicSqBellmanErr M f h sa π) ν := by
  refine integrable_of_meas_abs_le ?_ (C := 4 * (H : ℝ) ^ 2) fun sa ↦ ?_
  · simp_rw [episodicSqBellmanErr_apply]
    exact ((measurable_episodicBellmanOp M hπ (hQ.measurable_of_mem hf) h).sub
      (hQ.measurable_of_mem hf h)).pow_const 2
  · rw [episodicSqBellmanErr_apply, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_bellman_diff_le hQ hf hf hπ h sa) 2]

private theorem update_mem_pi {H : ℕ} {Y : Fin H → Type*} {C : ∀ h, Set (Y h)} {g : ∀ h, Y h}
    (hg : ∀ h, g h ∈ C h) {h₀ : Fin H} {y : Y h₀} (hy : y ∈ C h₀) :
    ∀ h', Function.update g h₀ y h' ∈ C h' := fun h' ↦ by
  by_cases hh : h' = h₀
  · rw [hh, Function.update_self]; exact hy
  · rw [Function.update_of_ne hh]; exact hg h'

private theorem freedman_tdSqDiff_finite_net {T : ℕ} {ρ : Measure S} [IsProbabilityMeasure ρ]
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π} {α δ : ℝ}
    (hH : 0 < H) (hδ0 : 0 < δ) (hQ : IsGeneralFAQClass M Qcal Pcal)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {ι : Type*} [Fintype ι] (stg : ι → Fin H)
    (fnNext fnCurr : ι → Fin H → S × A → ℝ) (pol : ι → Fin H → S → A → ℝ)
    (hfnNext_mem : ∀ a, fnNext a ∈ Set.pi Set.univ Qcal)
    (hfnCurr_mem : ∀ a, fnCurr a ∈ Set.pi Set.univ Qcal)
    (hpol_ep : ∀ a, IsEpisodicPolicy (pol a)) :
    1 - δ ≤ μ.real {ω | ∀ a : ι, ∀ t (ht : t ≤ T),
      ∑ i : Fin t, ((∫ sa, (episodicBellmanOp M (pol a) (fnNext a) (stg a) sa -
          fnCurr a (stg a) sa) ^ 2 ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) (stg a))) -
        tdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (stg a) (run.ξ i.1 (stg a) ω)) ≤
      (1 / 2) * ∑ i : Fin t, (∫ sa, (episodicBellmanOp M (pol a) (fnNext a) (stg a) sa -
          fnCurr a (stg a) sa) ^ 2 ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) (stg a))) +
        24 * (H : ℝ) ^ 2 * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ)} := by
  classical
  let _ : IsProbabilityMeasure μ := run.isProb
  let B_Z : ℝ := 4 * (H : ℝ) ^ 2
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hBZ_pos : 0 < B_Z := by dsimp only [B_Z]; positivity
  let err : ι → S × A → ℝ := fun a sa ↦
    (episodicBellmanOp M (pol a) (fnNext a) (stg a) sa - fnCurr a (stg a) sa) ^ 2
  let Z : ι → ℕ → Ω → ℝ := fun a i ω ↦
    if i < T then tdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (stg a) (run.ξ i (stg a) ω)
    else 0
  let E : ι → ℕ → Ω → ℝ := fun a i ω ↦ if hi : i < T then
    ∫ sa, err a sa ∂(episodicVisitationMeasure M ρ (run.π i ω)
      (hPcal_sub (run.π_mem i hi ω)) (stg a)) else 0
  have h_err_meas : ∀ a, Measurable (err a) := fun a ↦
    ((measurable_episodicBellmanOp M (hpol_ep a) (hQ.measurable_of_mem (hfnNext_mem a))
      (stg a)).sub (hQ.measurable_of_mem (hfnCurr_mem a) (stg a))).pow_const 2
  have h_err_le : ∀ a sa, err a sa ≤ B_Z := fun a sa ↦ by
    have hp := pow_le_pow_left₀ (abs_nonneg _)
      (abs_bellman_diff_le hQ (hfnNext_mem a) (hfnCurr_mem a) (hpol_ep a) (stg a) sa) 2
    rw [sq_abs] at hp; dsimp only [B_Z, err]; linarith
  have hcond : ∀ a, ∀ i < T, μ[Z a i | ℱ i] =ᵐ[μ] E a i := fun a i hi ↦ by
    have hm := measurable_tdSqDiffSample M (hQ.measurable_of_mem (hfnNext_mem a))
      (hQ.measurable_of_mem (hfnCurr_mem a)) (hpol_ep a) (stg a)
    have hb := abs_tdSqDiffSample_le hQ (hfnNext_mem a) (hfnCurr_mem a) (hpol_ep a) (stg a)
    rw [show Z a i = fun ω ↦ tdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (stg a)
        (run.ξ i (stg a) ω) by ext ω; simp [Z, hi]]
    filter_upwards [run.condExp_ξ i hi (stg a) _ hm ⟨B_Z, hb⟩] with ω hω
    rw [hω, integral_episodicVisitationCompProd M ρ (run.π i ω)
      (hPcal_sub (run.π_mem i hi ω)) (stg a) hm ⟨B_Z, hb⟩]; simp only [E, hi, ↓reduceDIte]
    exact integral_congr_ae (Filter.Eventually.of_forall fun sa ↦
      integral_tdSqDiffSample hQ (hfnNext_mem a) (hpol_ep a) (stg a) sa)
  have hsq : ∀ a, ∀ i < T, μ[fun ω ↦ (Z a i ω) ^ 2 | ℱ i] ≤ᵐ[μ] fun ω ↦ 4 * B_Z * E a i ω :=
    fun a i hi ↦ by
      have hm := (measurable_tdSqDiffSample M (hQ.measurable_of_mem (hfnNext_mem a))
        (hQ.measurable_of_mem (hfnCurr_mem a)) (hpol_ep a) (stg a)).pow_const 2
      have hb : ∀ ξ, |(tdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (stg a) ξ) ^ 2| ≤
          B_Z ^ 2 := fun ξ ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_tdSqDiffSample_le hQ (hfnNext_mem a) (hfnCurr_mem a) (hpol_ep a) (stg a) ξ) 2
      have hrm : Measurable (fun ξ : (S × A) × S ↦ 4 * B_Z * err a ξ.1) :=
        (measurable_const.mul (h_err_meas a)).comp measurable_fst
      have hrb : ∀ ξ : (S × A) × S, |4 * B_Z * err a ξ.1| ≤ 4 * B_Z ^ 2 := fun ξ ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]; nlinarith [h_err_le a ξ.1]
      rw [show (fun ω ↦ (Z a i ω) ^ 2) = fun ω ↦ (tdSqDiffSample M (fnNext a) (fnCurr a)
          (pol a) (stg a) (run.ξ i (stg a) ω)) ^ 2 by ext ω; simp [Z, hi]]
      filter_upwards [run.condExp_ξ i hi (stg a) _ hm ⟨B_Z ^ 2, hb⟩] with ω hω
      rw [hω]
      calc ∫ ξ, (tdSqDiffSample M (fnNext a) (fnCurr a) (pol a) (stg a) ξ) ^ 2
              ∂((episodicVisitationMeasure M ρ (run.π i ω)
                (hPcal_sub (run.π_mem i hi ω)) (stg a)) ⊗ₘ M.P (stg a))
          ≤ ∫ ξ, 4 * B_Z * err a ξ.1 ∂((episodicVisitationMeasure M ρ (run.π i ω)
              (hPcal_sub (run.π_mem i hi ω)) (stg a)) ⊗ₘ M.P (stg a)) :=
            integral_mono (integrable_of_meas_abs_le hm hb) (integrable_of_meas_abs_le hrm hrb)
              fun ξ ↦ by
                have hle :=
                  sq_tdSqDiffSample_le hQ (hfnNext_mem a) (hfnCurr_mem a) (hpol_ep a) (stg a) ξ
                dsimp only [B_Z, err]; linarith
        _ = 4 * B_Z * E a i ω := by
            rw [integral_episodicVisitationCompProd M ρ (run.π i ω) (hPcal_sub (run.π_mem i hi ω))
              (stg a) hrm ⟨4 * B_Z ^ 2, hrb⟩]
            simp only [E, hi, ↓reduceDIte, integral_const, probReal_univ, one_smul]
            exact integral_const_mul _ _
  have hZ_meas : ∀ a, ∀ i < T, StronglyMeasurable[ℱ (i + 1)] (Z a i) := fun a i hi ↦ by
    simp only [Z, hi, ↓reduceIte]
    exact ((measurable_tdSqDiffSample M (hQ.measurable_of_mem (hfnNext_mem a))
      (hQ.measurable_of_mem (hfnCurr_mem a)) (hpol_ep a) (stg a)).comp
      (run.measurable_ξ i hi (stg a))).stronglyMeasurable
  have hZ_bdd : ∀ a, ∀ i < T, ∀ ω, |Z a i ω| ≤ B_Z := fun a i hi ω ↦ by
    simp only [Z, hi, ↓reduceIte]
    exact abs_tdSqDiffSample_le hQ (hfnNext_mem a) (hfnCurr_mem a) (hpol_ep a) (stg a) _
  have hE_meas : ∀ a, ∀ i < T, StronglyMeasurable[ℱ i] (E a i) := fun a i hi ↦ by
    simp only [E, hi, ↓reduceDIte]
    exact run.adapted_visitation i hi (stg a) (err a) (h_err_meas a)
      ⟨B_Z, fun sa ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact h_err_le a sa⟩
  have hE_nn : ∀ a, ∀ i < T, ∀ ω, 0 ≤ E a i ω := fun a i hi ω ↦ by
    simp only [E, hi, ↓reduceDIte]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hE_le : ∀ a, ∀ i < T, ∀ ω, E a i ω ≤ B_Z := fun a i hi ω ↦ by
    simp only [E, hi, ↓reduceDIte]
    exact (integral_mono (integrable_of_meas_abs_le (h_err_meas a) (C := B_Z) fun sa ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; exact h_err_le a sa)
      (integrable_const B_Z) (h_err_le a)).trans_eq (by simp)
  refine (freedman_self_bounding_of_sq_le hBZ_pos hδ0 hZ_meas hZ_bdd hE_meas hE_nn hE_le
    hcond hsq).trans (measureReal_mono fun ω hω a t ht ↦ ?_)
  have hfr := hω a t ht; rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfr
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans_le
    (hfr.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_congr rfl fun i _ ↦ ?_).le
      (by norm_num)) (by dsimp only [B_Z]; linarith)))
  · simp only [E, Z, i.2.trans_le ht, ↓reduceDIte, ↓reduceIte]; rfl
  · simp only [E, i.2.trans_le ht, ↓reduceDIte]; rfl

end Helpers

/-- **Simultaneous finite-net episodic empirical loss-difference bound (uniform over
`Qcal × Pcal`)**. -/
theorem episodic_finite_net_loss_diff_uniform {T : ℕ} {M : EpisodicMDP S A H} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)}
    {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {α B ε δ : ℝ} (hH : 0 < H) (hB : 0 < B) (hε : 0 < ε) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hQ : IsGeneralFAQClass M Qcal Pcal)
    {π_tilde : Fin H → S → A → ℝ} (hπ_tilde_mem : π_tilde ∈ Set.pi Set.univ Pcal)
    (hπ_tilde_gap : ∀ h s,
      0 ≤ episodicOptVVal M h.castSucc s - proxyVStage (episodicOptQVal M) π_tilde h s ∧
        episodicOptVVal M h.castSucc s - proxyVStage (episodicOptQVal M) π_tilde h s ≤
          Real.log (Fintype.card A) / B)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {Qnet : Fin H → Finset (S × A → ℝ)} {Pnet : Fin H → Finset (S → A → ℝ)} {K_Q K_P : ℕ}
    (hKQ1 : 1 ≤ K_Q) (hKP1 : 1 ≤ K_P)
    (hQnet_sub : ∀ h, (Qnet h : Set (S × A → ℝ)) ⊆ Qcal h)
    (hQnet_card : ∀ h, (Qnet h).card ≤ K_Q)
    (hQnet_cov : ∀ h, ∀ f_h ∈ Qcal h, ∃ g_h ∈ Qnet h, ∀ sa, |f_h sa - g_h sa| ≤ ε)
    (hPnet_sub : ∀ h, (Pnet h : Set (S → A → ℝ)) ⊆ Pcal h)
    (hPnet_card : ∀ h, (Pnet h).card ≤ K_P)
    (hPnet_cov : ∀ h, ∀ π_h ∈ Pcal h, ∃ π'_h ∈ Pnet h,
      ∀ s, ∑ a : A, |π_h s a - π'_h s a| ≤ 2 * ε) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t ≤ T),
      ∀ f ∈ Set.pi Set.univ Qcal, ∀ π ∈ Set.pi Set.univ Pcal,
        episodicEmpiricalLoss M Qcal
            (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (episodicOptQVal M) π_tilde -
          episodicEmpiricalLoss M Qcal
            (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) f π ≤
        -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
            (∫ sa, episodicSqBellmanErr M f h sa π
              ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
                (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h)) +
          (96 : ℝ) * (H : ℝ) ^ 3 *
            (Real.log (Real.exp 1 + ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ) +
              ε * (T : ℝ) + (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  classical
  let _ : IsProbabilityMeasure μ := run.isProb
  have hπ_tilde : IsEpisodicPolicy π_tilde := hPcal_sub hπ_tilde_mem
  let nextIdx : Fin H → Fin H := fun h ↦ ⟨min (h.1 + 1) (H - 1), by omega⟩
  let ι₁ := Σ h : Fin H, ↥(Qnet h) × ↥(Qnet (nextIdx h)) × ↥(Pnet (nextIdx h))
  let ι₂ := Σ h : Fin H, ↥(Qnet h); let ι := ι₁ ⊕ ι₂
  let f₁ : ι₁ → Fin H → S × A → ℝ := fun ⟨h, gc, gn, _⟩ ↦ if _ : h.1 + 1 < H then
    Function.update (Function.update (episodicOptQVal M) (nextIdx h) gn.1) h gc.1
    else Function.update (episodicOptQVal M) h gc.1
  let π₁ : ι₁ → Fin H → S → A → ℝ := fun ⟨h, _, _, pn⟩ ↦
    if _ : h.1 + 1 < H then Function.update π_tilde (nextIdx h) pn.1 else π_tilde
  let f₂ : ι₂ → Fin H → S × A → ℝ := fun ⟨h, gc⟩ ↦ Function.update (episodicOptQVal M) h gc.1
  let stg := Sum.elim (fun α₁ : ι₁ ↦ α₁.1) (fun α₂ : ι₂ ↦ α₂.1)
  let fnNext := Sum.elim f₁ (fun _ : ι₂ ↦ episodicOptQVal M)
  let fnCurr := Sum.elim f₁ f₂; let pol := Sum.elim π₁ (fun _ : ι₂ ↦ π_tilde)
  have hf₁_mem : ∀ α₁ : ι₁, f₁ α₁ ∈ Set.pi Set.univ Qcal := fun ⟨h, gc, gn, _⟩ h' _ ↦ by
    dsimp [f₁]; split_ifs
    exacts [update_mem_pi (update_mem_pi hQ.optQVal_mem (hQnet_sub _ gn.2)) (hQnet_sub h gc.2) h',
      update_mem_pi hQ.optQVal_mem (hQnet_sub h gc.2) h']
  have hπ₁_mem : ∀ α₁ : ι₁, π₁ α₁ ∈ Set.pi Set.univ Pcal := fun ⟨h, _, _, pn⟩ h' _ ↦ by
    dsimp [π₁]; split_ifs
    exacts [update_mem_pi (fun k ↦ hπ_tilde_mem k (Set.mem_univ k)) (hPnet_sub _ pn.2) h',
      hπ_tilde_mem h' (Set.mem_univ h')]
  have hf₂_mem : ∀ α₂ : ι₂, f₂ α₂ ∈ Set.pi Set.univ Qcal := fun ⟨h, gc⟩ h' _ ↦
    update_mem_pi hQ.optQVal_mem (hQnet_sub h gc.2) h'
  have hfreed := freedman_tdSqDiff_finite_net hH hδ0 hQ run stg fnNext fnCurr pol
    (by rintro (α₁ | α₂); exacts [hf₁_mem α₁, hQ.realizable])
    (by rintro (α₁ | α₂); exacts [hf₁_mem α₁, hf₂_mem α₂])
    (by rintro (α₁ | α₂); exacts [hPcal_sub (hπ₁_mem α₁), hπ_tilde])
  have hcard_ι₁ : Fintype.card ι₁ ≤ H * (K_Q ^ 2 * K_P) := by
    rw [Fintype.card_sigma]
    calc ∑ h : Fin H, Fintype.card (↥(Qnet h) × ↥(Qnet (nextIdx h)) × ↥(Pnet (nextIdx h)))
        ≤ ∑ _h : Fin H, (K_Q ^ 2 * K_P) := Finset.sum_le_sum fun h _ ↦ by
          simp only [Fintype.card_prod, Fintype.card_coe, sq]
          exact (Nat.mul_le_mul (hQnet_card h) (Nat.mul_le_mul (hQnet_card (nextIdx h))
            (hPnet_card (nextIdx h)))).trans_eq (Nat.mul_assoc _ _ _).symm
      _ = H * (K_Q ^ 2 * K_P) := by simp
  have hcard_ι₂ : Fintype.card ι₂ ≤ H * (K_Q ^ 2 * K_P) := by
    rw [Fintype.card_sigma]
    calc ∑ h : Fin H, Fintype.card ↥(Qnet h) ≤ ∑ _h : Fin H, K_Q :=
          Finset.sum_le_sum fun h _ ↦ by simpa only [Fintype.card_coe] using hQnet_card h
      _ = H * K_Q := by simp
      _ ≤ H * (K_Q ^ 2 * K_P) := Nat.mul_le_mul_left H (by nlinarith)
  have hcard_ι : max 1 (Fintype.card ι) ≤ 2 * (H * (K_Q ^ 2 * K_P)) :=
    max_le (by nlinarith [show 1 ≤ K_Q ^ 2 * K_P by nlinarith]) (by rw [Fintype.card_sum]; omega)
  let L_main := Real.log (Real.exp 1 + ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ)
  have hlog_ι : Real.log ((max 1 (Fintype.card ι) : ℝ) / δ) ≤ 2 * L_main := by
    have h1 : (1 : ℝ) ≤ K_Q := by exact_mod_cast hKQ1
    have h2 : (1 : ℝ) ≤ K_P := by exact_mod_cast hKP1
    have h3 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hcast : (max 1 (Fintype.card ι) : ℝ) ≤ 2 * ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) := by
      have hn : (max 1 (Fintype.card ι) : ℝ) ≤ ((2 * (H * (K_Q ^ 2 * K_P)) : ℕ) : ℝ) := by
        exact_mod_cast hcard_ι
      push_cast at hn; linarith
    have hx : (0 : ℝ) < ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ := by positivity
    have he2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two he2.le).trans_eq (Real.log_exp 1)
    have h1L : 1 ≤ L_main := (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith))
    have hlogx : Real.log (((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ) ≤ L_main :=
      Real.log_le_log hx (by linarith [Real.exp_pos 1])
    refine (Real.log_le_log (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hδ0)
      ((div_le_div_of_nonneg_right hcast hδ0.le).trans_eq (mul_div_assoc _ _ _))).trans ?_
    rw [Real.log_mul two_ne_zero hx.ne']; linarith
  refine hfreed.trans (measureReal_mono fun ω hω t ht f hf π hπ_mem ↦ ?_)
  have hπ : IsEpisodicPolicy π := hPcal_sub hπ_mem
  have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hsum_T : ∀ C : ℝ, 0 ≤ C → (∑ _i : Fin t, C) ≤ C * (T : ℝ) := fun C hC ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have h24log : 24 * (H : ℝ) ^ 2 * Real.log ((max 1 (Fintype.card ι) : ℝ) / δ) ≤
      48 * (H : ℝ) ^ 2 * L_main := by nlinarith [show 0 ≤ (H : ℝ) ^ 2 by positivity]
  let f_eps : Fin H → S × A → ℝ := fun h ↦
    Classical.choose (hQnet_cov h (f h) (hf h (Set.mem_univ h)))
  have hf_eps_spec := fun h ↦ Classical.choose_spec (hQnet_cov h (f h) (hf h (Set.mem_univ h)))
  have hf_eps_mem : f_eps ∈ Set.pi Set.univ Qcal := fun h _ ↦ hQnet_sub h (hf_eps_spec h).1
  let π_eps : Fin H → S → A → ℝ := fun h ↦
    Classical.choose (hPnet_cov h (π h) (hπ_mem h (Set.mem_univ h)))
  have hπ_eps_spec := fun h ↦ Classical.choose_spec (hPnet_cov h (π h) (hπ_mem h (Set.mem_univ h)))
  have hπ_eps_mem : π_eps ∈ Set.pi Set.univ Pcal := fun h _ ↦ hPnet_sub h (hπ_eps_spec h).1
  have hπ_eps : IsEpisodicPolicy π_eps := hPcal_sub hπ_eps_mem
  let D_t : Fin H → List ((S × A) × S) := fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)
  have h_step1_stage : ∀ h : Fin H, -episodicStageLoss M (Qcal h) (D_t h) f π h ≤
      -(1 / 2) * ∑ i : Fin t, (∫ sa, episodicSqBellmanErr M f h sa π
          ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h)) +
        48 * (H : ℝ) ^ 2 * L_main + 32 * (H : ℝ) ^ 2 * ε * (T : ℝ) := fun h ↦ by
    have hexcess_le := sum_episodicExcessLossSample_le_episodicStageLoss M (Qcal h) (D_t h) f hπ h
      (hQ.bellman_complete hπ_mem hf h (Set.mem_univ h))
    rw [show ((D_t h).map (episodicExcessLossSample M f π h)).sum =
        ∑ i : Fin t, episodicExcessLossSample M f π h (run.ξ i.1 h ω) by
      dsimp [D_t]; rw [List.map_ofFn, List.sum_ofFn]; rfl] at hexcess_le
    let α₁ : ι₁ := ⟨h, ⟨f_eps h, (hf_eps_spec h).1⟩,
      ⟨f_eps (nextIdx h), (hf_eps_spec (nextIdx h)).1⟩,
      ⟨π_eps (nextIdx h), (hπ_eps_spec (nextIdx h)).1⟩⟩
    have hloc := local_congr_bellman_and_excess M (f₁ := f_eps) (f₂ := f₁ α₁) (π₁ := π_eps)
      (π₂ := π₁ α₁) h (by dsimp [f₁, α₁]; split_ifs <;> simp)
      (fun hlt ↦ by
        have hidx : (⟨h.1 + 1, hlt⟩ : Fin H) = nextIdx h := by ext; dsimp [nextIdx]; omega
        have hne : nextIdx h ≠ h := fun heq ↦ by
          have hv := congr_arg Fin.val heq; dsimp [nextIdx] at hv; omega
        rw [hidx]; dsimp [f₁, α₁]; simp [hlt, Function.update_of_ne hne])
      (fun hlt ↦ by
        have hidx : (⟨h.1 + 1, hlt⟩ : Fin H) = nextIdx h := by ext; dsimp [nextIdx]; omega
        rw [hidx]; dsimp [π₁, α₁]; simp [hlt])
    have hfr_α₁ := hω (Sum.inl α₁) t ht; rw [Finset.sum_sub_distrib] at hfr_α₁
    have hZ_α₁ : ∀ i : Fin t, tdSqDiffSample M (fnNext (Sum.inl α₁)) (fnCurr (Sum.inl α₁))
        (pol (Sum.inl α₁)) (stg (Sum.inl α₁)) (run.ξ i.1 (stg (Sum.inl α₁)) ω) =
        episodicExcessLossSample M f_eps π_eps h (run.ξ i.1 h ω) := fun i ↦ by
      simp only [fnNext, fnCurr, pol, stg, Sum.elim_inl]; dsimp only [α₁]
      rw [hloc.2 _]; dsimp only [tdSqDiffSample]; rw [episodicExcessLossSample_apply]
    have hE_α₁ : ∀ i : Fin t, (∫ sa, (episodicBellmanOp M (pol (Sum.inl α₁))
          (fnNext (Sum.inl α₁)) (stg (Sum.inl α₁)) sa -
          fnCurr (Sum.inl α₁) (stg (Sum.inl α₁)) sa) ^ 2
        ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) (stg (Sum.inl α₁)))) =
        ∫ sa, episodicSqBellmanErr M f_eps h sa π_eps
          ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h) := fun i ↦ by
      simp only [fnNext, fnCurr, pol, stg, Sum.elim_inl]; dsimp only [α₁]
      refine integral_congr_ae (Filter.Eventually.of_forall fun sa ↦ ?_)
      dsimp only; rw [← episodicSqBellmanErr_apply]; exact (hloc.1 sa).symm
    simp_rw [hZ_α₁, hE_α₁] at hfr_α₁
    have hpert_X : (-∑ i : Fin t, episodicExcessLossSample M f π h (run.ξ i.1 h ω)) -
          (-∑ i : Fin t, episodicExcessLossSample M f_eps π_eps h (run.ξ i.1 h ω)) ≤
        26 * (H : ℝ) ^ 2 * ε * (T : ℝ) := by
      rw [show (-∑ i : Fin t, episodicExcessLossSample M f π h (run.ξ i.1 h ω)) -
          (-∑ i : Fin t, episodicExcessLossSample M f_eps π_eps h (run.ξ i.1 h ω)) =
        ∑ i : Fin t, (episodicExcessLossSample M f_eps π_eps h (run.ξ i.1 h ω) -
          episodicExcessLossSample M f π h (run.ξ i.1 h ω)) by rw [Finset.sum_sub_distrib]; ring]
      exact (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_sub_comm]; exact abs_episodicExcessLossSample_sub_le hQ hf hf_eps_mem hπ hπ_eps
          hε.le (fun h' sa' ↦ (hf_eps_spec h').2 sa') (fun h' s'' ↦ (hπ_eps_spec h').2 s'') h
          (run.ξ i.1 h ω))).trans (hsum_T _ (by positivity))
    have hpert_E : (∑ i : Fin t, ∫ sa, episodicSqBellmanErr M f h sa π
          ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h)) -
        (∑ i : Fin t, ∫ sa, episodicSqBellmanErr M f_eps h sa π_eps
          ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h)) ≤
        12 * (H : ℝ) ^ 2 * ε * (T : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
        (hsum_T (12 * (H : ℝ) ^ 2 * ε) (by positivity))
      let ν := episodicVisitationMeasure M ρ (run.π i.1 ω)
        (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h
      have hi1 := integrable_episodicSqBellmanErr hQ hf hπ h ν
      have hi2 := integrable_episodicSqBellmanErr hQ hf_eps_mem hπ_eps h ν
      rw [← integral_sub hi1 hi2]
      exact (integral_mono (hi1.sub hi2) (integrable_const (12 * (H : ℝ) ^ 2 * ε)) fun sa ↦
        (le_abs_self _).trans (abs_episodicSqBellmanErr_sub_le hQ hf hf_eps_mem hπ hπ_eps hε.le
          (fun h' sa' ↦ (hf_eps_spec h').2 sa') (fun h' s'' ↦ (hπ_eps_spec h').2 s'')
          h sa)).trans_eq (by simp)
    linarith
  have h_step2_stage : ∀ h : Fin H,
      episodicStageLoss M (Qcal h) (D_t h) (episodicOptQVal M) π_tilde h ≤
        48 * (H : ℝ) ^ 2 * L_main + 4 * (H : ℝ) * ε * (T : ℝ) +
          4 * (H : ℝ) * (T : ℝ) * (Real.log (Fintype.card A) / B) := fun h ↦ by
    let S_fn : (S × A → ℝ) → ℝ := fun g_h ↦ ((D_t h).map (fun ξ ↦ ∑ a' : A,
      stageNextPolicy π_tilde h ξ.2 a' * (M.r h ξ.1 +
        (if hlt : h.1 + 1 < H then episodicOptQVal M ⟨h.1 + 1, hlt⟩ (ξ.2, a') else 0) -
        g_h ξ.1) ^ 2)).sum
    have hS_eq : ∀ g_h : S × A → ℝ, S_fn g_h = ∑ i : Fin t, ∑ a' : A,
        stageNextPolicy π_tilde h (run.ξ i.1 h ω).2 a' * episodicTDResidual M (episodicOptQVal M)
          (Function.update (episodicOptQVal M) h g_h) h (run.ξ i.1 h ω) a' ^ 2 := fun g_h ↦ by
      dsimp [S_fn, D_t]; rw [List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [episodicTDResidual_apply]
    rw [show episodicStageLoss M (Qcal h) (D_t h) (episodicOptQVal M) π_tilde h =
        S_fn (episodicOptQVal M h) - sInf (S_fn '' Qcal h) by
      rw [episodicStageLoss_def]; simp_rw [episodicTDResidual_apply]; rfl, sub_le_comm]
    refine le_csInf ((hQ.nonempty_stage h).image S_fn) ?_
    rintro _ ⟨g_h, hg_mem, rfl⟩; rw [sub_le_comm]
    let g_full := Function.update (episodicOptQVal M) h g_h
    have hg_full_mem : g_full ∈ Set.pi Set.univ Qcal :=
      fun h' _ ↦ update_mem_pi hQ.optQVal_mem hg_mem h'
    obtain ⟨g_eps_h, hg_eps_in, hg_eps_dist⟩ := hQnet_cov h g_h hg_mem
    let α₂ : ι₂ := ⟨h, ⟨g_eps_h, hg_eps_in⟩⟩
    have hfr_α₂ := hω (Sum.inr α₂) t ht; rw [Finset.sum_sub_distrib] at hfr_α₂
    have hsum_E_nn : 0 ≤ ∑ i : Fin t, ∫ sa, (episodicBellmanOp M (pol (Sum.inr α₂))
          (fnNext (Sum.inr α₂)) (stg (Sum.inr α₂)) sa -
          fnCurr (Sum.inr α₂) (stg (Sum.inr α₂)) sa) ^ 2
        ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) (stg (Sum.inr α₂))) :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hpert_Y : ∑ i : Fin t, (tdSqDiffSample M (episodicOptQVal M) (f₂ α₂) π_tilde h
          (run.ξ i.1 h ω) - tdSqDiffSample M (episodicOptQVal M) g_full π_tilde h
          (run.ξ i.1 h ω)) ≤ 4 * (H : ℝ) * ε * (T : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by
        rw [abs_sub_comm]; exact abs_tdSqDiffSample_opt_sub_le hQ hg_full_mem (hf₂_mem α₂)
          hπ_tilde h (fun sa ↦ by simpa [g_full, f₂, α₂] using hg_eps_dist sa)
          (run.ξ i.1 h ω))).trans (hsum_T _ (by positivity))
    have hopt_diff : ∑ i : Fin t, episodicExcessLossSample M (episodicOptQVal M) π_tilde h
          (run.ξ i.1 h ω) ≤ 4 * (H : ℝ) * (T : ℝ) * (Real.log (Fintype.card A) / B) :=
      ((Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (abs_episodicExcessLossSample_opt_le
        hQ hπ_tilde hB hπ_tilde_gap h (run.ξ i.1 h ω))).trans
        (hsum_T _ (mul_nonneg (by positivity) (div_nonneg hlogA_nn hB.le)))).trans_eq (by ring)
    have hdecomp : S_fn (episodicOptQVal M h) - S_fn g_h =
        (∑ i : Fin t, episodicExcessLossSample M (episodicOptQVal M) π_tilde h (run.ξ i.1 h ω)) +
        ∑ i : Fin t, (-tdSqDiffSample M (episodicOptQVal M) g_full π_tilde h (run.ξ i.1 h ω)) := by
      rw [hS_eq (episodicOptQVal M h), hS_eq g_h, Function.update_eq_self,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [episodicExcessLossSample_apply]; dsimp [tdSqDiffSample, g_full]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hneg_diff : (∑ i : Fin t, (-tdSqDiffSample M (episodicOptQVal M) g_full π_tilde h
          (run.ξ i.1 h ω))) + (∑ i : Fin t, tdSqDiffSample M (fnNext (Sum.inr α₂))
          (fnCurr (Sum.inr α₂)) (pol (Sum.inr α₂)) (stg (Sum.inr α₂))
          (run.ξ i.1 (stg (Sum.inr α₂)) ω)) =
        ∑ i : Fin t, (tdSqDiffSample M (episodicOptQVal M) (f₂ α₂) π_tilde h (run.ξ i.1 h ω) -
          tdSqDiffSample M (episodicOptQVal M) g_full π_tilde h (run.ξ i.1 h ω)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [fnNext, fnCurr, pol, stg, Sum.elim_inr]; ring
    linarith
  have hsum1 : -episodicEmpiricalLoss M Qcal D_t f π ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H, (∫ sa, episodicSqBellmanErr M f h sa π
          ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h)) +
        48 * (H : ℝ) ^ 3 * L_main + 32 * (H : ℝ) ^ 3 * ε * (T : ℝ) := by
    rw [episodicEmpiricalLoss_apply, ← Finset.sum_neg_distrib]
    refine (Finset.sum_le_sum fun h _ ↦ h_step1_stage h).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum2 : episodicEmpiricalLoss M Qcal D_t (episodicOptQVal M) π_tilde ≤
      48 * (H : ℝ) ^ 3 * L_main + 4 * (H : ℝ) ^ 2 * ε * (T : ℝ) +
        4 * (H : ℝ) ^ 2 * (T : ℝ) * (Real.log (Fintype.card A) / B) := by
    rw [episodicEmpiricalLoss_apply]
    refine (Finset.sum_le_sum fun h _ ↦ h_step2_stage h).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hH2_le_H3 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 3 := by nlinarith
  have heps_term : 4 * (H : ℝ) ^ 2 * ε * (T : ℝ) ≤ 4 * (H : ℝ) ^ 3 * ε * (T : ℝ) := by
    nlinarith [show 0 ≤ ε * (T : ℝ) by positivity]
  have hgap_nn : 0 ≤ (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) := by positivity
  have hgap_eq : 4 * (H : ℝ) ^ 2 * (T : ℝ) * (Real.log (Fintype.card A) / B) =
      4 * (H : ℝ) ^ 3 * ((T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) := by
    have hH_ne : (H : ℝ) ≠ 0 := by positivity
    field_simp [hB.ne', hH_ne]
  have hH3 : 0 ≤ (H : ℝ) ^ 3 := by positivity
  have hεT : 0 ≤ ε * (T : ℝ) := by positivity
  have h36 : 36 * (H : ℝ) ^ 3 * ε * (T : ℝ) ≤ 96 * (H : ℝ) ^ 3 * (ε * (T : ℝ)) := by
    nlinarith only [hH3, hεT]
  have h4 : 4 * (H : ℝ) ^ 3 * ((T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) ≤
      96 * (H : ℝ) ^ 3 * ((T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) := by
    nlinarith only [hH3, hgap_nn]
  change episodicEmpiricalLoss M Qcal D_t (episodicOptQVal M) π_tilde -
      episodicEmpiricalLoss M Qcal D_t f π ≤
    -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H, (∫ sa, episodicSqBellmanErr M f h sa π
        ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans_le ht) ω)) h)) +
      (96 : ℝ) * (H : ℝ) ^ 3 *
        (L_main + ε * (T : ℝ) + (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))
  linarith only [hsum1, hsum2, heps_term, hgap_eq, h36, h4]

/-- **Simultaneous finite-net episodic empirical loss-difference bound along an
`EpisodicVACRun`**: specializes `episodic_finite_net_loss_diff_uniform` to
`(run.f t ω, run.π t ω)`. -/
theorem episodic_finite_net_loss_diff_bound {T : ℕ} {M : EpisodicMDP S A H} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)}
    {Pcal : Fin H → Set (S → A → ℝ)}
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ Pcal → IsEpisodicPolicy π}
    {α B ε δ : ℝ} (hH : 0 < H) (_hT : 0 < T) (hB : 0 < B) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hQ : IsGeneralFAQClass M Qcal Pcal)
    {π_tilde : Fin H → S → A → ℝ} (hπ_tilde_mem : π_tilde ∈ Set.pi Set.univ Pcal)
    (hπ_tilde_gap : ∀ h s,
      0 ≤ episodicOptVVal M h.castSucc s - proxyVStage (episodicOptQVal M) π_tilde h s ∧
        episodicOptVVal M h.castSucc s - proxyVStage (episodicOptQVal M) π_tilde h s ≤
          Real.log (Fintype.card A) / B)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal Pcal hPcal_sub α T μ ℱ)
    {Qnet : Fin H → Finset (S × A → ℝ)} {Pnet : Fin H → Finset (S → A → ℝ)} {K_Q K_P : ℕ}
    (hKQ1 : 1 ≤ K_Q) (hKP1 : 1 ≤ K_P)
    (hQnet_sub : ∀ h, (Qnet h : Set (S × A → ℝ)) ⊆ Qcal h)
    (hQnet_card : ∀ h, (Qnet h).card ≤ K_Q)
    (hQnet_cov : ∀ h, ∀ f_h ∈ Qcal h, ∃ g_h ∈ Qnet h, ∀ sa, |f_h sa - g_h sa| ≤ ε)
    (hPnet_sub : ∀ h, (Pnet h : Set (S → A → ℝ)) ⊆ Pcal h)
    (hPnet_card : ∀ h, (Pnet h).card ≤ K_P)
    (hPnet_cov : ∀ h, ∀ π_h ∈ Pcal h, ∃ π'_h ∈ Pnet h,
      ∀ s, ∑ a : A, |π_h s a - π'_h s a| ≤ 2 * ε) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (episodicOptQVal M) π_tilde -
        episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        (96 : ℝ) * (H : ℝ) ^ 3 *
          (Real.log (Real.exp 1 + ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ) +
            ε * (T : ℝ) + (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  exact (episodic_finite_net_loss_diff_uniform hH hB hε hδ0 hδ1 hQ hπ_tilde_mem hπ_tilde_gap run
    hKQ1 hKP1 hQnet_sub hQnet_card hQnet_cov hPnet_sub hPnet_card hPnet_cov).trans
    (measureReal_mono fun ω hω t ht ↦ hω t ht.le (run.f t ω) (run.f_mem t ht ω)
      (run.π t ω) (run.π_mem t ht ω))

/-- **General function approximation empirical loss-difference bound** at scale
`1 / (T * max 1 B)`. -/
theorem general_fa_loss_diff_bound {T : ℕ} {M : EpisodicMDP S A H} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)}
    {B α δ : ℝ} (hH : 0 < H) (hT : 0 < T) (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B) → IsEpisodicPolicy π}
    (hQ : IsGeneralFAQClass M Qcal (generalFAPolicyClass Qcal B))
    (hcov : HasFiniteSupCovering Qcal)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub α T μ ℱ) :
    let ε_B : ℝ≥0 := ⟨1 / ((T : ℝ) * max 1 B), by positivity⟩
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) -
        episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        (288 : ℝ) * (H : ℝ) ^ 3 *
          (Real.log ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) +
            Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  classical
  intro ε_B; let _ : IsProbabilityMeasure μ := run.isProb
  have hεB_pos : 0 < ε_B := by change (0 : ℝ) < 1 / ((T : ℝ) * max 1 B); positivity
  have hfin_B := (hasFiniteSupCovering_iff.mp hcov) ε_B hεB_pos
  let N_max := (qClassSupCoveringMax Qcal ε_B).toNat
  have hN1 : 1 ≤ N_max :=
    one_le_toNat_qClassSupCoveringMax ⟨0, hH⟩ (hQ.nonempty_stage ⟨0, hH⟩) hfin_B
  have hQ_ex := fun h : Fin H ↦ exists_finset_sup_net_of_lt_top hfin_B h (hQ.nonempty_stage h)
  let Qnet := fun h : Fin H ↦ Classical.choose (hQ_ex h)
  have hQnet_spec := fun h : Fin H ↦ Classical.choose_spec (hQ_ex h)
  have hεB_le_Q : (ε_B : ℝ) ≤ 1 / (T : ℝ) := one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_right (Nat.cast_nonneg T) (le_max_left 1 B))
  have hεB_le_B : (ε_B : ℝ) ≤ (1 / (T : ℝ)) / B := by
    rw [div_div]; exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right 1 B) (Nat.cast_nonneg T))
  have hP_ex : ∀ h : Fin H, ∃ Pnet_h : Finset (S → A → ℝ),
      (Pnet_h : Set (S → A → ℝ)) ⊆ generalFAPolicyClass Qcal B h ∧
      Pnet_h.card ≤ (Qnet h).card ∧ ∀ π_h ∈ generalFAPolicyClass Qcal B h, ∃ π'_h ∈ Pnet_h,
        ∀ s, ∑ a : A, |π_h s a - π'_h s a| ≤ 2 * (1 / (T : ℝ)) := fun h ↦
    exists_finset_generalFAPolicy_l1_net hB (hQnet_spec h).1 fun Q_h hQm ↦ by
      rcases (hQnet_spec h).2.2.2 Q_h hQm with ⟨Q'_h, hQ'm, hQ'd⟩
      exact ⟨Q'_h, hQ'm, fun sa ↦ (hQ'd sa).trans hεB_le_B⟩
  let Pnet := fun h : Fin H ↦ Classical.choose (hP_ex h)
  have hP_spec := fun h : Fin H ↦ Classical.choose_spec (hP_ex h)
  have hbase := episodic_finite_net_loss_diff_bound hH hT hB (by positivity : 0 < 1 / (T : ℝ))
    hδ0 hδ1 hQ (generalFABoltzmannOptPolicy_mem hQ B) (general_fa_opt_value_diff_stage M hB)
    run hN1 hN1 (fun h ↦ (hQnet_spec h).1) (fun h ↦ (hQnet_spec h).2.2.1)
    (fun h f_h hfm ↦ let ⟨g_h, hgm, hgd⟩ := (hQnet_spec h).2.2.2 f_h hfm
      ⟨g_h, hgm, fun sa ↦ (hgd sa).trans hεB_le_Q⟩)
    (fun h ↦ (hP_spec h).1) (fun h ↦ (hP_spec h).2.1.trans (hQnet_spec h).2.2.1)
    (fun h ↦ (hP_spec h).2.2)
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have hN_real : (1 : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast hN1
  have hN3_real : (1 : ℝ) ≤ (N_max : ℝ) ^ 3 := one_le_pow₀ hN_real
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog_split : Real.log (Real.exp 1 + ((N_max : ℝ) ^ 2 * (N_max : ℝ) * (H : ℝ)) / δ) ≤
      3 * Real.log (N_max : ℝ) + Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ) := by
    have hnum : ((N_max : ℝ) ^ 2 * (N_max : ℝ) * (H : ℝ)) / δ ≤
        (N_max : ℝ) ^ 3 * ((T : ℝ) * (H : ℝ) / δ) := by
      rw [show (N_max : ℝ) ^ 2 * (N_max : ℝ) = (N_max : ℝ) ^ 3 by ring, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by nlinarith [show 0 ≤ (N_max : ℝ) ^ 3 * (H : ℝ) by positivity]) hδ0.le
    have he_le : Real.exp 1 ≤ (N_max : ℝ) ^ 3 * Real.exp 1 :=
      le_mul_of_one_le_left (Real.exp_pos 1).le hN3_real
    have harg : Real.exp 1 + ((N_max : ℝ) ^ 2 * (N_max : ℝ) * (H : ℝ)) / δ ≤
        (N_max : ℝ) ^ 3 * (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ) := by linarith
    refine (Real.log_le_log (by positivity) harg).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  have hepsT_eq : (1 / (T : ℝ)) * (T : ℝ) = 1 := one_div_mul_cancel (by positivity)
  have h1_le_log : 1 ≤ Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [show 0 ≤ (T : ℝ) * (H : ℝ) / δ by positivity]))
  have hlogN_nn : 0 ≤ Real.log (N_max : ℝ) := Real.log_nonneg hN_real
  have hgap_nn : 0 ≤ (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) (Real.log_nonneg
      (Nat.one_le_cast.mpr Fintype.card_pos))) (by positivity)
  have hH3_nn : 0 ≤ (H : ℝ) ^ 3 := by positivity
  rw [hepsT_eq]; nlinarith

/-- Verbatim unshifted-logarithm corollary of `general_fa_loss_diff_bound` when `1 ≤ B` and
`Real.exp 1 ≤ T * H / δ`. -/
theorem general_fa_loss_diff_bound_of_one_le {T : ℕ} {M : EpisodicMDP S A H} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)}
    {B α δ : ℝ} (hH : 0 < H) (hT : 0 < T) (hB1 : 1 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hexp : Real.exp 1 ≤ (T : ℝ) * (H : ℝ) / δ)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B) → IsEpisodicPolicy π}
    (hQ : IsGeneralFAQClass M Qcal (generalFAPolicyClass Qcal B))
    (hcov : HasFiniteSupCovering Qcal)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub α T μ ℱ) :
    let ε_B : ℝ≥0 := ⟨(1 / (T : ℝ)) / B, by positivity⟩
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) -
        episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        (576 : ℝ) * (H : ℝ) ^ 3 *
          (Real.log ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) +
            Real.log ((T : ℝ) * (H : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  intro ε_B; let _ : IsProbabilityMeasure μ := run.isProb
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hε_eq : (⟨1 / ((T : ℝ) * max 1 B), by positivity⟩ : ℝ≥0) = ε_B := by
    ext; change 1 / ((T : ℝ) * max 1 B) = (1 / (T : ℝ)) / B; rw [max_eq_right hB1, div_div]
  have hbase := general_fa_loss_diff_bound hH hT hB hδ0 hδ1 hQ hcov run
  dsimp only at hbase; rw [hε_eq] at hbase
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two he2.le).trans_eq (Real.log_exp 1)
  have h1_le : 1 ≤ Real.log ((T : ℝ) * (H : ℝ) / δ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hlog_shift : Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ) ≤
      2 * Real.log ((T : ℝ) * (H : ℝ) / δ) := calc
    Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ)
        ≤ Real.log (2 * ((T : ℝ) * (H : ℝ) / δ)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log ((T : ℝ) * (H : ℝ) / δ) := Real.log_mul two_ne_zero (by positivity)
    _ ≤ 2 * Real.log ((T : ℝ) * (H : ℝ) / δ) := by linarith
  have hlogN_nn : 0 ≤ Real.log ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) := Real.log_nonneg (by
    exact_mod_cast one_le_toNat_qClassSupCoveringMax ⟨0, hH⟩ (hQ.nonempty_stage ⟨0, hH⟩)
      ((hasFiniteSupCovering_iff.mp hcov) ε_B (by change (0 : ℝ) < (1 / (T : ℝ)) / B; positivity)))
  have hgap_nn : 0 ≤ (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) (Real.log_nonneg
      (Nat.one_le_cast.mpr Fintype.card_pos))) (by positivity)
  have hH3_nn : 0 ≤ (H : ℝ) ^ 3 := by positivity
  nlinarith

end FiniteNetLossDiff


end Papers.arxiv_2506_22401
