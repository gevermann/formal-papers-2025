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

public import Papers.arxiv_2506_22401.EpisodicLinearDefs
public import Papers.arxiv_2506_22401.EpisodicLossEngine

/-!
# Episodic Linear MDP Regret Bound for Value-Incentivized Actor-Critic

This module formalizes Section 3.2 (`thm:Q_opt_regret_finite`) and Appendix A (`lm:loss_diff_finite`
and the main proof of `thm:Q_opt_regret_finite`) of Tong Yang, Bo Dai, Lin Xiao, and Yuejie Chi,
*"Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for Sample-Efficient
Online RL"* (`arXiv:2506.22401v1`), under standard Lean axioms.

## Source correspondence

- Linear MDP to general function approximation bridge: `IsEpisodicLinearMDP.isGeneralFAQClass`,
  `IsEpisodicLinearMDP.hasLowGEC`, and `IsEpisodicLinearMDP.hasFiniteSupCovering`.
- `appendix_proof_RL_finite.tex` (`lm:loss_diff_finite`, lines 80–90 and 233–560):
  `episodic_linear_loss_diff_bound_sharp`, `episodic_linear_loss_diff_bound`, and
  `episodic_linear_loss_diff_bound_of_one_le`.
- `onlineRL.tex` §3.2 (`thm:Q_opt_regret_finite`, lines 128–143) and
  `appendix_proof_RL_finite.tex` (lines 52–138): `episodic_linear_vac_regret_bound` and
  `episodic_linear_vac_regret_bound_of_exp_le`.
- Unshifted-logarithm small-`T` boundary counterexample:
  `exists_episodic_linear_unshifted_log_counterexample`.
-/

public section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Linear MDP to General Function Approximation Bridge -/

section LinearToGeneralFA
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H d : ℕ}
  {M : EpisodicMDP S A H} {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)}
  {ζ : Fin H → EuclideanSpace ℝ (Fin d)} {μ_s : Fin H → Fin d → MeasureTheory.SignedMeasure S}

/-- Every episodic linear MDP critic class `linearQClass φ` satisfies `IsGeneralFAQClass`
relative to `logLinearPolicyClass φ B`. -/
theorem IsEpisodicLinearMDP.isGeneralFAQClass (hlin : IsEpisodicLinearMDP M d φ ζ μ_s) (B : ℝ) :
    IsGeneralFAQClass M (linearQClass φ) (logLinearPolicyClass φ B) where
  realizable := hlin.episodicOptQVal_mem_linearQClass
  bellman_complete _ hπ _ hf := hlin.episodicBellmanOp_mem_linearQClass
    (isEpisodicPolicy_of_mem_logLinearPolicyClass hlin.measurable_φ hπ) hf
  measurable_mem h _ hf := measurable_of_mem_linearQClass (hlin.measurable_φ h) hf
  norm_le _ _ hf sa := abs_le_of_mem_linearQClass hf sa

omit [Nonempty A] in
/-- Every episodic linear MDP with `0 < d` satisfies `HasLowGEC` relative to `linearQClass φ` and
`logLinearPolicyClass φ B`. -/
theorem IsEpisodicLinearMDP.hasLowGEC (hlin : IsEpisodicLinearMDP M d φ ζ μ_s) (hd : 0 < d)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (B : ℝ) (T : ℕ)
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass φ B) → IsEpisodicPolicy π) :
    HasLowGEC M ρ (linearQClass φ) (logLinearPolicyClass φ B) hPcal_sub T := by
  rw [hasLowGEC_iff]; intro lam_tilde hlam
  by_cases hHT : 0 < H ∧ 0 < T
  · rcases hHT with ⟨hH, hT⟩
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    let reg : ℝ := lam_tilde / ((H : ℝ) * (d : ℝ))
    have hreg : 0 < reg := by dsimp only [reg]; positivity
    let I_T : ℝ := episodicLinearInfoDim d T reg
    have hI_nn : 0 ≤ I_T := episodicLinearInfoDim_nonneg hd T hreg
    let d_val : ℝ := max ((H : ℝ) * I_T) (36 * (H : ℝ) ^ 3 * I_T ^ 2 / (T : ℝ))
    have hd_nn : 0 ≤ d_val := le_trans (by positivity) (le_max_left _ _)
    refine ⟨d_val, satisfiesGECBound_iff.mpr ⟨hd_nn, fun f_seq π_seq hf hπ η hη ↦ ?_⟩⟩
    have hvd := episodic_linear_value_diff_bound hlin hd ρ T f_seq hf π_seq
      (fun t ht ↦ hPcal_sub (hπ t ht)) hη hreg
    have hsum_le : (∑ t ∈ Finset.range T,
          (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t))) ≤
        ∑ t ∈ Finset.range T,
          |proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)| :=
      Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    have hbell_eq : (∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
          ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
            ∂(episodicVisitationMeasure M ρ (π_seq i.1)
              (hPcal_sub (hπ i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))))
              h)) =
        ∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
          ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
            ∂(episodicVisitationMeasure M ρ (π_seq i.1)
              (hPcal_sub (hπ i.1 (i.2.trans t.2))) h) := by
      let g : (t : ℕ) → t < T → ℝ := fun t ht ↦ ∑ i : Fin t, ∑ h : Fin H,
        ∫ sa, episodicSqBellmanErr M (f_seq t) h sa (π_seq t)
          ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans ht))) h)
      have hinner : ∀ t : {t // t ∈ Finset.range T},
          (∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
            ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
              ∂(episodicVisitationMeasure M ρ (π_seq i.1)
                (hPcal_sub (hπ i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))))
                h)) = g t.1 (Finset.mem_range.mp t.2) := fun t ↦ by
        refine Finset.sum_bij (fun i _ ↦ (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin t.1))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
          (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩)
          fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl fun t _ ↦ hinner t]
      exact Finset.sum_bij (fun t _ ↦ (⟨t.1, Finset.mem_range.mp t.2⟩ : Fin T))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
        (fun t _ ↦ ⟨⟨t.1, Finset.mem_range.mpr t.2⟩, Finset.mem_attach _ _, rfl⟩)
        fun _ _ ↦ rfl
    have hreg_term : (H : ℝ) ^ 2 * reg * (d : ℝ) * (T : ℝ) = lam_tilde * (H : ℝ) * (T : ℝ) := by
      dsimp only [reg]; field_simp [hH_pos.ne', hd_pos.ne']
    have hdiv_le : ((H : ℝ) / η) * I_T ≤ d_val / η := by
      rw [show ((H : ℝ) / η) * I_T = ((H : ℝ) * I_T) / η by ring]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hη.le
    have hsqrt_le : 6 * (H : ℝ) ^ 2 * I_T ≤ Real.sqrt (d_val * (H : ℝ) * (T : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * (H : ℝ) ^ 2 * I_T)]
      refine Real.sqrt_le_sqrt ?_
      have hsq_eq : (6 * (H : ℝ) ^ 2 * I_T) ^ 2 =
          (36 * (H : ℝ) ^ 3 * I_T ^ 2 / (T : ℝ)) * (H : ℝ) * (T : ℝ) := by
        field_simp [hT_pos.ne']; ring
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hH_pos.le)
        hT_pos.le
    have hexpand : (6 * (H : ℝ) ^ 2 + (H : ℝ) / η) * I_T =
        6 * (H : ℝ) ^ 2 * I_T + ((H : ℝ) / η) * I_T := by ring
    change _ ≤ _ at hvd; rw [hbell_eq, hreg_term] at hvd
    linarith only [hsum_le, hvd, hexpand, hdiv_le, hsqrt_le]
  · refine ⟨0, satisfiesGECBound_iff.mpr ⟨le_rfl, fun f_seq π_seq _ hπ η hη ↦ ?_⟩⟩
    have hlhs : ∑ t ∈ Finset.range T,
        (proxyVInit H ρ (f_seq t) (π_seq t) - episodicVInit M ρ (π_seq t)) = 0 := by
      rcases not_and_or.mp hHT with hH0 | hT0
      · obtain rfl : H = 0 := by omega
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [proxyVInit_zero, episodicVInit_eq_proxyVInit, proxyVInit_zero, sub_self]
      · obtain rfl : T = 0 := by omega
        simp
    have hS_nn : 0 ≤ ∑ t : Fin T, ∑ i : Fin t.1, ∑ h : Fin H,
        ∫ sa, episodicSqBellmanErr M (f_seq t.1) h sa (π_seq t.1)
          ∂(episodicVisitationMeasure M ρ (π_seq i.1) (hPcal_sub (hπ i.1 (i.2.trans t.2))) h) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ episodicSqBellmanErr_nonneg _ _ _ _ _
    rw [hlhs]; positivity

omit [Fintype A] [Nonempty A] in
/-- Every episodic linear MDP critic class `linearQClass φ` has finite uniform `ℓ_∞` covering
numbers at every positive scale `ε > 0`. -/
theorem IsEpisodicLinearMDP.hasFiniteSupCovering (hlin : IsEpisodicLinearMDP M d φ ζ μ_s) :
    HasFiniteSupCovering (linearQClass φ) := by
  classical
  rw [hasFiniteSupCovering_iff]; intro ε hε
  rw [qClassSupCoveringMax_apply]
  let K : ℕ := Nat.floor ((1 + 2 * ((H : ℝ) * Real.sqrt d) / (ε : ℝ)) ^ d)
  refine lt_of_le_of_lt (iSup_le fun h : Fin H ↦ ?_) (ENat.natCast_lt_top K)
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_norm_cover_subset_closedBall_euclidean
    (by positivity : 0 ≤ (H : ℝ) * Real.sqrt d) (NNReal.coe_pos.mpr hε)
    (linearQParamSet_subset_closedBall φ h)
  let C : Finset (UniformFun (S × A) ℝ) := N.image (fun θ ↦ UniformFun.ofFun (linearQFunc (φ h) θ))
  have hC_sub : (C : Set (UniformFun (S × A) ℝ)) ⊆ UniformFun.ofFun '' linearQClass φ h := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨θ, hθN, rfl⟩
    exact ⟨linearQFunc (φ h) θ,
      mem_linearQClass_iff.mpr ⟨θ, hN_sub (Finset.mem_coe.mp hθN), rfl⟩, rfl⟩
  have hC_cov : Metric.IsCover ε (UniformFun.ofFun '' linearQClass φ h)
      (C : Set (UniformFun (S × A) ℝ)) := by
    rintro _ ⟨f_h, hf_h, rfl⟩
    rcases mem_linearQClass_iff.mp hf_h with ⟨θ, hθ, rfl⟩
    obtain ⟨θ', hθ'N, hθ'_dist⟩ := hN_cov θ hθ
    refine ⟨UniformFun.ofFun (linearQFunc (φ h) θ'),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hθ'N), ?_⟩
    refine UniformFun.edist_le.mpr fun sa ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
      ENNReal.coe_toReal]
    exact (abs_linearQFunc_sub_le (φ h) θ θ' sa).trans
      ((mul_le_mul_of_nonneg_right (hlin.norm_φ_le h sa) (norm_nonneg _)).trans
        ((one_mul _).trans_le hθ'_dist))
  have hcard_le : C.card ≤ K := Finset.card_image_le.trans (Nat.le_floor hN_card)
  calc Metric.coveringNumber ε (UniformFun.ofFun '' linearQClass φ h)
      ≤ (C : Set (UniformFun (S × A) ℝ)).encard := hC_cov.coveringNumber_le_encard hC_sub
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
    _ ≤ (K : ℕ∞) := Nat.cast_le.mpr hcard_le

end LinearToGeneralFA

/-! ### 2. Empirical Loss-Difference Concentration for Episodic Linear MDPs -/

section LinearLossDiff
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nonempty A] {H d T : ℕ}
  {M : EpisodicMDP S A H} {ρ : Measure S} [IsProbabilityMeasure ρ]
  {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
  {μ_s : Fin H → Fin d → MeasureTheory.SignedMeasure S}

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact (Real.log_le_log zero_lt_two he2.le).trans_eq (Real.log_exp 1)

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (zero_lt_two : (0 : ℝ) < 2)
  linarith

/-- Sharper covering-number form of the episodic linear empirical loss-difference bound retaining
separate `Q`-class, policy-class, and failure-probability logarithmic terms. -/
theorem episodic_linear_loss_diff_bound_sharp {B α δ : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlin : IsEpisodicLinearMDP M d φ ζ μ_s)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass φ B) → IsEpisodicPolicy π}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ (linearQClass φ) (logLinearPolicyClass φ B) hPcal_sub α T μ ℱ) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ_s B) -
        episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        (96 : ℝ) * (H : ℝ) ^ 3 *
          (2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
            (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
            2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  classical
  let _ : IsProbabilityMeasure μ := run.isProb
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let ε : ℝ := 1 / (T : ℝ)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let R_Q : ℝ := (H : ℝ) * Real.sqrt d
  let R_P : ℝ := B * (H : ℝ) * Real.sqrt d
  let b_Q : ℝ := 1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)
  let b_P : ℝ := 1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)
  have hbQ1 : 1 ≤ b_Q := by
    dsimp only [b_Q]
    linarith [show 0 ≤ 2 * (H : ℝ) * Real.sqrt d * (T : ℝ) by positivity]
  have hbP1 : 1 ≤ b_P := by
    dsimp only [b_P]
    linarith [show 0 ≤ 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ) by positivity]
  let K_Q : ℕ := Nat.floor (b_Q ^ d)
  let K_P : ℕ := Nat.floor (b_P ^ d)
  have hKQ1 : 1 ≤ K_Q := Nat.le_floor (by simpa using one_le_pow₀ hbQ1 (n := d))
  have hKP1 : 1 ≤ K_P := Nat.le_floor (by simpa using one_le_pow₀ hbP1 (n := d))
  have hQ_ex : ∀ h : Fin H, ∃ Qnet_h : Finset (S × A → ℝ),
      (Qnet_h : Set (S × A → ℝ)) ⊆ linearQClass φ h ∧ Qnet_h.card ≤ K_Q ∧
      ∀ f_h ∈ linearQClass φ h, ∃ g_h ∈ Qnet_h, ∀ sa, |f_h sa - g_h sa| ≤ ε := fun h ↦ by
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_norm_cover_subset_closedBall_euclidean
      (by positivity) hε_pos (linearQParamSet_subset_closedBall φ h)
    have hdiv_eq : 1 + 2 * R_Q / ε = b_Q := by dsimp only [R_Q, ε, b_Q]; field_simp
    rw [hdiv_eq] at hN_card
    refine ⟨N.image (linearQFunc (φ h)), fun _ hf ↦ ?_,
      Finset.card_image_le.trans (Nat.le_floor hN_card), fun _ hf ↦ ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨θ, hθN, rfl⟩
      exact mem_linearQClass_iff.mpr ⟨θ, hN_sub (Finset.mem_coe.mp hθN), rfl⟩
    · rcases mem_linearQClass_iff.mp hf with ⟨θ, hθ, hfeq⟩
      obtain ⟨θ', hθ'N, hθ'd⟩ := hN_cov θ hθ
      refine ⟨linearQFunc (φ h) θ', Finset.mem_image_of_mem _ hθ'N, fun sa ↦ ?_⟩
      rw [← hfeq]
      exact (abs_linearQFunc_sub_le (φ h) θ θ' sa).trans
        ((mul_le_mul_of_nonneg_right (hlin.norm_φ_le h sa) (norm_nonneg _)).trans
          ((one_mul _).trans_le hθ'd))
  have hP_ex : ∀ h : Fin H, ∃ Pnet_h : Finset (S → A → ℝ),
      (Pnet_h : Set (S → A → ℝ)) ⊆ logLinearPolicyClass φ B h ∧ Pnet_h.card ≤ K_P ∧
      ∀ π_h ∈ logLinearPolicyClass φ B h, ∃ π'_h ∈ Pnet_h,
        ∀ s, ∑ a : A, |π_h s a - π'_h s a| ≤ 2 * ε := fun h ↦ by
    obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_norm_cover_subset_closedBall_euclidean
      (by dsimp only [R_P]; positivity) hε_pos
      (show logLinearParamSet d H B ⊆ Metric.closedBall 0 R_P by rw [logLinearParamSet_def])
    have hdiv_eq : 1 + 2 * R_P / ε = b_P := by dsimp only [R_P, ε, b_P]; field_simp
    rw [hdiv_eq] at hN_card
    refine ⟨N.image (logLinearStagePolicy (φ h)), fun _ hπ ↦ ?_,
      Finset.card_image_le.trans (Nat.le_floor hN_card), fun _ hπ ↦ ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hπ) with ⟨w, hwN, rfl⟩
      exact mem_logLinearPolicyClass_iff.mpr ⟨w, hN_sub (Finset.mem_coe.mp hwN), rfl⟩
    · rcases mem_logLinearPolicyClass_iff.mp hπ with ⟨w, hw, hπeq⟩
      obtain ⟨w', hw'N, hw'd⟩ := hN_cov w hw
      refine ⟨logLinearStagePolicy (φ h) w', Finset.mem_image_of_mem _ hw'N, fun s ↦ ?_⟩
      rw [← hπeq]
      exact (logLinearStagePolicy_l1_sub_le (hlin.norm_φ_le h) w w' s).trans
        (mul_le_mul_of_nonneg_left hw'd zero_le_two)
  choose Qnet hQ_sub hQ_card hQ_cov using hQ_ex
  choose Pnet hP_sub hP_card hP_cov using hP_ex
  have hbase := episodic_finite_net_loss_diff_bound hH hT hB hε_pos hδ0 hδ1
    (hlin.isGeneralFAQClass B) (hlin.episodicBoltzmannOptPolicy_mem_logLinearPolicyClass hB.le)
    (episodic_boltzmann_opt_value_gap hlin hB) run hKQ1 hKP1 hQ_sub hQ_card hQ_cov
    hP_sub hP_card hP_cov
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have hKQ_real : (1 : ℝ) ≤ (K_Q : ℝ) := by exact_mod_cast hKQ1
  have hKP_real : (1 : ℝ) ≤ (K_P : ℝ) := by exact_mod_cast hKP1
  have hKQ_le : (K_Q : ℝ) ≤ b_Q ^ d := Nat.floor_le (by positivity)
  have hKP_le : (K_P : ℝ) ≤ b_P ^ d := Nat.floor_le (by positivity)
  have hlogKQ : Real.log (K_Q : ℝ) ≤ (d : ℝ) * Real.log b_Q :=
    (Real.log_le_log (by positivity) hKQ_le).trans_eq (Real.log_pow b_Q d)
  have hlogKP : Real.log (K_P : ℝ) ≤ (d : ℝ) * Real.log b_P :=
    (Real.log_le_log (by positivity) hKP_le).trans_eq (Real.log_pow b_P d)
  have hlog_main : Real.log (Real.exp 1 + ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ) ≤
      2 * (d : ℝ) * Real.log b_Q + (d : ℝ) * Real.log b_P +
        Real.log (Real.exp 1 + (H : ℝ) / δ) := by
    have hK_prod1 : (1 : ℝ) ≤ (K_Q : ℝ) ^ 2 * (K_P : ℝ) := by nlinarith
    have harg : Real.exp 1 + ((K_Q : ℝ) ^ 2 * (K_P : ℝ) * (H : ℝ)) / δ ≤
        ((K_Q : ℝ) ^ 2 * (K_P : ℝ)) * (Real.exp 1 + (H : ℝ) / δ) := by
      have h1 : Real.exp 1 ≤ ((K_Q : ℝ) ^ 2 * (K_P : ℝ)) * Real.exp 1 :=
        le_mul_of_one_le_left (Real.exp_pos 1).le hK_prod1
      rw [mul_add, ← mul_div_assoc]; linarith
    refine (Real.log_le_log (by positivity) harg).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; linarith
  have hepsT : ε * (T : ℝ) = 1 := one_div_mul_cancel hT_pos.ne'
  have h1_le_log : 1 ≤ Real.log (Real.exp 1 + (H : ℝ) / δ) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by linarith [show 0 ≤ (H : ℝ) / δ by positivity]))
  have hH3_nn : 0 ≤ (H : ℝ) ^ 3 := by positivity
  rw [hepsT]; nlinarith

/-- **Episodic linear empirical loss-difference bound**: with probability at least `1 - δ`, the
empirical loss difference along any episodic linear VAC run is uniformly bounded across `t < T`
by `-(1 / 2)` times the cumulative squared Bellman error plus
`768 H^3 (d log(e + (max 1 B) H d T / δ) + T log|A| / (B H))`. -/
theorem episodic_linear_loss_diff_bound {B α δ : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    (hB : 0 < B) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlin : IsEpisodicLinearMDP M d φ ζ μ_s)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass φ B) → IsEpisodicPolicy π}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ (linearQClass φ) (logLinearPolicyClass φ B) hPcal_sub α T μ ℱ) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ_s B) -
        episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        (768 : ℝ) * (H : ℝ) ^ 3 *
          ((d : ℝ) * Real.log (Real.exp 1 + (max 1 B) * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  have hbase := episodic_linear_loss_diff_bound_sharp hH hd hT hB hδ0 hδ1 hlin run
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg d)
      _ = (d : ℝ) ^ 2 := (sq _).symm
  let X : ℝ := (max 1 B) * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ
  let M_log : ℝ := Real.log (Real.exp 1 + X)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have h1_le_M : 1 ≤ M_log := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith only [hX_pos]))
  have hinvδ : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1.le
  have hHdT_le_X : (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ X := by
    dsimp only [X]; rw [div_eq_mul_inv]
    have hmax : (1 : ℝ) ≤ max 1 B := le_max_left 1 B
    have h1 : (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ (max 1 B) * (H : ℝ) * (d : ℝ) * (T : ℝ) := by
      have hHd : (H : ℝ) * Real.sqrt d ≤ (max 1 B) * (H : ℝ) * (d : ℝ) := by
        calc (H : ℝ) * Real.sqrt d = 1 * (H : ℝ) * Real.sqrt d := by ring
          _ ≤ (max 1 B) * (H : ℝ) * (d : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg H)) hsqrt_le
                (Real.sqrt_nonneg d) (by positivity)
      exact mul_le_mul_of_nonneg_right hHd (Nat.cast_nonneg T)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by simpa [one_div] using hinvδ))
  have hBHdT_le_X : B * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ X := by
    dsimp only [X]; rw [div_eq_mul_inv]
    have hmax : B ≤ max 1 B := le_max_right 1 B
    have h1 : B * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ (max 1 B) * (H : ℝ) * (d : ℝ) * (T : ℝ) := by
      have hBHd : B * (H : ℝ) * Real.sqrt d ≤ (max 1 B) * (H : ℝ) * (d : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg H)) hsqrt_le
          (Real.sqrt_nonneg d) (by positivity)
      exact mul_le_mul_of_nonneg_right hBHd (Nat.cast_nonneg T)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by simpa [one_div] using hinvδ))
  have hlog_Q : Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) ≤ 2 * M_log := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have harg : 1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ 2 * (Real.exp 1 + X) := by
      linarith only [he1, hHdT_le_X]
    calc Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ))
        ≤ Real.log (2 * (Real.exp 1 + X)) := Real.log_le_log (by positivity) harg
      _ = Real.log 2 + M_log := Real.log_mul two_ne_zero (by positivity)
      _ ≤ 2 * M_log := by linarith only [log_two_le_one, h1_le_M]
  have hlog_P : Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) ≤ 2 * M_log := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have harg : 1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ 2 * (Real.exp 1 + X) := by
      linarith only [he1, hBHdT_le_X]
    calc Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ))
        ≤ Real.log (2 * (Real.exp 1 + X)) := Real.log_le_log (by positivity) harg
      _ = Real.log 2 + M_log := Real.log_mul two_ne_zero (by positivity)
      _ ≤ 2 * M_log := by linarith only [log_two_le_one, h1_le_M]
  have hlog_δ : Real.log (Real.exp 1 + (H : ℝ) / δ) ≤ M_log := by
    refine Real.log_le_log (by positivity) (add_le_add le_rfl ?_)
    dsimp only [X]
    refine div_le_div_of_nonneg_right ?_ hδ0.le
    have hmax : (1 : ℝ) ≤ max 1 B := le_max_left 1 B
    have h1 : (H : ℝ) ≤ (max 1 B) * (H : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg H) hmax
    have h2 : (max 1 B) * (H : ℝ) ≤ (max 1 B) * (H : ℝ) * (d : ℝ) :=
      le_mul_of_one_le_right (by positivity) hd1
    have h3 : (max 1 B) * (H : ℝ) * (d : ℝ) ≤ (max 1 B) * (H : ℝ) * (d : ℝ) * (T : ℝ) :=
      le_mul_of_one_le_right (by positivity) hT1
    linarith only [h1, h2, h3]
  have hlog_δ_d : Real.log (Real.exp 1 + (H : ℝ) / δ) ≤ (d : ℝ) * M_log :=
    hlog_δ.trans (le_mul_of_one_le_left (by linarith only [h1_le_M]) hd1)
  have hgap_nn : 0 ≤ (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) (Real.log_nonneg
      (Nat.one_le_cast.mpr Fintype.card_pos))) (by positivity)
  have hH3_nn : 0 ≤ (H : ℝ) ^ 3 := by positivity
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsum_log : 2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
      (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
      2 * Real.log (Real.exp 1 + (H : ℝ) / δ) ≤ 8 * ((d : ℝ) * M_log) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_Q (by positivity : 0 ≤ 2 * (d : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hlog_P hd_nn
    linarith only [h1, h2, hlog_δ_d]
  have hconst_le : (96 : ℝ) * (H : ℝ) ^ 3 *
      (2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
        (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
        2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
        (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) ≤
      (768 : ℝ) * (H : ℝ) ^ 3 *
        ((d : ℝ) * M_log + (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) := by
    have hinner : 2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
        (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
        2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
        (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) ≤
        8 * ((d : ℝ) * M_log + (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) := by
      linarith only [hsum_log, hgap_nn]
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
  exact add_le_add le_rfl hconst_le

/-- Verbatim unshifted-logarithm corollary of `episodic_linear_loss_diff_bound` when `1 ≤ B` and
`Real.exp 1 ≤ B * H * d * T / δ`. -/
theorem episodic_linear_loss_diff_bound_of_one_le {B α δ : ℝ} (hH : 0 < H) (hd : 0 < d)
    (hT : 0 < T) (hB1 : 1 ≤ B) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hexp : Real.exp 1 ≤ B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ)
    (hlin : IsEpisodicLinearMDP M d φ ζ μ_s)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass φ B) → IsEpisodicPolicy π}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ (linearQClass φ) (logLinearPolicyClass φ B) hPcal_sub α T μ ℱ) :
    1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ_s B) -
        episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        (1536 : ℝ) * (H : ℝ) ^ 3 *
          ((d : ℝ) * Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hbase := episodic_linear_loss_diff_bound hH hd hT hB hδ0 hδ1 hlin run
  refine hbase.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
  rw [max_eq_right hB1]
  have h1_le : 1 ≤ Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hlog_shift : Real.log (Real.exp 1 + B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) ≤
      2 * Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) := calc
    Real.log (Real.exp 1 + B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ)
        ≤ Real.log (2 * (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ)) :=
          Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) :=
          Real.log_mul two_ne_zero (by positivity)
    _ ≤ 2 * Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) := by linarith [log_two_le_one]
  have hgap_nn : 0 ≤ (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg T) (Real.log_nonneg
      (Nat.one_le_cast.mpr Fintype.card_pos))) (by positivity)
  have hH3_nn : 0 ≤ (H : ℝ) ^ 3 := by positivity
  have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hterm_le : (d : ℝ) * Real.log (Real.exp 1 + B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) +
      (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) ≤
      2 * ((d : ℝ) * Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) +
        (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_shift hd_nn
    linarith only [hmul, hgap_nn]
  have hconst_le : (768 : ℝ) * (H : ℝ) ^ 3 *
      ((d : ℝ) * Real.log (Real.exp 1 + B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) +
        (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) ≤
      (1536 : ℝ) * (H : ℝ) ^ 3 *
        ((d : ℝ) * Real.log (B * (H : ℝ) * (d : ℝ) * (T : ℝ) / δ) +
          (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) :=
    (mul_le_mul_of_nonneg_left hterm_le (by positivity)).trans_eq (by ring)
  exact add_le_add le_rfl hconst_le

end LinearLossDiff

/-! ### 3. Episodic Linear VAC Regret Bound -/

section LinearRegret
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A] [Nontrivial A]
  {H d T : ℕ}

private theorem episodicRegret_le_horizon_mul_T (M : EpisodicMDP S A H) (ρ : Measure S)
    [IsProbabilityMeasure ρ] (T : ℕ) {π_seq : ℕ → Fin H → S → A → ℝ}
    (hπ : ∀ t < T, IsEpisodicPolicy (π_seq t)) :
    episodicRegret M ρ T π_seq ≤ (H : ℝ) * (T : ℝ) := by
  rw [episodicRegret_apply]
  have hopt_le : episodicOptVInit M ρ ≤ (H : ℝ) := by
    rw [episodicOptVInit_apply]
    have hint : Integrable (episodicOptVVal M 0) ρ :=
      Integrable.of_bound (measurable_episodicOptVVal M 0).aestronglyMeasurable (H : ℝ)
        (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (episodicOptVVal_nonneg M 0 s)]
          simpa using episodicOptVVal_le M 0 s)
    exact (integral_mono hint (integrable_const (H : ℝ)) fun s ↦ by
      simpa using episodicOptVVal_le M 0 s).trans_eq (by simp)
  have hterm : ∀ t ∈ Finset.range T, episodicOptVInit M ρ - episodicVInit M ρ (π_seq t) ≤ (H : ℝ) :=
    fun t ht ↦ by
      have hv_nn : 0 ≤ episodicVInit M ρ (π_seq t) := by
        rw [episodicVInit_apply]
        exact integral_nonneg fun s ↦ episodicVVal_nonneg M (hπ t (Finset.mem_range.mp ht)) 0 s
      linarith
  exact (Finset.sum_le_sum hterm).trans_eq (by simp [mul_comm])

omit [Fintype A] [Nontrivial A] in
private theorem horizon_mul_T_le_two_mul_regretScale {L : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    (hL1 : 1 ≤ L) (hsmall : (T : ℝ) ≤ (d : ℝ) ^ 2 * (H : ℝ) ^ 2) :
    (H : ℝ) * (T : ℝ) ≤ 2 * ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
      Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)))) := by
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  let x : ℝ := (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  let R : ℝ := (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.sqrt (L * Real.log (1 + x))
  have hlog_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith only [hx_pos])
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  change (H : ℝ) * (T : ℝ) ≤ 2 * R
  by_cases hx1 : x ≤ 1
  · have hlog_lb : x / 2 ≤ Real.log (1 + x) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by linarith only [hx_pos] : 0 < 1 + x)
      have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
        have hpos : 0 < 1 + x := by linarith only [hx_pos]
        rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [hpos.ne']; ring]
        exact div_le_div_of_nonneg_left hx_pos.le hpos (by linarith only [hx1])
      linarith only [h1, h2]
    have hsq_R : R ^ 2 = (d : ℝ) ^ 2 * (H : ℝ) ^ 4 * (T : ℝ) * (L * Real.log (1 + x)) := by
      dsimp only [R]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T),
        Real.sq_sqrt (mul_nonneg (by linarith only [hL1]) hlog_nn)]; ring
    have hT32_le_d : (T : ℝ) ^ (3 / 2 : ℝ) ≤ (d : ℝ) := (div_le_one (by positivity)).mp hx1
    have hT_pow : (T : ℝ) * (T : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg T) (by norm_num)]; norm_num
    have hT4 : (T : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ) = (T : ℝ) ^ 4 := by
      rw [← Real.rpow_add (by positivity), show (3 / 2 : ℝ) + 5 / 2 = (4 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hR2_lb : ((H : ℝ) * (T : ℝ)) ^ 2 ≤ 2 * R ^ 2 := by
      have hLlog : x / 2 ≤ L * Real.log (1 + x) :=
        hlog_lb.trans (le_mul_of_one_le_left hlog_nn hL1)
      have hstep1 : (d : ℝ) * (H : ℝ) ^ 4 * (T : ℝ) ^ (5 / 2 : ℝ) ≤ 2 * R ^ 2 := by
        rw [hsq_R]
        have hmul : (d : ℝ) ^ 2 * (H : ℝ) ^ 4 * (T : ℝ) * (x / 2) ≤
            (d : ℝ) ^ 2 * (H : ℝ) ^ 4 * (T : ℝ) * (L * Real.log (1 + x)) :=
          mul_le_mul_of_nonneg_left hLlog (by positivity)
        have hsimp : 2 * ((d : ℝ) ^ 2 * (H : ℝ) ^ 4 * (T : ℝ) * (x / 2)) =
            (d : ℝ) * (H : ℝ) ^ 4 * (T : ℝ) ^ (5 / 2 : ℝ) := by
          dsimp only [x]; rw [← hT_pow]; field_simp [show (d : ℝ) ≠ 0 by positivity]
        linarith only [hmul, hsimp]
      have hstep2 : (H : ℝ) ^ 4 * (T : ℝ) ^ 4 ≤ (d : ℝ) * (H : ℝ) ^ 4 * (T : ℝ) ^ (5 / 2 : ℝ) := by
        rw [← hT4, show (H : ℝ) ^ 4 * ((T : ℝ) ^ (3 / 2 : ℝ) * (T : ℝ) ^ (5 / 2 : ℝ)) =
          (T : ℝ) ^ (3 / 2 : ℝ) * ((H : ℝ) ^ 4 * (T : ℝ) ^ (5 / 2 : ℝ)) by ring,
          show (d : ℝ) * (H : ℝ) ^ 4 * (T : ℝ) ^ (5 / 2 : ℝ) =
          (d : ℝ) * ((H : ℝ) ^ 4 * (T : ℝ) ^ (5 / 2 : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hT32_le_d (by positivity)
      have hH24 : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 4 := pow_le_pow_right₀ hH1 (by norm_num)
      have hT24 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
      have hstep3 : ((H : ℝ) * (T : ℝ)) ^ 2 ≤ (H : ℝ) ^ 4 * (T : ℝ) ^ 4 := by
        rw [mul_pow]; exact mul_le_mul hH24 hT24 (by positivity) (by positivity)
      linarith only [hstep1, hstep2, hstep3]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (H : ℝ) * (T : ℝ)),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]
    have hsq4 : 2 * R ^ 2 ≤ (2 * R) ^ 2 := by rw [mul_pow]; linarith only [sq_nonneg R]
    exact Real.sqrt_le_sqrt (hR2_lb.trans hsq4)
  · have hlog_lb : (1 / 2 : ℝ) ≤ Real.log (1 + x) :=
      half_le_log_two.trans (Real.log_le_log zero_lt_two (by linarith only [hx1]))
    have hsqrt_lb : 1 ≤ 2 * Real.sqrt (L * Real.log (1 + x)) := by
      have h12 : (1 / 2 : ℝ) ≤ L * Real.log (1 + x) :=
        hlog_lb.trans (le_mul_of_one_le_left hlog_nn hL1)
      have hsq : (1 : ℝ) ≤ (2 * Real.sqrt (L * Real.log (1 + x))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith only [h12])]; linarith only [h12]
      calc (1 : ℝ) = Real.sqrt (1 : ℝ) := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((2 * Real.sqrt (L * Real.log (1 + x))) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt (L * Real.log (1 + x)) := Real.sqrt_sq (by positivity)
    have hsqrtT_le : Real.sqrt (T : ℝ) ≤ (d : ℝ) * (H : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow]; exact hsmall
    have hHT_le : (H : ℝ) * (T : ℝ) ≤ (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
      calc (H : ℝ) * (T : ℝ) = (H : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg T)]
        _ ≤ (H : ℝ) * ((d : ℝ) * (H : ℝ) * Real.sqrt (T : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hsqrtT_le (Real.sqrt_nonneg _)) (by positivity)
        _ = (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by ring
    calc (H : ℝ) * (T : ℝ) ≤ ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ)) * 1 := by
            linarith only [hHT_le]
      _ ≤ ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ)) * (2 * Real.sqrt (L * Real.log (1 + x))) :=
            mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
      _ = 2 * R := by dsimp only [R]; ring

omit [Fintype A] [Nontrivial A] in
private theorem half_le_I_log (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    (hlarge : (d : ℝ) ^ 2 * (H : ℝ) ^ 2 < (T : ℝ)) :
    (1 / 2 : ℝ) ≤ Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_le_T32 : (T : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hd_le_d2H2 : (d : ℝ) ≤ (d : ℝ) ^ 2 * (H : ℝ) ^ 2 :=
    ((le_mul_of_one_le_right hd_pos.le hd1).trans_eq (sq _).symm).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hH1))
  have hd_le_T32 : (d : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) :=
    by linarith only [hd_le_d2H2, hlarge, hT_le_T32]
  have h1x : (2 : ℝ) ≤ 1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ) := by
    have hdiv : (1 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hd_le_T32
    linarith only [hdiv]
  exact half_le_log_two.trans (Real.log_le_log zero_lt_two h1x)

omit [Fintype A] [Nontrivial A] in
private theorem I_log_le_two_sqrt {L : ℝ} (hd : 0 < d) (hT : 0 < T) (hL1 : 1 ≤ L) :
    Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)) ≤
      2 * Real.sqrt (T : ℝ) * Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ))
  have hI_nn : 0 ≤ I_log := Real.log_nonneg (by
    linarith only [show (0 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ) by positivity])
  have h1x_le : 1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ) ≤ 2 * (T : ℝ) ^ (3 / 2 : ℝ) := by
    have hdiv : (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) :=
      div_le_self (by positivity) hd1
    have h1_le_T32 : (1 : ℝ) ≤ (T : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    linarith only [hdiv, h1_le_T32]
  have hI_le_4T : I_log ≤ 4 * (T : ℝ) * L := by
    have hlogT : Real.log (T : ℝ) ≤ (T : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hT_pos]
    have h1 : I_log ≤ Real.log 2 + (3 / 2 : ℝ) * Real.log (T : ℝ) := by
      calc I_log ≤ Real.log (2 * (T : ℝ) ^ (3 / 2 : ℝ)) := Real.log_le_log (by positivity) h1x_le
        _ = Real.log 2 + Real.log ((T : ℝ) ^ (3 / 2 : ℝ)) :=
              Real.log_mul two_ne_zero (by positivity)
        _ = Real.log 2 + (3 / 2 : ℝ) * Real.log (T : ℝ) := by rw [Real.log_rpow hT_pos]
    have h2 : I_log ≤ 4 * (T : ℝ) := by linarith only [h1, hlogT, log_two_le_one, hT1]
    exact h2.trans (le_mul_of_one_le_right (by positivity) hL1)
  have hsq : I_log ^ 2 ≤ (2 * Real.sqrt (T : ℝ) * Real.sqrt (L * I_log)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hT_pos.le,
      Real.sq_sqrt (mul_nonneg (by linarith only [hL1]) hI_nn)]
    calc I_log ^ 2 = I_log * I_log := sq I_log
      _ ≤ (4 * (T : ℝ) * L) * I_log := mul_le_mul_of_nonneg_right hI_le_4T hI_nn
      _ = 2 ^ 2 * (T : ℝ) * (L * I_log) := by ring
  calc I_log = Real.sqrt (I_log ^ 2) := (Real.sqrt_sq hI_nn).symm
    _ ≤ Real.sqrt ((2 * Real.sqrt (T : ℝ) * Real.sqrt (L * I_log)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (T : ℝ) * Real.sqrt (L * I_log) := Real.sqrt_sq (by positivity)

omit [Fintype A] [Nontrivial A] in
private theorem linear_loss_U_props {c : ℝ} {T : ℕ} {δ : ℝ} (hc : 1 / 2 ≤ c) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let U : ℝ := Real.exp 1 + c * (T : ℝ) / δ
    (2 : ℝ) < U ∧ (T : ℝ) ≤ 2 * (c * (T : ℝ)) ∧ c * (T : ℝ) ≤ U ∧ (T : ℝ) ≤ 2 * U ∧
      1 ≤ Real.log U := by
  intro U
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hc_pos : 0 < c := by linarith only [hc]
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hdiv_nn : 0 ≤ c * (T : ℝ) / δ := by positivity
  have h2_lt_U : (2 : ℝ) < U := by dsimp only [U]; linarith only [he2, hdiv_nn]
  have hT_le_2cT : (T : ℝ) ≤ 2 * (c * (T : ℝ)) :=
    (le_mul_of_one_le_left hT_nn (by linarith only [hc] : (1 : ℝ) ≤ 2 * c)).trans_eq (by ring)
  have hcT_le_div : c * (T : ℝ) ≤ c * (T : ℝ) / δ :=
    (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right (by positivity) hδ1.le)
  have hcT_le_U : c * (T : ℝ) ≤ U := by
    dsimp only [U]; linarith only [hcT_le_div, Real.exp_pos 1]
  have hT_le_2U : (T : ℝ) ≤ 2 * U := by linarith only [hT_le_2cT, hcT_le_U]
  have h1_le_L : 1 ≤ Real.log U := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by dsimp only [U]; linarith only [hdiv_nn]))
  exact ⟨h2_lt_U, hT_le_2cT, hcT_le_U, hT_le_2U, h1_le_L⟩

omit [MeasurableSpace A] in
private theorem linear_loss_log_term1 {c : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    {δ : ℝ} (hc : 1 / 2 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlarge : (d : ℝ) ^ 2 * (H : ℝ) ^ 2 < (T : ℝ)) :
    Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) ≤
      6 * Real.log (Real.exp 1 + c * (T : ℝ) / δ) := by
  let U : ℝ := Real.exp 1 + c * (T : ℝ) / δ
  obtain ⟨h2_lt_U, _, _, hT_le_2U, _⟩ := linear_loss_U_props hc hT hδ0 hδ1
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsd : Real.sqrt d ≤ (d : ℝ) := (Real.sqrt_le_left hd_pos.le).mpr
    ((le_mul_of_one_le_right hd_pos.le hd1).trans_eq (sq _).symm)
  have hH_le_H2 : (H : ℝ) ≤ (H : ℝ) ^ 2 :=
    (le_mul_of_one_le_right hH_pos.le hH1).trans_eq (sq _).symm
  have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 :=
    (le_mul_of_one_le_right hd_pos.le hd1).trans_eq (sq _).symm
  have hHsqrtd_le_T : (H : ℝ) * Real.sqrt d ≤ (T : ℝ) := by
    have h1 : (H : ℝ) * Real.sqrt d ≤ (d : ℝ) * (H : ℝ) :=
      (mul_le_mul_of_nonneg_left hsd hH_pos.le).trans_eq (mul_comm _ _)
    have h2 : (d : ℝ) * (H : ℝ) ≤ (d : ℝ) ^ 2 * (H : ℝ) ^ 2 :=
      mul_le_mul hd_le_d2 hH_le_H2 hH_pos.le (by positivity)
    linarith only [h1, h2, hlarge]
  have hT2_le : (T : ℝ) ^ 2 ≤ 4 * U ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le_2U 2).trans_eq (by ring)
  have hU2_ge4 : (4 : ℝ) ≤ U ^ 2 :=
    (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ zero_le_two h2_lt_U.le 2)
  have h16_le_U4 : (16 : ℝ) ≤ U ^ 4 :=
    (by norm_num : (16 : ℝ) = 4 ^ 2).trans_le
      ((pow_le_pow_left₀ (by norm_num) hU2_ge4 2).trans_eq (by ring))
  have h1 : 1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ 1 + 2 * (T : ℝ) ^ 2 := by
    have hm : 2 * ((H : ℝ) * Real.sqrt d) * (T : ℝ) ≤ 2 * (T : ℝ) * (T : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHsqrtd_le_T zero_le_two)
        (Nat.cast_nonneg T)
    linarith only [hm, show (T : ℝ) * (T : ℝ) = (T : ℝ) ^ 2 from (sq _).symm]
  have h2 : 1 + 2 * (T : ℝ) ^ 2 ≤ 9 * U ^ 2 := by linarith only [hT2_le, hU2_ge4]
  have h3 : 9 * U ^ 2 ≤ U ^ 6 :=
    (mul_le_mul_of_nonneg_right (by linarith only [h16_le_U4] : (9 : ℝ) ≤ U ^ 4)
      (sq_nonneg U)).trans_eq (by ring)
  have harg : 1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ U ^ 6 := by linarith only [h1, h2, h3]
  exact (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num; rfl)

omit [MeasurableSpace A] [Nontrivial A] in
private theorem linear_loss_log_term2 {B : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB_eq : B = (T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ)))
    (hc : 1 / 2 ≤ Real.log (Fintype.card A)) :
    Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) ≤
      5 * Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ) := by
  let U : ℝ := Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ
  obtain ⟨h2_lt_U, _, hTlogA_le_U, hT_le_2U, _⟩ := linear_loss_U_props hc hT hδ0 hδ1
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogA_pos : 0 < Real.log (Fintype.card A) := by linarith only [hc]
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hBH : B * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ (T : ℝ) ^ 2 * Real.log (Fintype.card A) := by
    have heq : B * (H : ℝ) * Real.sqrt d * (T : ℝ) =
        (T : ℝ) ^ 2 * Real.log (Fintype.card A) / Real.sqrt d := by
      rw [hB_eq]; field_simp [hd_pos.ne', hH_pos.ne', Real.sqrt_ne_zero'.mpr hd_pos]
      rw [Real.sq_sqrt hd_pos.le]
    rw [heq]; exact div_le_self (by positivity) (Real.one_le_sqrt.mpr hd1)
  have hT2log : (T : ℝ) ^ 2 * Real.log (Fintype.card A) ≤ 2 * U ^ 2 := by
    rw [show (T : ℝ) ^ 2 * Real.log (Fintype.card A) =
      (T : ℝ) * (Real.log (Fintype.card A) * (T : ℝ)) by ring]
    exact (mul_le_mul hT_le_2U hTlogA_le_U (by positivity) (by positivity)).trans_eq (by ring)
  have hU2_ge4 : (4 : ℝ) ≤ U ^ 2 :=
    (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_left₀ zero_le_two h2_lt_U.le 2)
  have hU3_ge8 : (8 : ℝ) ≤ U ^ 3 :=
    (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ zero_le_two h2_lt_U.le 3)
  have h1 : 1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ 5 * U ^ 2 := by
    linarith only [hBH, hT2log, hU2_ge4]
  have h2 : 5 * U ^ 2 ≤ U ^ 5 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hU3_ge8] : (5 : ℝ) ≤ U ^ 3)
      (sq_nonneg U)).trans_eq (by ring)
  have harg : 1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ) ≤ U ^ 5 := by linarith only [h1, h2]
  exact (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num; rfl)

omit [MeasurableSpace A] [Fintype A] [Nontrivial A] in
private theorem linear_loss_log_term3 {c : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    {δ : ℝ} (hc : 1 / 2 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlarge : (d : ℝ) ^ 2 * (H : ℝ) ^ 2 < (T : ℝ)) :
    Real.log (Real.exp 1 + (H : ℝ) / δ) ≤ 2 * Real.log (Real.exp 1 + c * (T : ℝ) / δ) := by
  let U : ℝ := Real.exp 1 + c * (T : ℝ) / δ
  obtain ⟨h2_lt_U, hT_le_2cT, _, _, _⟩ := linear_loss_U_props hc hT hδ0 hδ1
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH_le_H2 : (H : ℝ) ≤ (H : ℝ) ^ 2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg H) hH1).trans_eq (sq _).symm
  have hH_le_T : (H : ℝ) ≤ (T : ℝ) := by
    have h1 : (H : ℝ) ≤ (d : ℝ) ^ 2 * (H : ℝ) ^ 2 :=
      hH_le_H2.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hd1))
    linarith only [h1, hlarge]
  have hHδ : (H : ℝ) / δ ≤ 2 * (c * (T : ℝ) / δ) := by
    refine (div_le_div_of_nonneg_right hH_le_T hδ0.le).trans ?_
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hT_le_2cT hδ0.le
  have h1 : Real.exp 1 + (H : ℝ) / δ ≤ 2 * U := by
    dsimp only [U]; linarith only [hHδ, Real.exp_pos 1]
  have h2 : 2 * U ≤ U ^ 2 :=
    (mul_le_mul_of_nonneg_right h2_lt_U.le (by linarith only [h2_lt_U])).trans_eq (sq U).symm
  have harg : Real.exp 1 + (H : ℝ) / δ ≤ U ^ 2 := by linarith only [h1, h2]
  exact (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num; rfl)

omit [MeasurableSpace A] in
private theorem linear_loss_log_collapse {B δ : ℝ} (hH : 0 < H) (hd : 0 < d) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlarge : (d : ℝ) ^ 2 * (H : ℝ) ^ 2 < (T : ℝ))
    (hB_eq : B = (T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ))) :
    let L : ℝ := Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
    2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
      (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
      2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
      (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) ≤ 22 * (d : ℝ) * L := by
  intro L
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogA_half : (1 / 2 : ℝ) ≤ Real.log (Fintype.card A) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast Fintype.one_lt_card))
  have hlogA_pos : 0 < Real.log (Fintype.card A) := by linarith only [hlogA_half]
  have h1_le_L : 1 ≤ L := (linear_loss_U_props hlogA_half hT hδ0 hδ1).2.2.2.2
  have hterm1 := linear_loss_log_term1 hH hd hT hlogA_half hδ0 hδ1 hlarge
  have hterm2 := linear_loss_log_term2 hH hd hT hδ0 hδ1 hB_eq hlogA_half
  have hterm3 := linear_loss_log_term3 hH hd hT hlogA_half hδ0 hδ1 hlarge
  have hterm4 : (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) = (d : ℝ) := by
    rw [hB_eq]; field_simp [hlogA_pos.ne', hd_pos.ne', hH_pos.ne', hT_pos.ne']
  have h1d : 2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) ≤
      12 * (d : ℝ) * L := calc
    2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ))
        ≤ 2 * (d : ℝ) * (6 * L) := mul_le_mul_of_nonneg_left hterm1 (by positivity)
    _ = 12 * (d : ℝ) * L := by ring
  have h2d : (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) ≤
      5 * (d : ℝ) * L := calc
    (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ))
        ≤ (d : ℝ) * (5 * L) := mul_le_mul_of_nonneg_left hterm2 hd_pos.le
    _ = 5 * (d : ℝ) * L := by ring
  have hterm3_d : 2 * Real.log (Real.exp 1 + (H : ℝ) / δ) ≤ 4 * (d : ℝ) * L := by
    have hL_nn : 0 ≤ L := by linarith only [h1_le_L]
    have hdL : L ≤ (d : ℝ) * L := le_mul_of_one_le_left hL_nn hd1
    linarith only [hterm3, hdL]
  have hterm4_d : (d : ℝ) ≤ (d : ℝ) * L := le_mul_of_one_le_right hd_pos.le h1_le_L
  rw [hterm4]
  linarith only [h1d, h2d, hterm3_d, hterm4_d]

variable {M : EpisodicMDP S A H} {ρ : Measure S} [IsProbabilityMeasure ρ]
  {φ : Fin H → S × A → EuclideanSpace ℝ (Fin d)} {ζ : Fin H → EuclideanSpace ℝ (Fin d)}
  {μ_s : Fin H → Fin d → MeasureTheory.SignedMeasure S}

private theorem episodic_linear_regret_core {B δ L α C_loss : ℝ} (hH : 0 < H) (hd : 0 < d)
    (hT : 0 < T) (hL1 : 1 ≤ L) (hlarge : (d : ℝ) ^ 2 * (H : ℝ) ^ 2 < (T : ℝ))
    (hB_eq : B = (T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ)))
    (hα_eq : α = Real.sqrt (Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)) /
      ((H : ℝ) ^ 2 * (T : ℝ) * L)))
    (hlin : IsEpisodicLinearMDP M d φ ζ μ_s)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass φ B) → IsEpisodicPolicy π}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ (linearQClass φ) (logLinearPolicyClass φ B) hPcal_sub α T μ ℱ)
    (hprob : 1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ_s B) -
        episodicEmpiricalLoss M (linearQClass φ)
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        C_loss * (H : ℝ) ^ 3 * (d : ℝ) * L}) :
    1 - δ ≤ μ.real {ω | episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
      (C_loss + 18) * (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
        Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)))} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hL_pos : 0 < L := by linarith only [hL1]
  have hlogA_pos : 0 < Real.log (Fintype.card A) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  let I_log : ℝ := Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ))
  have hI_half : (1 / 2 : ℝ) ≤ I_log := half_le_I_log hH hd hT hlarge
  have hI_pos : 0 < I_log := by linarith only [hI_half]
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hlogB : Real.log (Fintype.card A) / B = (d : ℝ) * (H : ℝ) / (T : ℝ) := by
    rw [hB_eq]; field_simp [hlogA_pos.ne', hd_pos.ne', hH_pos.ne', hT_pos.ne']
  let reg : ℝ := 1 / Real.sqrt (T : ℝ)
  have hreg_pos : 0 < reg := by dsimp only [reg]; positivity
  have hinfo_eq : episodicLinearInfoDim d T reg = (d : ℝ) * I_log := by
    rw [episodicLinearInfoDim_apply]; congr 2; congr 1
    have hT32 : (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hT_pos.le (by norm_num)]; norm_num
    dsimp only [reg]; rw [← hT32]; field_simp [Real.sqrt_ne_zero'.mpr hT_pos]
  have hreg_tail : (H : ℝ) ^ 2 * reg * (d : ℝ) * (T : ℝ) =
      (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
    dsimp only [reg]; field_simp [Real.sqrt_ne_zero'.mpr hT_pos]
    exact (Real.sq_sqrt hT_pos.le).symm
  let R : ℝ := (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) * Real.sqrt (L * I_log)
  have hα_mul : α * ((T : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L) = R := by
    have hsqrt_D : Real.sqrt ((H : ℝ) ^ 2 * (T : ℝ) * L) =
        (H : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hH_pos.le]
    calc α * ((T : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L)
        = (Real.sqrt I_log / ((H : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt L)) *
            ((T : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L) := by
              rw [hα_eq, Real.sqrt_div hI_pos.le, hsqrt_D]
      _ = (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) * (Real.sqrt L * Real.sqrt I_log) := by
            field_simp [hH_pos.ne', Real.sqrt_ne_zero'.mpr hT_pos,
              Real.sqrt_ne_zero'.mpr hL_pos]
            rw [Real.sq_sqrt hT_pos.le, Real.sq_sqrt hL_pos.le]
      _ = R := by rw [← Real.sqrt_mul hL_pos.le]
  have hdiv_α : ((H : ℝ) / (α / 2)) * ((d : ℝ) * I_log) = 2 * R := by
    have hsqrt_D : Real.sqrt ((H : ℝ) ^ 2 * (T : ℝ) * L) =
        (H : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hH_pos.le]
    calc ((H : ℝ) / (α / 2)) * ((d : ℝ) * I_log)
        = (2 * (H : ℝ) / (Real.sqrt I_log / ((H : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt L))) *
            ((d : ℝ) * I_log) := by
              rw [hα_eq, Real.sqrt_div hI_pos.le, hsqrt_D]; ring
      _ = 2 * ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) * (Real.sqrt L * Real.sqrt I_log)) := by
            field_simp [Real.sqrt_ne_zero'.mpr hI_pos, hH_pos.ne',
              Real.sqrt_ne_zero'.mpr hT_pos, Real.sqrt_ne_zero'.mpr hL_pos]
            rw [Real.sq_sqrt hI_pos.le]
      _ = 2 * R := by rw [← Real.sqrt_mul hL_pos.le]
  have h1_le_2sqrt : 1 ≤ 2 * Real.sqrt (L * I_log) := by
    have h12 : (1 / 2 : ℝ) ≤ L * I_log := hI_half.trans (le_mul_of_one_le_left hI_pos.le hL1)
    have hsq : (1 : ℝ) ≤ (2 * Real.sqrt (L * I_log)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith only [h12])]; linarith only [h12]
    rw [← Real.sqrt_one, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (L * I_log))]
    exact Real.sqrt_le_sqrt hsq
  have hdH2T_le : (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) ≤ 2 * R := by
    calc (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ)
        = ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ)) * (2 * Real.sqrt (L * I_log)) :=
            mul_le_mul_of_nonneg_left h1_le_2sqrt (by positivity)
      _ = 2 * R := by dsimp only [R]; ring
  have hdH_le : (d : ℝ) * (H : ℝ) ≤ 2 * R := by
    have hsqrtT1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr hT1
    have h1 : (d : ℝ) * (H : ℝ) ≤ (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
      calc (d : ℝ) * (H : ℝ) = (d : ℝ) * (H : ℝ) * 1 * 1 := by ring
        _ ≤ (d : ℝ) * (H : ℝ) * (H : ℝ) * Real.sqrt (T : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hH1 (by positivity)) hsqrtT1 zero_le_one
              (by positivity)
        _ = (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by ring
    exact h1.trans hdH2T_le
  have hI_le_2sqrt : I_log ≤ 2 * Real.sqrt (T : ℝ) * Real.sqrt (L * I_log) :=
    I_log_le_two_sqrt hd hT hL1
  have h6_le : 6 * (H : ℝ) ^ 2 * ((d : ℝ) * I_log) ≤ 12 * R := by
    calc 6 * (H : ℝ) ^ 2 * ((d : ℝ) * I_log)
        = (6 * (d : ℝ) * (H : ℝ) ^ 2) * I_log := by ring
      _ ≤ (6 * (d : ℝ) * (H : ℝ) ^ 2) * (2 * Real.sqrt (T : ℝ) * Real.sqrt (L * I_log)) :=
            mul_le_mul_of_nonneg_left hI_le_2sqrt (by positivity)
      _ = 12 * R := by dsimp only [R]; ring
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  change episodicRegret M ρ T (fun t ↦ run.π t ω) ≤ (C_loss + 18) * (d : ℝ) * (H : ℝ) ^ 2 *
    Real.sqrt (T : ℝ) * Real.sqrt (L * I_log)
  rw [episodicRegret_eq_add (f_seq := fun t ↦ run.f t ω)]
  let S_t : Fin T → ℝ := fun t ↦ ∑ i : Fin t.1, ∑ h : Fin H,
    ∫ sa, episodicSqBellmanErr M (run.f t.1 ω) h sa (run.π t.1 ω)
      ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
        (hPcal_sub (run.π_mem i.1 (i.2.trans t.2) ω)) h)
  have hval_diff := (episodic_boltzmann_init_value_gap hlin ρ hB_pos).2.trans_eq hlogB
  have h_i_term : ∀ t : Fin T, episodicOptVInit M ρ - proxyVInit H ρ (run.f t.1 ω) (run.π t.1 ω) ≤
      -(α / 2) * S_t t + α * (C_loss * (H : ℝ) ^ 3 * (d : ℝ) * L) +
        (d : ℝ) * (H : ℝ) / (T : ℝ) := fun t ↦ by
    have hopt := run.proxyVInit_sub_le hlin.episodicOptQVal_mem_linearQClass
      (hlin.episodicBoltzmannOptPolicy_mem_logLinearPolicyClass hB_pos.le) t.2 ω
    have hloss := mul_le_mul_of_nonneg_left (hω t.1 t.2) hα_pos.le
    change α * _ ≤ α * (-(1 / 2) * S_t t + C_loss * (H : ℝ) ^ 3 * (d : ℝ) * L) at hloss
    linarith only [hval_diff, hopt, hloss]
  have h_sum_i : (∑ t ∈ Finset.range T,
        (episodicOptVInit M ρ - proxyVInit H ρ (run.f t ω) (run.π t ω))) ≤
      -(α / 2) * (∑ t : Fin T, S_t t) + C_loss * (α * ((T : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L)) +
        (d : ℝ) * (H : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_le_sum fun t _ ↦ h_i_term t).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp [hT_pos.ne']
  have h_vd := episodic_linear_value_diff_bound hlin hd ρ T (fun t ↦ run.f t ω)
    (fun t ht ↦ run.f_mem t ht ω) (fun t ↦ run.π t ω)
    (fun t ht ↦ hPcal_sub (run.π_mem t ht ω)) (half_pos hα_pos) hreg_pos
  have hbell_eq : (∑ t ∈ (Finset.range T).attach, ∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
        ∫ sa, episodicSqBellmanErr M (run.f t.1 ω) h sa (run.π t.1 ω)
          ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
            (hPcal_sub (run.π_mem i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))
              ω)) h)) = ∑ t : Fin T, S_t t := by
    have hinner : ∀ t : {t // t ∈ Finset.range T},
        (∑ i ∈ (Finset.range t.1).attach, ∑ h : Fin H,
          ∫ sa, episodicSqBellmanErr M (run.f t.1 ω) h sa (run.π t.1 ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 ((Finset.mem_range.mp i.2).trans (Finset.mem_range.mp t.2))
                ω)) h)) = S_t ⟨t.1, Finset.mem_range.mp t.2⟩ := fun t ↦
      Finset.sum_bij (fun i _ ↦ (⟨i.1, Finset.mem_range.mp i.2⟩ : Fin t.1))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
        (fun i _ ↦ ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun t _ ↦ hinner t]
    exact Finset.sum_bij (fun t _ ↦ (⟨t.1, Finset.mem_range.mp t.2⟩ : Fin T))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun t _ ↦ ⟨⟨t.1, Finset.mem_range.mpr t.2⟩, Finset.mem_attach _ _, rfl⟩)
      fun _ _ ↦ rfl
  have h_sum_ii : (∑ t ∈ Finset.range T,
        (proxyVInit H ρ (run.f t ω) (run.π t ω) - episodicVInit M ρ (run.π t ω))) ≤
      (α / 2) * (∑ t : Fin T, S_t t) +
        6 * (H : ℝ) ^ 2 * ((d : ℝ) * I_log) + ((H : ℝ) / (α / 2)) * ((d : ℝ) * I_log) +
        (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
    have hle : (∑ t ∈ Finset.range T,
          (proxyVInit H ρ (run.f t ω) (run.π t ω) - episodicVInit M ρ (run.π t ω))) ≤
        ∑ t ∈ Finset.range T,
          |proxyVInit H ρ (run.f t ω) (run.π t ω) - episodicVInit M ρ (run.π t ω)| :=
      Finset.sum_le_sum fun _ _ ↦ le_abs_self _
    rw [hbell_eq, hinfo_eq, hreg_tail] at h_vd
    linarith only [hle, h_vd, show (6 * (H : ℝ) ^ 2 + (H : ℝ) / (α / 2)) * ((d : ℝ) * I_log) =
      6 * (H : ℝ) ^ 2 * ((d : ℝ) * I_log) + ((H : ℝ) / (α / 2)) * ((d : ℝ) * I_log) by ring]
  rw [hα_mul] at h_sum_i
  have hR_rhs : (C_loss + 18) * (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
      Real.sqrt (L * I_log) = C_loss * R + 18 * R := by dsimp only [R]; ring
  rw [hR_rhs]
  linarith only [h_sum_i, h_sum_ii, hdiv_α, hdH2T_le, hdH_le, h6_le]

/-- **Episodic linear VAC regret bound**: for all positive `d, H, T`, `[Nontrivial A]`, and
`δ ∈ (0, 1)`, with probability at least `1 - δ`, the episodic VAC algorithm with
`B = T log|A| / (d H)` and shifted-logarithm step size `α` achieves cumulative regret at most
`2130 d H^2 √T √(L log(1 + T^(3/2) / d))`. -/
theorem episodic_linear_vac_regret_bound {δ : ℝ} (hd : 0 < d) (hH : 0 < H) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hlin : IsEpisodicLinearMDP M d φ ζ μ_s)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
      (logLinearPolicyClass φ ((T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ)))) →
      IsEpisodicPolicy π}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ (linearQClass φ)
      (logLinearPolicyClass φ ((T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ))))
      hPcal_sub
      (Real.sqrt (Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)) /
        ((H : ℝ) ^ 2 * (T : ℝ) *
          Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)))) T μ ℱ) :
    let L : ℝ := Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
    1 - δ ≤ μ.real {ω | episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
      (2130 : ℝ) * (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
        Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)))} := by
  intro L
  let _ : IsProbabilityMeasure μ := run.isProb
  have hlogA_pos : 0 < Real.log (Fintype.card A) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  let B : ℝ := (T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hL1 : 1 ≤ L := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
    (by linarith [show 0 ≤ Real.log (Fintype.card A) * (T : ℝ) / δ by positivity]))
  by_cases hsmall : (T : ℝ) ≤ (d : ℝ) ^ 2 * (H : ℝ) ^ 2
  · have htriv := horizon_mul_T_le_two_mul_regretScale hH hd hT hL1 hsmall
    have hall : ∀ ω : Ω, episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
        (2130 : ℝ) * (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
          Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ))) := fun ω ↦
      calc episodicRegret M ρ T (fun t ↦ run.π t ω)
          ≤ (H : ℝ) * (T : ℝ) :=
              episodicRegret_le_horizon_mul_T M ρ T fun t ht ↦ hPcal_sub (run.π_mem t ht ω)
        _ ≤ 2 * ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
              Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)))) := htriv
        _ ≤ _ :=
            (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 2130) (by positivity)).trans_eq
              (by ring)
    refine le_trans (by linarith only [hδ0] : 1 - δ ≤ 1)
      (le_of_eq ((probReal_univ (μ := μ)).symm.trans ?_))
    exact congrArg μ.real (Set.eq_univ_iff_forall.mpr hall).symm
  · push Not at hsmall
    have hsharp := episodic_linear_loss_diff_bound_sharp hH hd hT hB_pos hδ0 hδ1 hlin run
    have hcoll := linear_loss_log_collapse (A := A) (B := B) hH hd hT hδ0 hδ1 hsmall rfl
    have hprob : 1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
        episodicEmpiricalLoss M (linearQClass φ)
            (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
            (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ_s B) -
          episodicEmpiricalLoss M (linearQClass φ)
            (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
        -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
            (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
              ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
                (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
          (2112 : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L} := by
      refine hsharp.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
      have hmul : 96 * (H : ℝ) ^ 3 *
          (2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
            (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
            2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) ≤
          (2112 : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L :=
        (mul_le_mul_of_nonneg_left hcoll (by positivity)).trans_eq (by ring)
      exact add_le_add le_rfl hmul
    rw [show (2130 : ℝ) = 2112 + 18 by norm_num]
    exact episodic_linear_regret_core hH hd hT hL1 hsmall rfl rfl hlin run hprob

/-- Verbatim unshifted-logarithm corollary of `episodic_linear_vac_regret_bound` when
`Real.exp 1 ≤ Real.log (Fintype.card A) * T / δ`. -/
theorem episodic_linear_vac_regret_bound_of_exp_le {δ : ℝ} (hd : 0 < d) (hH : 0 < H) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hexp : Real.exp 1 ≤ Real.log (Fintype.card A) * (T : ℝ) / δ)
    (hlin : IsEpisodicLinearMDP M d φ ζ μ_s)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
      (logLinearPolicyClass φ ((T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ)))) →
      IsEpisodicPolicy π}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ (linearQClass φ)
      (logLinearPolicyClass φ ((T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ))))
      hPcal_sub
      (Real.sqrt (Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)) /
        ((H : ℝ) ^ 2 * (T : ℝ) * Real.log (Real.log (Fintype.card A) * (T : ℝ) / δ)))) T μ ℱ) :
    let L : ℝ := Real.log (Real.log (Fintype.card A) * (T : ℝ) / δ)
    1 - δ ≤ μ.real {ω | episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
      (4242 : ℝ) * (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
        Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)))} := by
  intro L
  let _ : IsProbabilityMeasure μ := run.isProb
  have hlogA_pos : 0 < Real.log (Fintype.card A) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  let B : ℝ := (T : ℝ) * Real.log (Fintype.card A) / ((d : ℝ) * (H : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hL1 : 1 ≤ L := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  by_cases hsmall : (T : ℝ) ≤ (d : ℝ) ^ 2 * (H : ℝ) ^ 2
  · have htriv := horizon_mul_T_le_two_mul_regretScale hH hd hT hL1 hsmall
    have hall : ∀ ω : Ω, episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
        (4242 : ℝ) * (d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
          Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ))) := fun ω ↦
      calc episodicRegret M ρ T (fun t ↦ run.π t ω)
          ≤ (H : ℝ) * (T : ℝ) :=
              episodicRegret_le_horizon_mul_T M ρ T fun t ht ↦ hPcal_sub (run.π_mem t ht ω)
        _ ≤ 2 * ((d : ℝ) * (H : ℝ) ^ 2 * Real.sqrt (T : ℝ) *
              Real.sqrt (L * Real.log (1 + (T : ℝ) ^ (3 / 2 : ℝ) / (d : ℝ)))) := htriv
        _ ≤ _ :=
            (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4242) (by positivity)).trans_eq
              (by ring)
    refine le_trans (by linarith only [hδ0] : 1 - δ ≤ 1)
      (le_of_eq ((probReal_univ (μ := μ)).symm.trans ?_))
    exact congrArg μ.real (Set.eq_univ_iff_forall.mpr hall).symm
  · push Not at hsmall
    have hsharp := episodic_linear_loss_diff_bound_sharp hH hd hT hB_pos hδ0 hδ1 hlin run
    have hcoll := linear_loss_log_collapse (A := A) (B := B) hH hd hT hδ0 hδ1 hsmall rfl
    have hL_shift : Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ) ≤ 2 * L := calc
      Real.log (Real.exp 1 + Real.log (Fintype.card A) * (T : ℝ) / δ)
          ≤ Real.log (2 * (Real.log (Fintype.card A) * (T : ℝ) / δ)) :=
            Real.log_le_log (by positivity) (by linarith only [hexp])
      _ = Real.log 2 + L := Real.log_mul two_ne_zero (by positivity)
      _ ≤ 2 * L := by linarith only [log_two_le_one, hL1]
    have hprob : 1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
        episodicEmpiricalLoss M (linearQClass φ)
            (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
            (episodicOptQVal M) (episodicBoltzmannOptPolicy M φ ζ μ_s B) -
          episodicEmpiricalLoss M (linearQClass φ)
            (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
        -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
            (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
              ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
                (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
          (4224 : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L} := by
      refine hsharp.trans (measureReal_mono fun ω hω t ht ↦ (hω t ht).trans ?_)
      have hcoll2 : 2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
          (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
          2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
          (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) ≤ 44 * (d : ℝ) * L :=
        hcoll.trans ((mul_le_mul_of_nonneg_left hL_shift (by positivity)).trans_eq (by ring))
      have hmul : 96 * (H : ℝ) ^ 3 *
          (2 * (d : ℝ) * Real.log (1 + 2 * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
            (d : ℝ) * Real.log (1 + 2 * B * (H : ℝ) * Real.sqrt d * (T : ℝ)) +
            2 * Real.log (Real.exp 1 + (H : ℝ) / δ) +
            (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ))) ≤
          (4224 : ℝ) * (H : ℝ) ^ 3 * (d : ℝ) * L :=
        (mul_le_mul_of_nonneg_left hcoll2 (by positivity)).trans_eq (by ring)
      exact add_le_add le_rfl hmul
    rw [show (4242 : ℝ) = 4224 + 18 by norm_num]
    exact episodic_linear_regret_core hH hd hT hL1 hsmall rfl rfl hlin run hprob

end LinearRegret

/-! ### 4. Unshifted-Logarithm Counterexample -/

section Counterexample

private noncomputable def linUnitBoolMDP : EpisodicMDP Unit Bool 1 where
  P _ := ProbabilityTheory.Kernel.const (Unit × Bool) (Measure.dirac ())
  isMarkov _ := inferInstance
  r _ sa := if sa.2 then 1 else 0
  measurable_r _ := Measurable.of_discrete
  r_nonneg _ sa := by split_ifs <;> norm_num
  r_le_one _ sa := by split_ifs <;> norm_num

private noncomputable def linUnitBoolPhi : Fin 1 → Unit × Bool → EuclideanSpace ℝ (Fin 2) :=
  fun _ sa ↦ WithLp.toLp 2 (if sa.2 then ![1, 0] else ![0, 1])

private noncomputable def linUnitBoolZeta : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ WithLp.toLp 2 ![1, 0]

private noncomputable def linUnitBoolMu : Fin 1 → Fin 2 → MeasureTheory.SignedMeasure Unit :=
  fun _ _ ↦ (Measure.dirac ()).toSignedMeasure

private theorem totalVariation_dirac_toSignedMeasure :
    (Measure.dirac ()).toSignedMeasure.totalVariation = Measure.dirac () := by
  let j : JordanDecomposition Unit := ⟨Measure.dirac (), 0, Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = (Measure.dirac ()).toSignedMeasure := by
    ext1 E _; rw [JordanDecomposition.toSignedMeasure, sub_apply]; simp [j]
  have hjd : (Measure.dirac ()).toSignedMeasure.toJordanDecomposition = j := by
    rw [← hj, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change (Measure.dirac ()).toSignedMeasure.toJordanDecomposition.posPart +
    (Measure.dirac ()).toSignedMeasure.toJordanDecomposition.negPart = Measure.dirac ()
  rw [hjd]; simp [j]

private theorem isEpisodicLinearMDP_linUnitBool :
    IsEpisodicLinearMDP linUnitBoolMDP 2 linUnitBoolPhi linUnitBoolZeta linUnitBoolMu := by
  refine ⟨fun _ ↦ Measurable.of_discrete, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ ⟨_, a⟩; rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    cases a <;> simp [linUnitBoolPhi]
  · intro _; rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_sqrt (by simp [linUnitBoolZeta])
  · intro _; rw [signedMeasureTVNorm_apply, Fin.sum_univ_two]
    have htv : ((Measure.dirac ()).toSignedMeasure.totalVariation Set.univ).toReal = 1 := by
      rw [totalVariation_dirac_toSignedMeasure]; simp
    simp only [linUnitBoolMu, htv]; norm_num
  · intro _ ⟨_, a⟩; rw [PiLp.inner_apply, Fin.sum_univ_two]
    cases a <;> simp [linUnitBoolMDP, linUnitBoolPhi, linUnitBoolZeta]
  · intro _ ⟨_, a⟩ E hE; rw [Fin.sum_univ_two]
    have hdir : (Measure.dirac ()).toSignedMeasure E = (Measure.dirac () E).toReal := by
      rw [Measure.toSignedMeasure_apply_measurable hE, Measure.real]
    cases a <;> simp [linUnitBoolMDP, linUnitBoolPhi, linUnitBoolMu, hdir]

private theorem linUnitBool_optVInit :
    episodicOptVInit linUnitBoolMDP (Measure.dirac ()) = 1 := by
  have hq : ∀ a : Bool, episodicOptQVal linUnitBoolMDP 0 ((), a) = if a then 1 else 0 := fun a ↦ by
    rw [episodicOptQVal_apply, show (0 : Fin 1).succ = Fin.last 1 from rfl]
    simp_rw [episodicOptVVal_last]; simp [linUnitBoolMDP]
  rw [episodicOptVInit_apply, integral_dirac, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    episodicOptVVal_castSucc]
  simp_rw [hq]
  exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ by cases a <;> norm_num)
    ((le_of_eq (by simp)).trans
      (Finset.le_sup' (fun a : Bool ↦ if a then (1 : ℝ) else 0) (Finset.mem_univ true)))

private theorem linUnitBool_vInit_eq (π : Fin 1 → Unit → Bool → ℝ) :
    episodicVInit linUnitBoolMDP (Measure.dirac ()) π = π 0 () true := by
  have hq : ∀ a : Bool, episodicQVal linUnitBoolMDP π 0 ((), a) = if a then 1 else 0 := fun a ↦ by
    rw [episodicQVal_apply, show (0 : Fin 1).succ = Fin.last 1 from rfl]
    simp_rw [episodicVVal_last]; simp [linUnitBoolMDP]
  rw [episodicVInit_apply, integral_dirac, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    episodicVVal_castSucc, proxyVStage_apply, Fintype.sum_bool, hq true, hq false]
  simp

private theorem linUnitBool_regret_ge_third {B : ℝ}
    (hB : B = (1 : ℝ) * Real.log (Fintype.card Bool) / ((2 : ℝ) * (1 : ℝ)))
    {π : Fin 1 → Unit → Bool → ℝ}
    (hπ : π ∈ Set.pi Set.univ (logLinearPolicyClass linUnitBoolPhi B)) :
    (1 / 3 : ℝ) ≤ episodicOptVInit linUnitBoolMDP (Measure.dirac ()) -
      episodicVInit linUnitBoolMDP (Measure.dirac ()) π := by
  rcases mem_logLinearPolicyClass_iff.mp (hπ 0 (Set.mem_univ 0)) with ⟨w, hw_mem, hw_eq⟩
  have hnorm_le : ‖w‖ ≤ Real.log 2 / Real.sqrt 2 := by
    have h1 := mem_logLinearParamSet_iff.mp hw_mem
    rw [hB, Fintype.card_bool] at h1
    have hsimp : (1 : ℝ) * Real.log (2 : ℕ) / ((2 : ℝ) * (1 : ℝ)) * (1 : ℕ) * Real.sqrt (2 : ℕ) =
        Real.log 2 / Real.sqrt 2 := by
      push_cast; field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
      rw [Real.sq_sqrt zero_le_two]
    linarith
  have hdiff_le : w.ofLp 0 - w.ofLp 1 ≤ Real.log 2 := by
    have hsq_norm : ‖w‖ ^ 2 = (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hsq_diff : (w.ofLp 0 - w.ofLp 1) ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
      rw [hsq_norm]; nlinarith [sq_nonneg (w.ofLp 0 + w.ofLp 1)]
    have hsq_bound : 2 * ‖w‖ ^ 2 ≤ (Real.log 2) ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg w) hnorm_le 2
      rw [div_pow, Real.sq_sqrt zero_le_two] at hp; linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    nlinarith [sq_nonneg (w.ofLp 0 - w.ofLp 1 - Real.log 2)]
  have hexp_le : Real.exp (w.ofLp 0) ≤ 2 * Real.exp (w.ofLp 1) := by
    have h1 : Real.exp (w.ofLp 0 - w.ofLp 1) ≤ 2 :=
      (Real.exp_le_exp.mpr hdiff_le).trans_eq (Real.exp_log zero_lt_two)
    rw [Real.exp_sub] at h1
    exact (div_le_iff₀ (Real.exp_pos _)).mp h1
  have hπ_true : π 0 () true ≤ 2 / 3 := by
    rw [← hw_eq, logLinearStagePolicy_apply, Finset.softmax_apply, Fintype.sum_bool]
    have h0 : inner ℝ (linUnitBoolPhi 0 ((), true)) w = w.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [linUnitBoolPhi]
    have h1 : inner ℝ (linUnitBoolPhi 0 ((), false)) w = w.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [linUnitBoolPhi]
    rw [h0, h1]
    have hden_pos : 0 < Real.exp (w.ofLp 0) + Real.exp (w.ofLp 1) := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  rw [linUnitBool_optVInit, linUnitBool_vInit_eq]; linarith

private noncomputable def linUnitBoolUnifMeas : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

private theorem isProbabilityMeasure_linUnitBoolUnifMeas :
    IsProbabilityMeasure linUnitBoolUnifMeas := ⟨by
  simp only [linUnitBoolUnifMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

private def linUnitBoolFilt : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => inferInstance
  mono' i j hij := by cases i with | zero => exact bot_le | succ i => cases j with
    | zero => omega | succ j => exact le_rfl
  le' | 0 => bot_le | _ + 1 => le_rfl

private noncomputable def linUnitBoolMaxQ : Fin 1 → Unit × Bool → ℝ :=
  fun h ↦ linearQFunc (linUnitBoolPhi h) (WithLp.toLp 2 ![1, 1])

private noncomputable def linUnitBoolUnifPi : Fin 1 → Unit → Bool → ℝ :=
  fun h ↦ logLinearStagePolicy (linUnitBoolPhi h) 0

private theorem linUnitBoolMaxQ_eval (h : Fin 1) (sa : Unit × Bool) :
    linUnitBoolMaxQ h sa = 1 := by
  rcases sa with ⟨_, a⟩
  rw [linUnitBoolMaxQ, linearQFunc_apply, PiLp.inner_apply, Fin.sum_univ_two]
  cases a <;> simp [linUnitBoolPhi]

private theorem linUnitBoolMaxQ_mem :
    linUnitBoolMaxQ ∈ Set.pi Set.univ (linearQClass linUnitBoolPhi) := fun h _ ↦ by
  refine mem_linearQClass_iff.mpr ⟨WithLp.toLp 2 ![1, 1],
    mem_linearQParamSet_iff.mpr ⟨?_, fun sa ↦ ?_⟩, rfl⟩
  · rw [Fin.fin_one_eq_zero h, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp; norm_num
  · rw [Fin.fin_one_eq_zero h]
    change |linUnitBoolMaxQ 0 sa| ≤ _; rw [linUnitBoolMaxQ_eval]; norm_num

private theorem linUnitBoolUnifPi_eval (h : Fin 1) (a : Bool) :
    linUnitBoolUnifPi h () a = 1 / 2 := by
  simp only [linUnitBoolUnifPi, logLinearStagePolicy_apply, Finset.softmax_apply,
    inner_zero_right, Real.exp_zero, Fintype.sum_bool]; norm_num

private noncomputable def linUnitBoolVACRun {B : ℝ} (hB : 0 ≤ B) (α : ℝ)
    (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass linUnitBoolPhi B) →
      IsEpisodicPolicy π) :
    EpisodicVACRun linUnitBoolMDP (Measure.dirac ()) (linearQClass linUnitBoolPhi)
      (logLinearPolicyClass linUnitBoolPhi B) hPcal_sub α 1
      linUnitBoolUnifMeas linUnitBoolFilt where
  isProb := isProbabilityMeasure_linUnitBoolUnifMeas
  f _ _ := linUnitBoolMaxQ
  π _ _ := linUnitBoolUnifPi
  ξ _ _ ω := (((), ω), ())
  f_mem _ _ _ := linUnitBoolMaxQ_mem
  π_mem _ _ _ h _ := mem_logLinearPolicyClass_iff.mpr ⟨0, zero_mem_logLinearParamSet hB, rfl⟩
  maximizes t ht ω f' hf' π' hπ' := by
    obtain rfl : t = 0 := by omega
    have hl1 : ∀ g p, episodicEmpiricalLoss linUnitBoolMDP (linearQClass linUnitBoolPhi)
        (fun _ ↦ []) g p = 0 := fun g p ↦ by
      rw [episodicEmpiricalLoss_apply, Fin.sum_univ_one, episodicStageLoss_def]
      have hne : (linearQClass linUnitBoolPhi 0).Nonempty :=
        ⟨linUnitBoolMaxQ 0, linUnitBoolMaxQ_mem 0 (Set.mem_univ 0)⟩
      have himg : (fun _ : Unit × Bool → ℝ ↦ (0 : ℝ)) '' linearQClass linUnitBoolPhi 0 =
          {0} := by
        ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨g₀, hg₀⟩ := hne; ⟨g₀, hg₀, h.symm⟩⟩
      simp [himg]
    have hnil : (fun _ : Fin 1 ↦ List.ofFn (fun _ : Fin 0 ↦ (((), ω), ()))) =
        fun _ : Fin 1 ↦ [] := by ext h; simp
    rw [episodicVACObjective_apply, episodicVACObjective_apply, hnil, hl1, hl1,
      mul_zero, sub_zero, sub_zero]
    have hmax1 : proxyVInit 1 (Measure.dirac ()) linUnitBoolMaxQ linUnitBoolUnifPi = 1 := by
      rw [proxyVInit_of_pos zero_lt_one, proxyVStageInit_apply, integral_dirac, proxyVStage_apply,
        Fintype.sum_bool, linUnitBoolMaxQ_eval, linUnitBoolMaxQ_eval, linUnitBoolUnifPi_eval,
        linUnitBoolUnifPi_eval]; norm_num
    have hle1 : proxyVInit 1 (Measure.dirac ()) f' π' ≤ 1 := by
      rw [proxyVInit_of_pos zero_lt_one, proxyVStageInit_apply, integral_dirac, proxyVStage_apply]
      exact (le_abs_self _).trans ((hPcal_sub hπ').stage 0 |>.abs_sum_mul_le (C := 1) fun a ↦ by
        simpa using abs_le_of_mem_pi_linearQClass hf' 0 ((), a))
    linarith only [hmax1, hle1]
  measurable_ξ _ _ _ := (measurable_const.prodMk measurable_id).prodMk measurable_const
  adapted_visitation _ _ _ _ _ _ := stronglyMeasurable_const
  condExp_ξ t ht h g hg_meas hg_bdd := by
    obtain rfl : t = 0 := by omega
    obtain rfl : h = 0 := Fin.fin_one_eq_zero h
    let _ : IsProbabilityMeasure linUnitBoolUnifMeas := isProbabilityMeasure_linUnitBoolUnifMeas
    rw [show (linUnitBoolFilt 0 : MeasurableSpace Bool) = ⊥ from rfl, MeasureTheory.condExp_bot]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    have hμf : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac false) := ⟨by simp⟩
    have hμt : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac true) := ⟨by simp⟩
    have hlhs : ∫ ω : Bool, g (((), ω), ()) ∂linUnitBoolUnifMeas =
        (1 / 2 : ℝ) * g (((), false), ()) + (1 / 2 : ℝ) * g (((), true), ()) := by
      rw [linUnitBoolUnifMeas, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp
    have hπ₀ : linUnitBoolUnifPi ∈ Set.pi Set.univ (logLinearPolicyClass linUnitBoolPhi B) :=
      fun _ _ ↦ mem_logLinearPolicyClass_iff.mpr ⟨0, zero_mem_logLinearParamSet hB, rfl⟩
    obtain ⟨C, hC⟩ := hg_bdd
    have hrhs : ∫ x, g x ∂((episodicVisitationMeasure linUnitBoolMDP (Measure.dirac ())
          linUnitBoolUnifPi (hPcal_sub hπ₀) 0) ⊗ₘ linUnitBoolMDP.P 0) =
        (1 / 2 : ℝ) * g (((), false), ()) + (1 / 2 : ℝ) * g (((), true), ()) := by
      rw [integral_episodicVisitationCompProd linUnitBoolMDP (Measure.dirac ()) linUnitBoolUnifPi
        (hPcal_sub hπ₀) 0 hg_meas ⟨C, hC⟩]
      have h_in : (fun sa : Unit × Bool ↦ ∫ s', g (sa, s') ∂(linUnitBoolMDP.P 0 sa)) =
          fun sa ↦ g (sa, ()) := by
        ext sa; change ∫ s', g (sa, s') ∂(ProbabilityTheory.Kernel.const (Unit × Bool)
          (Measure.dirac ()) sa) = _; rw [ProbabilityTheory.Kernel.const_apply, integral_dirac]
      rw [h_in, integral_episodicVisitationMeasure linUnitBoolMDP (Measure.dirac ())
        linUnitBoolUnifPi (hPcal_sub hπ₀) 0 Measurable.of_discrete ⟨C, fun sa ↦ hC (sa, ())⟩,
        Fin.castSucc_zero, stageStateMeasure_zero, integral_dirac, Fintype.sum_bool,
        linUnitBoolUnifPi_eval, linUnitBoolUnifPi_eval]; ring
    exact hlhs.trans hrhs.symm

/-- **Unshifted-logarithm boundary counterexample for episodic linear VAC**: on a genuine
2-dimensional, 1-step, 2-action episodic linear MDP (`S = Unit`, `A = Bool`, `H = 1`, `d = 2`,
`T = 1`), for every `δ ∈ [log 2, 1)` and every constant `C : ℝ`, the unshifted logarithm
`log(log|A| * T / δ)` is non-positive (collapsing the unshifted regret bound to `0`), a valid VAC
run exists at the unshifted step size, and every VAC run incurs regret at least `1 / 3 > 0`
almost surely, violating the unshifted regret bound with probability `0 < 1 - δ`. -/
theorem exists_episodic_linear_unshifted_log_counterexample :
    ∃ (M : EpisodicMDP Unit Bool 1) (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ)
      (φ : Fin 1 → Unit × Bool → EuclideanSpace ℝ (Fin 2))
      (ζ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (μ_s : Fin 1 → Fin 2 → MeasureTheory.SignedMeasure Unit)
      (hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
        (logLinearPolicyClass φ ((1 : ℝ) * Real.log (Fintype.card Bool) / ((2 : ℝ) * (1 : ℝ)))) →
        IsEpisodicPolicy π),
      IsEpisodicLinearMDP M 2 φ ζ μ_s ∧
      ∀ (C δ : ℝ), Real.log (Fintype.card Bool) ≤ δ → δ < 1 →
        Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) ≤ 0 ∧
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (ℱ : Filtration ℕ ‹MeasurableSpace Ω›),
          Nonempty (EpisodicVACRun M ρ (linearQClass φ)
            (logLinearPolicyClass φ ((1 : ℝ) * Real.log (Fintype.card Bool) / ((2 : ℝ) * (1 : ℝ))))
            hPcal_sub
            (Real.sqrt (Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ)) /
              ((1 : ℝ) ^ 2 * (1 : ℝ) * Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ))))
            1 μ ℱ)) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
          {α : ℝ}
          (run : EpisodicVACRun M ρ (linearQClass φ)
            (logLinearPolicyClass φ ((1 : ℝ) * Real.log (Fintype.card Bool) / ((2 : ℝ) * (1 : ℝ))))
            hPcal_sub α 1 μ ℱ),
          μ.real {ω | episodicRegret M ρ 1 (fun t ↦ run.π t ω) ≤
            C * (2 : ℝ) * (1 : ℝ) ^ 2 * Real.sqrt (1 : ℝ) *
              Real.sqrt (Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
                Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ)))} < 1 - δ := by
  let B₀ : ℝ := (1 : ℝ) * Real.log (Fintype.card Bool) / ((2 : ℝ) * (1 : ℝ))
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]; rw [Fintype.card_bool]
    have : 0 ≤ Real.log (2 : ℕ) := Real.log_nonneg (by norm_num)
    positivity
  let hPsub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (logLinearPolicyClass linUnitBoolPhi B₀) →
      IsEpisodicPolicy π :=
    fun _ hπ ↦ isEpisodicPolicy_of_mem_logLinearPolicyClass (B := B₀)
      isEpisodicLinearMDP_linUnitBool.measurable_φ hπ
  refine ⟨linUnitBoolMDP, Measure.dirac (), inferInstance, linUnitBoolPhi, linUnitBoolZeta,
    linUnitBoolMu, hPsub, isEpisodicLinearMDP_linUnitBool, fun C δ hδ_lo hδ_hi ↦ ?_⟩
  have hlog2_pos : 0 < Real.log (Fintype.card Bool) := by
    rw [Fintype.card_bool]; exact Real.log_pos (by norm_num)
  have hδ_pos : 0 < δ := lt_of_lt_of_le hlog2_pos hδ_lo
  have hlog_np : Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    rw [mul_one]; exact (div_le_one hδ_pos).mpr hδ_lo
  refine ⟨hlog_np,
    ⟨Bool, inferInstance, linUnitBoolUnifMeas, linUnitBoolFilt,
      ⟨linUnitBoolVACRun hB₀_nn _ hPsub⟩⟩,
    fun {Ω} _ {μ} {ℱ} {α} run ↦ ?_⟩
  have hprod_np : Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
      Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hlog_np (Real.log_nonneg (by norm_num))
  have hsqrt_zero : Real.sqrt (Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
      Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ))) = 0 := Real.sqrt_eq_zero_of_nonpos hprod_np
  have hempty : {ω : Ω | episodicRegret linUnitBoolMDP (Measure.dirac ()) 1
        (fun t ↦ run.π t ω) ≤
      C * (2 : ℝ) * (1 : ℝ) ^ 2 * Real.sqrt (1 : ℝ) *
        Real.sqrt (Real.log (Real.log (Fintype.card Bool) * (1 : ℝ) / δ) *
          Real.log (1 + (1 : ℝ) ^ (3 / 2 : ℝ) / (2 : ℝ)))} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, hsqrt_zero, mul_zero, episodicRegret_apply,
      Finset.sum_range_one] at hω
    linarith [linUnitBool_regret_ge_third rfl (run.π_mem 0 zero_lt_one ω)]
  rw [hempty, measureReal_empty]; linarith

end Counterexample

end Papers.arxiv_2506_22401
