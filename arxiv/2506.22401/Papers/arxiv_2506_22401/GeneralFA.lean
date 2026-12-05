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

public import Papers.arxiv_2506_22401.EpisodicLossEngine

/-!
# Episodic VAC Regret Bound under General Function Approximation

This module proves `thm:Q_opt_regret_general_fa` (`appendix_general_fa.tex` of
`arXiv:2506.22401v1`) under standard Lean axioms, together with the verbatim unshifted corollary
when `1 ≤ gecDimension` and the zero-GEC positive-regret counterexample.
-/

public section

namespace Papers.arxiv_2506_22401

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 4. Regret Bound under General Function Approximation and Counterexample -/

section GeneralFARegret

private theorem general_fa_regret_core {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nontrivial A] {H T : ℕ} {M : EpisodicMDP S A H} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)}
    {B δ L d_gec d_eff α C_loss : ℝ}
    (hH : 0 < H) (hT : 0 < T) (hB : 0 < B) (hC : 0 < C_loss) (hL1 : 1 ≤ L)
    (hd1 : 1 ≤ d_eff) (hd_le : d_gec ≤ d_eff)
    (hB_eq : B = (T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))
    (hα_eq : α = Real.sqrt (d_eff / ((T : ℝ) * (H : ℝ) ^ 3 * L)))
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal B) → IsEpisodicPolicy π}
    (hQ : IsGeneralFAQClass M Qcal (generalFAPolicyClass Qcal B))
    (hgec : HasLowGEC M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub T)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub α T μ ℱ)
    (hd_eq : d_gec = gecDimension M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub T
      (Real.sqrt ((H : ℝ) / (T : ℝ))))
    (hprob : 1 - δ ≤ μ.real {ω | ∀ t (ht : t < T),
      episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω))
          (episodicOptQVal M) (generalFABoltzmannOptPolicy M B) -
        episodicEmpiricalLoss M Qcal
          (fun h ↦ List.ofFn (fun i : Fin t ↦ run.ξ i.1 h ω)) (run.f t ω) (run.π t ω) ≤
      -(1 / 2) * ∑ i : Fin t, ∑ h : Fin H,
          (∫ sa, episodicSqBellmanErr M (run.f t ω) h sa (run.π t ω)
            ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
              (hPcal_sub (run.π_mem i.1 (i.2.trans ht) ω)) h)) +
        C_loss * (H : ℝ) ^ 3 * (L + (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)))}) :
    1 - δ ≤ μ.real {ω | episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
      (2 * C_loss + 5) * (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) *
        Real.sqrt (L * d_eff)} := by
  let _ : IsProbabilityMeasure μ := run.isProb
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hlogA_pos : 0 < Real.log (Fintype.card A) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have h_gap_one : (T : ℝ) * Real.log (Fintype.card A) / (B * (H : ℝ)) = 1 := by
    rw [hB_eq]; field_simp
  have h_logB : Real.log (Fintype.card A) / B = (H : ℝ) / (T : ℝ) := by rw [hB_eq]; field_simp
  have hgec_bound := (satisfiesGECBound_gecDimension hgec (by positivity :
    0 < Real.sqrt ((H : ℝ) / (T : ℝ)))).mono_d (hd_eq ▸ hd_le)
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  change episodicRegret M ρ T (fun t ↦ run.π t ω) ≤ _
  rw [episodicRegret_eq_add (f_seq := fun t ↦ run.f t ω)]
  let S_t : Fin T → ℝ := fun t ↦ ∑ i : Fin t.1, ∑ h : Fin H,
    ∫ sa, episodicSqBellmanErr M (run.f t.1 ω) h sa (run.π t.1 ω)
      ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
        (hPcal_sub (run.π_mem i.1 (i.2.trans t.2) ω)) h)
  have hval_diff := (general_fa_opt_value_diff_init M ρ hB).2.trans_eq h_logB
  have h_i_term : ∀ t : Fin T, episodicOptVInit M ρ - proxyVInit H ρ (run.f t.1 ω) (run.π t.1 ω) ≤
      -(α / 2) * S_t t + 2 * C_loss * α * (H : ℝ) ^ 3 * L + (H : ℝ) / (T : ℝ) := fun t ↦ by
    have hopt := run.proxyVInit_sub_le hQ.realizable (generalFABoltzmannOptPolicy_mem hQ B) t.2 ω
    have hloss := mul_le_mul_of_nonneg_left (hω t.1 t.2) hα_pos.le
    have hS_eq : (∑ i : Fin t.1, ∑ h : Fin H, ∫ sa, episodicSqBellmanErr M (run.f t.1 ω) h sa
        (run.π t.1 ω) ∂(episodicVisitationMeasure M ρ (run.π i.1 ω)
          (hPcal_sub (run.π_mem i.1 (i.2.trans t.2) ω)) h)) = S_t t := rfl
    rw [h_gap_one, hS_eq] at hloss
    have h2L : C_loss * (H : ℝ) ^ 3 * (L + 1) ≤ 2 * C_loss * (H : ℝ) ^ 3 * L :=
      (mul_le_mul_of_nonneg_left (show L + 1 ≤ 2 * L from by linarith only [hL1])
        (by positivity)).trans_eq (by ring)
    have hloss' : α * (-(1 / 2) * S_t t + C_loss * (H : ℝ) ^ 3 * (L + 1)) ≤
        -(α / 2) * S_t t + 2 * C_loss * α * (H : ℝ) ^ 3 * L := by
      nlinarith only [h2L, hα_pos]
    linarith only [hval_diff, hopt, hloss, hloss']
  have h_sum_i : (∑ t ∈ Finset.range T,
        (episodicOptVInit M ρ - proxyVInit H ρ (run.f t ω) (run.π t ω))) ≤
      -(α / 2) * (∑ t : Fin T, S_t t) + 2 * C_loss * α * ((T : ℝ) * (H : ℝ) ^ 3 * L) +
        (H : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_le_sum fun t _ ↦ h_i_term t).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp
  have h_sum_ii := (satisfiesGECBound_iff.mp hgec_bound).2 (fun t ↦ run.f t ω) (fun t ↦ run.π t ω)
    (fun t ht ↦ run.f_mem t ht ω) (fun t ht ↦ run.π_mem t ht ω) (α / 2) (half_pos hα_pos)
  change _ ≤ (α / 2) * (∑ t : Fin T, S_t t) + d_eff / (α / 2) +
    Real.sqrt (d_eff * (H : ℝ) * (T : ℝ)) + Real.sqrt ((H : ℝ) / (T : ℝ)) * (H : ℝ) * (T : ℝ)
    at h_sum_ii
  let D : ℝ := (T : ℝ) * (H : ℝ) ^ 3 * L
  let R : ℝ := (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (L * d_eff)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hH32 : (H : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt ((H : ℝ) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (H : ℝ) 3, ← Real.rpow_mul hH_pos.le]; norm_num
  have hR_eq : Real.sqrt (d_eff * D) = R := by
    rw [show d_eff * D = ((H : ℝ) ^ 3 * (T : ℝ)) * (L * d_eff) by dsimp only [D]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), ← hH32]
  have hαD : α * D = R := by
    calc α * D = (Real.sqrt d_eff / Real.sqrt D) * (Real.sqrt D * Real.sqrt D) := by
          rw [hα_eq, Real.sqrt_div (by positivity), Real.mul_self_sqrt hD_pos.le]
      _ = Real.sqrt d_eff * Real.sqrt D := by field_simp
      _ = R := by rw [← Real.sqrt_mul (by positivity), hR_eq]
  have hdα : d_eff / (α / 2) = 2 * R := by
    have hRα : R * α = d_eff := by
      calc R * α = (Real.sqrt d_eff * Real.sqrt D) * (Real.sqrt d_eff / Real.sqrt D) := by
            rw [← hR_eq, Real.sqrt_mul (by positivity), hα_eq, Real.sqrt_div (by positivity)]
        _ = d_eff := by field_simp; exact Real.sq_sqrt (zero_le_one.trans hd1)
    field_simp [hα_pos.ne']; linarith only [hRα]
  have hsqrt_ht : Real.sqrt (d_eff * (H : ℝ) * (T : ℝ)) ≤ R := by
    rw [← hR_eq]; refine Real.sqrt_le_sqrt ?_
    have hH_cube : (H : ℝ) ≤ (H : ℝ) ^ 3 := le_self_pow₀ hH1 (by norm_num)
    exact (by nlinarith only [hH_cube, hL1, show 0 ≤ d_eff * (T : ℝ) by positivity,
      show 0 ≤ d_eff * (H : ℝ) ^ 3 * (T : ℝ) by positivity] :
      d_eff * (H : ℝ) * (T : ℝ) ≤ d_eff * (H : ℝ) ^ 3 * (T : ℝ) * L).trans_eq
      (by dsimp only [D]; ring)
  have h1_le_sqrtLd : 1 ≤ Real.sqrt (L * d_eff) :=
    Real.one_le_sqrt.mpr (by nlinarith only [hL1, hd1])
  have hH_le_R : (H : ℝ) ≤ R := by
    have h1 : (H : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have h2 : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr hT1
    calc (H : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) * 1 * 1 := by linarith only [h1]
      _ ≤ R := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1_le_sqrtLd
        zero_le_one (by positivity)
  have hlam_le_R : Real.sqrt ((H : ℝ) / (T : ℝ)) * (H : ℝ) * (T : ℝ) ≤ R := by
    have h_eq : Real.sqrt ((H : ℝ) / (T : ℝ)) * (H : ℝ) * (T : ℝ) =
        (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_div hH_pos.le, hH32, show (H : ℝ) ^ 3 = (H : ℝ) ^ 2 * (H : ℝ) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hH_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr hT_pos]; exact (Real.sq_sqrt hT_pos.le).symm
    rw [h_eq]; exact le_mul_of_one_le_right (by positivity) h1_le_sqrtLd
  have hC_term : 2 * C_loss * α * D = 2 * C_loss * R := by rw [mul_assoc, hαD]
  have hsum_add := add_le_add h_sum_i h_sum_ii
  change _ ≤ -(α / 2) * (∑ t : Fin T, S_t t) + 2 * C_loss * α * D + (H : ℝ) +
    ((α / 2) * (∑ t : Fin T, S_t t) + d_eff / (α / 2) + Real.sqrt (d_eff * (H : ℝ) * (T : ℝ)) +
      Real.sqrt ((H : ℝ) / (T : ℝ)) * (H : ℝ) * (T : ℝ)) at hsum_add
  linarith only [hsum_add, hdα, hsqrt_ht, hH_le_R, hlam_le_R, hC_term]

/-- **General function approximation VAC regret bound (`thm:Q_opt_regret_general_fa`)**. -/
theorem general_fa_vac_regret_bound {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nontrivial A] {H T : ℕ} {M : EpisodicMDP S A H} {ρ : Measure S}
    [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)} {δ : ℝ}
    (hH : 0 < H) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) →
      IsEpisodicPolicy π}
    (hQ : IsGeneralFAQClass M Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))))
    (hgec : HasLowGEC M ρ Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub T)
    (hcov : HasFiniteSupCovering Qcal)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub
      (Real.sqrt (max 1 (gecDimension M ρ Qcal
          (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub T
          (Real.sqrt ((H : ℝ) / (T : ℝ)))) /
        ((T : ℝ) * (H : ℝ) ^ 3 *
          (Real.log ((qClassSupCoveringMax Qcal
            ⟨1 / ((T : ℝ) * max 1 ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))),
              by positivity⟩).toNat : ℝ) +
            Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ))))) T μ ℱ) :
    let B : ℝ := (T : ℝ) * Real.log (Fintype.card A) / (H : ℝ)
    let ε_B : ℝ≥0 := ⟨1 / ((T : ℝ) * max 1 B), by positivity⟩
    let L : ℝ := Real.log ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) +
      Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ)
    let d_eff : ℝ := max 1 (gecDimension M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub T
      (Real.sqrt ((H : ℝ) / (T : ℝ))))
    1 - δ ≤ μ.real {ω | episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
      (581 : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (L * d_eff)} := by
  intro B ε_B L d_eff
  have hlogA_pos : 0 < Real.log (Fintype.card A) :=
    Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hεB_pos : 0 < ε_B := by change (0 : ℝ) < 1 / ((T : ℝ) * max 1 B); positivity
  have hN1 : (1 : ℝ) ≤ ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) := by
    exact_mod_cast one_le_toNat_qClassSupCoveringMax ⟨0, hH⟩ (hQ.nonempty_stage ⟨0, hH⟩)
      ((hasFiniteSupCovering_iff.mp hcov) ε_B hεB_pos)
  have hL1 : 1 ≤ L := by
    have hlogN_nn := Real.log_nonneg hN1
    have hlog2 : 1 ≤ Real.log (Real.exp 1 + (T : ℝ) * (H : ℝ) / δ) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        (by linarith [show 0 ≤ (T : ℝ) * (H : ℝ) / δ by positivity]))
    dsimp only [L]; linarith
  have hprob := general_fa_loss_diff_bound hH hT hB_pos hδ0 hδ1 hQ hcov run
  rw [show (581 : ℝ) = 2 * 288 + 5 by norm_num]
  exact general_fa_regret_core hH hT hB_pos (by norm_num) hL1 (le_max_left 1 _) (le_max_right 1 _)
    rfl rfl hQ hgec run rfl hprob

/-- Verbatim unshifted-logarithm and unclipped-GEC corollary of `general_fa_vac_regret_bound`. -/
theorem general_fa_vac_regret_bound_of_one_le_gec {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [Fintype A] [Nontrivial A] {H T : ℕ} {M : EpisodicMDP S A H}
    {ρ : Measure S} [IsProbabilityMeasure ρ] {Qcal : Fin H → Set (S × A → ℝ)} {δ : ℝ}
    (hH : 0 < H) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB1 : 1 ≤ (T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))
    (hexp : Real.exp 1 ≤ (T : ℝ) * (H : ℝ) / δ)
    {hPcal_sub : ∀ ⦃π⦄, π ∈ Set.pi Set.univ
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) →
      IsEpisodicPolicy π}
    (hQ : IsGeneralFAQClass M Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))))
    (hgec : HasLowGEC M ρ Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub T)
    (hcov : HasFiniteSupCovering Qcal)
    (hd1 : 1 ≤ gecDimension M ρ Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub T
      (Real.sqrt ((H : ℝ) / (T : ℝ))))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    (run : EpisodicVACRun M ρ Qcal
      (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub
      (Real.sqrt (gecDimension M ρ Qcal
          (generalFAPolicyClass Qcal ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ))) hPcal_sub T
          (Real.sqrt ((H : ℝ) / (T : ℝ))) /
        ((T : ℝ) * (H : ℝ) ^ 3 *
          (Real.log ((qClassSupCoveringMax Qcal
            ⟨(1 / (T : ℝ)) / ((T : ℝ) * Real.log (Fintype.card A) / (H : ℝ)),
              by positivity⟩).toNat : ℝ) +
            Real.log ((T : ℝ) * (H : ℝ) / δ))))) T μ ℱ) :
    let B : ℝ := (T : ℝ) * Real.log (Fintype.card A) / (H : ℝ)
    let ε_B : ℝ≥0 := ⟨(1 / (T : ℝ)) / B, by positivity⟩
    let L : ℝ := Real.log ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) +
      Real.log ((T : ℝ) * (H : ℝ) / δ)
    let d_gec : ℝ := gecDimension M ρ Qcal (generalFAPolicyClass Qcal B) hPcal_sub T
      (Real.sqrt ((H : ℝ) / (T : ℝ)))
    1 - δ ≤ μ.real {ω | episodicRegret M ρ T (fun t ↦ run.π t ω) ≤
      (1157 : ℝ) * (H : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (L * d_gec)} := by
  intro B ε_B L d_gec
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hεB_pos : 0 < ε_B := by change (0 : ℝ) < (1 / (T : ℝ)) / B; positivity
  have hN1 : (1 : ℝ) ≤ ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ) := by
    exact_mod_cast one_le_toNat_qClassSupCoveringMax ⟨0, hH⟩ (hQ.nonempty_stage ⟨0, hH⟩)
      ((hasFiniteSupCovering_iff.mp hcov) ε_B hεB_pos)
  have hL1 : 1 ≤ L := by
    have hlogN_nn := Real.log_nonneg hN1
    have hlog2 : 1 ≤ Real.log ((T : ℝ) * (H : ℝ) / δ) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
    dsimp only [L]; linarith
  have hprob := general_fa_loss_diff_bound_of_one_le hH hT hB1 hδ0 hδ1 hexp hQ hcov run
  rw [show (1157 : ℝ) = 2 * 576 + 5 by norm_num]
  exact general_fa_regret_core hH hT hB_pos (by norm_num) hL1 hd1 le_rfl rfl rfl hQ hgec run rfl
    hprob

section Counterexample

private noncomputable def unitBoolMDP : EpisodicMDP Unit Bool 1 where
  P _ := ProbabilityTheory.Kernel.const (Unit × Bool) (Measure.dirac ())
  isMarkov _ := inferInstance; r _ sa := if sa.2 then 1 else 0
  measurable_r _ := Measurable.of_discrete
  r_nonneg _ sa := by split_ifs <;> norm_num
  r_le_one _ sa := by split_ifs <;> norm_num
private theorem unitBoolMDP_optQVal (h : Fin 1) (sa : Unit × Bool) :
    episodicOptQVal unitBoolMDP h sa = if sa.2 then 1 else 0 := by
  have hh : h.succ = Fin.last 1 := by rw [Fin.fin_one_eq_zero h]; rfl
  rw [episodicOptQVal_apply, hh]; simp_rw [episodicOptVVal_last]
  simp only [integral_zero, add_zero]; rfl
private noncomputable def unitBoolQcal : Fin 1 → Set (Unit × Bool → ℝ) :=
  fun _ ↦ {episodicOptQVal unitBoolMDP 0}
private noncomputable def unitBoolPi₀ (B : ℝ) : Fin 1 → Unit → Bool → ℝ :=
  fun _ ↦ boltzmannStagePolicy B (episodicOptQVal unitBoolMDP 0)
private theorem unitBoolPi₀_eval {B : ℝ} (hB : B = Real.log (Fintype.card Bool)) (h : Fin 1) :
    unitBoolPi₀ B h () false = 1 / 3 ∧ unitBoolPi₀ B h () true = 2 / 3 := by
  simp only [unitBoolPi₀, boltzmannStagePolicy_apply, Finset.softmax_apply,
    unitBoolMDP_optQVal, Fintype.sum_bool, hB, Fintype.card_bool]
  simp [Real.exp_log zero_lt_two]; constructor <;> norm_num
private theorem isEpisodicPolicy_unitBool (B : ℝ) : ∀ ⦃π : Fin 1 → Unit → Bool → ℝ⦄,
    π ∈ Set.pi Set.univ (generalFAPolicyClass unitBoolQcal B) → IsEpisodicPolicy π :=
  isEpisodicPolicy_of_mem_generalFAPolicyClass fun _ _ _ ↦ Measurable.of_discrete
private theorem unitBool_f_eq {f : Fin 1 → Unit × Bool → ℝ}
    (hf : f ∈ Set.pi Set.univ unitBoolQcal) : f = episodicOptQVal unitBoolMDP := by
  ext h sa; rw [Fin.fin_one_eq_zero h]
  exact congrFun (Set.mem_singleton_iff.mp (hf 0 (Set.mem_univ 0))) sa
private theorem unitBool_pi_eq {B : ℝ} {π : Fin 1 → Unit → Bool → ℝ}
    (hπ : π ∈ Set.pi Set.univ (generalFAPolicyClass unitBoolQcal B)) : π = unitBoolPi₀ B := by
  ext h s a; rw [Fin.fin_one_eq_zero h]
  rcases mem_generalFAPolicyClass_iff.mp (hπ 0 (Set.mem_univ 0)) with ⟨Q_h, hQm, hQeq⟩
  rw [← hQeq, Set.mem_singleton_iff.mp hQm]; rfl
private theorem isGeneralFAQClass_unitBool (B : ℝ) :
    IsGeneralFAQClass unitBoolMDP unitBoolQcal (generalFAPolicyClass unitBoolQcal B) :=
  { realizable := fun h _ ↦ by rw [Fin.fin_one_eq_zero h]; exact Set.mem_singleton _
    bellman_complete := fun π _ f _ h _ ↦ by
      rw [Fin.fin_one_eq_zero h]; simp only [unitBoolQcal, Set.mem_singleton_iff]
      ext ⟨u, a⟩; rw [episodicBellmanOp_apply, unitBoolMDP_optQVal]; simp [nextStageVal_apply]; rfl
    measurable_mem := fun _ _ _ ↦ Measurable.of_discrete
    norm_le := fun h f_h hf sa ↦ by
      rw [Fin.fin_one_eq_zero h] at hf ⊢; rcases Set.mem_singleton_iff.mp hf with rfl
      rw [unitBoolMDP_optQVal]; split_ifs <;> norm_num }
private theorem unitBool_vInit {B : ℝ} (hB : B = Real.log (Fintype.card Bool)) :
    episodicVInit unitBoolMDP (Measure.dirac ()) (unitBoolPi₀ B) = 2 / 3 := by
  have hq : ∀ a : Bool, episodicQVal unitBoolMDP (unitBoolPi₀ B) 0 ((), a) = if a then 1 else 0 :=
    fun a ↦ by
      rw [episodicQVal_apply, show (0 : Fin 1).succ = Fin.last 1 from rfl]
      simp_rw [episodicVVal_last]; simp [unitBoolMDP]
  rw [episodicVInit_apply, integral_dirac, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
    episodicVVal_castSucc, proxyVStage_apply, Fintype.sum_bool, hq true, hq false,
    (unitBoolPi₀_eval hB 0).1, (unitBoolPi₀_eval hB 0).2]; norm_num
private theorem gecBound_zero_unitBool {B : ℝ} (hB : B = Real.log (Fintype.card Bool))
    {lam_tilde : ℝ} (_hlam : 0 < lam_tilde) :
    SatisfiesGECBound unitBoolMDP (Measure.dirac ()) unitBoolQcal
      (generalFAPolicyClass unitBoolQcal B) (isEpisodicPolicy_unitBool B) 1 lam_tilde 0 := by
  refine satisfiesGECBound_iff.mpr ⟨le_rfl, fun f_seq π_seq hf hπ η hη ↦ ?_⟩
  have hpv : proxyVInit 1 (Measure.dirac ()) (episodicOptQVal unitBoolMDP) (unitBoolPi₀ B) =
      2 / 3 := by
    rw [proxyVInit_of_pos zero_lt_one, proxyVStageInit_apply, integral_dirac, proxyVStage_apply,
      Fintype.sum_bool, unitBoolMDP_optQVal, unitBoolMDP_optQVal, (unitBoolPi₀_eval hB _).1,
      (unitBoolPi₀_eval hB _).2]; norm_num
  rw [Finset.sum_range_one, unitBool_f_eq (hf 0 zero_lt_one), unitBool_pi_eq (hπ 0 zero_lt_one),
    hpv, unitBool_vInit hB, sub_self]
  have hS_nn : 0 ≤ ∑ t : Fin 1, ∑ i : Fin t.1, ∑ h : Fin 1,
      ∫ sa, episodicSqBellmanErr unitBoolMDP (f_seq t.1) h sa (π_seq t.1)
        ∂(episodicVisitationMeasure unitBoolMDP (Measure.dirac ()) (π_seq i.1)
          (isEpisodicPolicy_unitBool B (hπ i.1 (i.2.trans t.2))) h) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ episodicSqBellmanErr_nonneg _ _ _ _ _
  positivity
private theorem gecDimension_unitBool {B : ℝ} (hB : B = Real.log (Fintype.card Bool))
    {lam_tilde : ℝ} (hlam : 0 < lam_tilde) :
    gecDimension unitBoolMDP (Measure.dirac ()) unitBoolQcal
      (generalFAPolicyClass unitBoolQcal B) (isEpisodicPolicy_unitBool B) 1 lam_tilde = 0 :=
  le_antisymm (gecDimension_le (gecBound_zero_unitBool hB hlam))
    (gecDimension_nonneg _ _ _ _ _ _ _)
private theorem qClassSupCoveringMax_unitBool (ε : ℝ≥0) :
    qClassSupCoveringMax unitBoolQcal ε = 1 := by
  rw [qClassSupCoveringMax_apply]; refine le_antisymm (iSup_le fun h ↦ ?_) (le_iSup_of_le 0 ?_)
  · rw [Fin.fin_one_eq_zero h]
    simp [unitBoolQcal, Set.image_singleton, Metric.coveringNumber_singleton]
  · simp [unitBoolQcal, Set.image_singleton, Metric.coveringNumber_singleton]
private noncomputable def unitBoolMeas : Measure Bool :=
  ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true
private theorem isProbabilityMeasure_unitBoolMeas : IsProbabilityMeasure unitBoolMeas :=
  ⟨by
    simp only [unitBoolMeas, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
private def unitBoolFilt : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => inferInstance
  mono' i j hij := by cases i with | zero => exact bot_le | succ i => cases j with
    | zero => omega | succ j => exact le_rfl
  le' | 0 => bot_le | _ + 1 => le_rfl
private noncomputable def unitBoolRun {B : ℝ} (hB : B = Real.log (Fintype.card Bool)) (α : ℝ) :
    EpisodicVACRun unitBoolMDP (Measure.dirac ()) unitBoolQcal
      (generalFAPolicyClass unitBoolQcal B) (isEpisodicPolicy_unitBool B)
      α 1 unitBoolMeas unitBoolFilt where
  isProb := isProbabilityMeasure_unitBoolMeas; f _ _ := episodicOptQVal unitBoolMDP
  π _ _ := unitBoolPi₀ B; ξ _ _ ω := (((), ω), ())
  f_mem _ _ _ := (isGeneralFAQClass_unitBool B).realizable
  π_mem _ _ _ h _ := mem_generalFAPolicyClass_iff.mpr ⟨episodicOptQVal unitBoolMDP 0, by
    rw [Fin.fin_one_eq_zero h]; exact Set.mem_singleton _, by rw [Fin.fin_one_eq_zero h]; rfl⟩
  maximizes _ _ _ f' hf' π' hπ' := by rw [unitBool_f_eq hf', unitBool_pi_eq hπ']
  measurable_ξ _ _ _ := (measurable_const.prodMk measurable_id).prodMk measurable_const
  adapted_visitation _ _ _ _ _ _ := stronglyMeasurable_const
  condExp_ξ t ht h g hg_meas hg_bdd := by
    obtain rfl : t = 0 := by omega
    obtain rfl : h = 0 := Fin.fin_one_eq_zero h
    let _ : IsProbabilityMeasure unitBoolMeas := isProbabilityMeasure_unitBoolMeas
    rw [show (unitBoolFilt 0 : MeasurableSpace Bool) = ⊥ from rfl, MeasureTheory.condExp_bot]
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    have hμf : IsFiniteMeasure (ENNReal.ofReal (1 / 3) • Measure.dirac false) := ⟨by simp⟩
    have hμt : IsFiniteMeasure (ENNReal.ofReal (2 / 3) • Measure.dirac true) := ⟨by simp⟩
    have hlhs : ∫ ω : Bool, g (((), ω), ()) ∂unitBoolMeas =
        (1 / 3 : ℝ) * g (((), false), ()) + (2 / 3 : ℝ) * g (((), true), ()) := by
      rw [unitBoolMeas, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    have hπ₀ : unitBoolPi₀ B ∈ Set.pi Set.univ (generalFAPolicyClass unitBoolQcal B) :=
      fun h' _ ↦ mem_generalFAPolicyClass_iff.mpr ⟨episodicOptQVal unitBoolMDP 0,
        by rw [Fin.fin_one_eq_zero h']; exact rfl, by rw [Fin.fin_one_eq_zero h']; rfl⟩
    obtain ⟨C, hC⟩ := hg_bdd
    have hrhs : ∫ x, g x ∂((episodicVisitationMeasure unitBoolMDP (Measure.dirac ())
          (unitBoolPi₀ B) (isEpisodicPolicy_unitBool B hπ₀) 0) ⊗ₘ unitBoolMDP.P 0) =
        (1 / 3 : ℝ) * g (((), false), ()) + (2 / 3 : ℝ) * g (((), true), ()) := by
      rw [integral_episodicVisitationCompProd unitBoolMDP (Measure.dirac ()) (unitBoolPi₀ B)
        (isEpisodicPolicy_unitBool B hπ₀) 0 hg_meas ⟨C, hC⟩]
      have h_in : (fun sa : Unit × Bool ↦ ∫ s', g (sa, s') ∂(unitBoolMDP.P 0 sa)) =
          fun sa ↦ g (sa, ()) := by
        ext sa; change ∫ s', g (sa, s') ∂(ProbabilityTheory.Kernel.const (Unit × Bool)
          (Measure.dirac ()) sa) = _; rw [ProbabilityTheory.Kernel.const_apply, integral_dirac]
      rw [h_in, integral_episodicVisitationMeasure unitBoolMDP (Measure.dirac ()) (unitBoolPi₀ B)
        (isEpisodicPolicy_unitBool B hπ₀) 0 Measurable.of_discrete ⟨C, fun sa ↦ hC (sa, ())⟩,
        Fin.castSucc_zero, stageStateMeasure_zero, integral_dirac, Fintype.sum_bool,
        (unitBoolPi₀_eval hB 0).1, (unitBoolPi₀_eval hB 0).2]; ring
    exact hlhs.trans hrhs.symm

/-- **Errata 5 counterexample (`appendix_general_fa.tex`, Theorem 2)**. -/
theorem exists_zero_gec_positive_regret_counterexample :
    ∃ (M : EpisodicMDP Unit Bool 1) (ρ : Measure Unit) (_ : IsProbabilityMeasure ρ)
      (Qcal : Fin 1 → Set (Unit × Bool → ℝ))
      (hPcal_sub : ∀ ⦃π⦄,
        π ∈ Set.pi Set.univ (generalFAPolicyClass Qcal (Real.log (Fintype.card Bool))) →
        IsEpisodicPolicy π),
      IsGeneralFAQClass M Qcal (generalFAPolicyClass Qcal (Real.log (Fintype.card Bool))) ∧
      HasLowGEC M ρ Qcal (generalFAPolicyClass Qcal (Real.log (Fintype.card Bool)))
        hPcal_sub 1 ∧
      HasFiniteSupCovering Qcal ∧
      gecDimension M ρ Qcal (generalFAPolicyClass Qcal (Real.log (Fintype.card Bool)))
        hPcal_sub 1 (Real.sqrt ((1 : ℝ) / (1 : ℝ))) = 0 ∧
      ∀ (α C δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
          (run : EpisodicVACRun M ρ Qcal
            (generalFAPolicyClass Qcal (Real.log (Fintype.card Bool)))
            hPcal_sub α 1 μ ℱ),
          let ε_B : ℝ≥0 := ⟨(1 / (1 : ℝ)) / (Real.log (Fintype.card Bool)), by positivity⟩
          μ.real {ω | episodicRegret M ρ 1 (fun t ↦ run.π t ω) ≤
            C * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (1 : ℝ) *
              Real.sqrt ((Real.log ((1 : ℝ) * (1 : ℝ) / δ) +
                Real.log ((qClassSupCoveringMax Qcal ε_B).toNat : ℝ)) *
                gecDimension M ρ Qcal
                  (generalFAPolicyClass Qcal (Real.log (Fintype.card Bool)))
                  hPcal_sub 1 (Real.sqrt ((1 : ℝ) / (1 : ℝ))))} < 1 - δ := by
  let B₀ : ℝ := Real.log (Fintype.card Bool)
  refine ⟨unitBoolMDP, Measure.dirac (), inferInstance, unitBoolQcal,
    isEpisodicPolicy_unitBool B₀, isGeneralFAQClass_unitBool B₀,
    hasLowGEC_iff.mpr fun _ hlam ↦ ⟨0, gecBound_zero_unitBool rfl hlam⟩,
    hasFiniteSupCovering_iff.mpr fun ε _ ↦ ?_,
    gecDimension_unitBool rfl (by positivity), fun α C δ hδ0 hδ1 ↦ ?_⟩
  · rw [qClassSupCoveringMax_unitBool]; exact ENat.natCast_lt_top 1
  · refine ⟨Bool, inferInstance, unitBoolMeas, unitBoolFilt, unitBoolRun rfl α, ?_⟩
    let _ : IsProbabilityMeasure unitBoolMeas := isProbabilityMeasure_unitBoolMeas
    have hd_zero := gecDimension_unitBool (B := B₀) rfl
      (lam_tilde := Real.sqrt ((1 : ℝ) / (1 : ℝ))) (by positivity)
    have hoptV : episodicOptVInit unitBoolMDP (Measure.dirac ()) = 1 := by
      rw [episodicOptVInit_apply, integral_dirac,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, episodicOptVVal_castSucc]
      simp only [unitBoolMDP_optQVal]
      exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ by
        split_ifs <;> norm_num) ((le_of_eq (by simp)).trans (Finset.le_sup'
          (fun a : Bool ↦ if a then (1 : ℝ) else 0) (Finset.mem_univ true)))
    have hreg : ∀ ω : Bool, episodicRegret unitBoolMDP (Measure.dirac ()) 1
        (fun t ↦ (unitBoolRun (B := B₀) rfl α).π t ω) = 1 / 3 := fun _ ↦ by
      dsimp only [unitBoolRun]
      rw [episodicRegret_apply, Finset.sum_range_one, hoptV, unitBool_vInit (B := B₀) rfl]
      norm_num
    have hempty : {ω : Bool | episodicRegret unitBoolMDP (Measure.dirac ()) 1
          (fun t ↦ (unitBoolRun (B := B₀) rfl α).π t ω) ≤
        C * (1 : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (1 : ℝ) * Real.sqrt ((Real.log ((1 : ℝ) *
          (1 : ℝ) / δ) + Real.log ((qClassSupCoveringMax unitBoolQcal
            ⟨(1 / (1 : ℝ)) / B₀, by positivity⟩).toNat : ℝ)) *
          gecDimension unitBoolMDP (Measure.dirac ()) unitBoolQcal
            (generalFAPolicyClass unitBoolQcal B₀)
            (isEpisodicPolicy_unitBool B₀) 1 (Real.sqrt ((1 : ℝ) / (1 : ℝ))))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, hd_zero, mul_zero, Real.sqrt_zero, hreg ω] at hω
      norm_num at hω
    dsimp only; rw [hempty, measureReal_empty]; linarith

end Counterexample

end GeneralFARegret

end Papers.arxiv_2506_22401
