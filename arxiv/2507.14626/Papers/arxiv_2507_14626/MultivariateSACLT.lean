module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.MultivariateSA
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Multivariate Stochastic Approximation CLT (Duflo Theorem 2.2.12)

Formalizes the critical (`τ = 1 / 2`) and supercritical (`τ > 1 / 2`) multivariate central limit
theorems and the full three-regime Theorem 2.2.12 of Duflo (cited as Theorem 5.4 in Section 4.1 of
Podder–Roy) in `EuclideanSpace ℝ (Fin d)` for arbitrary `d : ℕ`, handling potentially singular
limiting covariance matrices `Γ xStar` and working under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_14626.duflo_sa_clt_of_eq_half`: critical-regime multivariate CLT (`τ = 1/2`)
  with scaling `√(n / log n)` and limit `multivariateGaussian 0 (Γ xStar)`.
* `Papers.arxiv_2507_14626.duflo_sa_clt_of_gt_half`: supercritical-regime multivariate CLT
  (`τ > 1/2`) with scaling `√n` and limit `multivariateGaussian 0 ((2 * τ - 1)⁻¹ • Γ xStar)`.
* `Papers.arxiv_2507_14626.duflo_thm_2_2_12`: full three-regime Duflo Theorem 2.2.12 combining
  `duflo_sa_clt_of_gt_half`, `duflo_sa_clt_of_eq_half`, and `duflo_sa_rate_ae_of_lt_half`.

## Source correspondence

* `Revision_first_draft.tex`:
  - Theorem 2.2.12 of Duflo (`\label{thm:gen_stoch_approx_dist}`, equations
    `\eqref{eq:gen_stoch_approx_dist}`, `\eqref{eq:main_2_1}`, hypotheses `(H1)`–`(H3)`):
    `duflo_sa_clt_of_eq_half`, `duflo_sa_clt_of_gt_half`, `duflo_thm_2_2_12`.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Private Auxiliary Asymptotic and Measure-Theoretic Lemmas -/

section Helpers

private lemma sum_Icc_int_ite_eq_sum_Ico {N₁ n : ℕ} (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc (1 : ℤ) n, (if t ≤ (N₁ : ℤ) then (0 : ℝ) else f (t.toNat - 1)) =
      ∑ i ∈ Finset.Ico N₁ n, f i := by
  rw [show (fun t : ℤ ↦ if t ≤ (N₁ : ℤ) then (0 : ℝ) else f (t.toNat - 1)) =
      fun t ↦ if (N₁ : ℤ) < t then f (t.toNat - 1) else 0 by
        ext t; by_cases h : t ≤ (N₁ : ℤ) <;> simp [h, not_lt_of_ge, lt_of_not_ge],
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ ↦ t.toNat - 1)
    (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at ht₁ ht₂; omega)
    (fun i hi ↦ ⟨(i : ℤ) + 1, by
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma continuous_finset_sum_matrix {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_quadForm_matrix {d : ℕ} (x : Fin d → ℝ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ x ⬝ᵥ M.mulVec x) := by
  simp_rw [dotProduct, Matrix.mulVec, dotProduct]
  exact continuous_finset_sum_matrix Finset.univ fun i _ ↦ continuous_const.mul
    (continuous_finset_sum_matrix Finset.univ fun j _ ↦
      (continuous_id.matrix_elem i j).mul continuous_const)

private lemma tendsto_log_div_log_add_one :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / Real.log ((m : ℝ) + 1)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun m : ℕ ↦ 1 - ((m : ℝ) * Real.log ((m : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
    have hmul : Tendsto (fun m : ℕ ↦ (m : ℝ) * Real.log ((m : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hmul)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    ((eventually_ge_atTop 2).mono fun m hm ↦ ?_) ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog1 : 0 < Real.log ((m : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    have hdiff : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
      rw [← Real.log_div (by positivity) hm_pos.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
      field_simp [hm_pos.ne']; ring
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', one_sub_div hlog1.ne', div_le_iff₀ hlog1]
    exact hdiff.trans_eq (by field_simp [hm_pos.ne', hlog1.ne'])
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog1 : 0 < Real.log ((m : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    exact (div_le_one hlog1).mpr (Real.log_le_log hm_pos (by linarith))

private lemma tendsto_div_add_one_rpow (s : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + 1)) ^ s) atTop (𝓝 1) := by
  have hratio : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.congr fun m ↦ by field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hratio

private lemma stepContractionRatio_bound {N₁ : ℕ} {τ c_lo : ℝ}
    (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (hlo_pos : 0 < c_lo)
    (hβ_lo : ∀ m : ℕ, c_lo * ((m : ℝ) + 1) ^ (-τ) ≤ stepContractionProd N₁ τ m) (i : ℕ) :
    0 ≤ ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i ∧
      ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := by
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hβ_pos := stepContractionProd_pos hN₁τ i
  refine ⟨div_nonneg (by positivity) hβ_pos.le, ?_⟩
  have hinv : (stepContractionProd N₁ τ i)⁻¹ ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ τ :=
    ((inv_le_inv₀ hβ_pos (mul_pos hlo_pos (Real.rpow_pos_of_pos hi1 _))).mpr
      (hβ_lo i)).trans_eq (by rw [mul_inv, ← Real.rpow_neg hi1.le, neg_neg])
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
  rw [← Real.rpow_neg_one ((i : ℝ) + 1), mul_left_comm, ← Real.rpow_add hi1, add_comm (-1) τ,
    ← sub_eq_add_neg]

private lemma tendsto_rpow_mul_stepContractionProd_pred {N₁ : ℕ} {τ c : ℝ}
    (hN₁ : 1 ≤ N₁) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1)
    (hc_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ (m - 1)) atTop (𝓝 c) := by
  have hfac_lim : Tendsto (fun m : ℕ ↦ 1 - τ / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa [sub_zero, div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div _).const_mul τ)
  have hβ_div : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ m) /
      (1 - τ / ((m : ℝ) + 1))) atTop (𝓝 c) := by
    have h0 := hc_lim.div hfac_lim one_ne_zero; rwa [div_one] at h0
  refine hβ_div.congr' ((eventually_ge_atTop (N₁ + 1)).mono fun m hm ↦ ?_)
  have hne : 1 - τ / ((m : ℝ) + 1) ≠ 0 := by
    have hmN : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N₁ ≤ m)
    rw [one_sub_div (by positivity : (m : ℝ) + 1 ≠ 0)]
    exact div_ne_zero (by linarith) (by positivity)
  rw [stepContractionProd_pred_mul (by omega : N₁ ≤ m) hN₁ τ, ← mul_assoc,
    mul_div_cancel_right₀ _ hne]

private lemma duflo_ae_good_tail_compl_tendsto_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → E} {xStar : E} {ε : ℝ} (hε : 0 < ε) (hY_adapt : StronglyAdapted ℱ Y)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Y m ω) atTop (𝓝 xStar)) :
    (∀ j, MeasurableSet {ω | ∀ t, j ≤ t → ‖Y t ω - xStar‖ ≤ ε}) ∧
      Tendsto (fun j ↦ P.real {ω | ∀ t, j ≤ t → ‖Y t ω - xStar‖ ≤ ε}ᶜ) atTop (𝓝 0) := by
  let T : ℕ → Set Ω := fun j ↦ {ω | ∀ t, j ≤ t → ‖Y t ω - xStar‖ ≤ ε}
  have hT_meas : ∀ j, MeasurableSet (T j) := fun j ↦ by
    rw [show T j = ⋂ t : {t : ℕ // j ≤ t}, {ω | ‖Y t.1 ω - xStar‖ ≤ ε} by ext; simp [T]]
    exact MeasurableSet.iInter fun t ↦
      (((hY_adapt t.1).sub stronglyMeasurable_const).norm.mono (ℱ.le t.1)).measurable
        measurableSet_Iic
  have hT_anti : Antitone (fun j ↦ (T j)ᶜ) := fun j₁ j₂ h12 ω hω h2 ↦
    hω fun t ht ↦ h2 t (h12.trans ht)
  have hinter_zero : P (⋂ j, (T j)ᶜ) = 0 := by
    rw [← Set.compl_iUnion]
    exact ae_iff.mp (hAS.mono fun ω hω ↦ by
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hω.eventually (Metric.closedBall_mem_nhds xStar hε))
      exact Set.mem_iUnion.mpr ⟨K, fun t ht ↦ mem_closedBall_iff_norm.mp (hK t ht)⟩)
  have hlim_enn : Tendsto (fun j ↦ P (T j)ᶜ) atTop (𝓝 0) := by
    rw [← hinter_zero]
    exact tendsto_measure_iInter_atTop (fun j ↦ (hT_meas j).compl.nullMeasurableSet) hT_anti
      ⟨0, measure_ne_top P _⟩
  exact ⟨hT_meas, by simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn⟩

private lemma integrable_indicator_sq_norm_of_le_one {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → E} (hY : StronglyAdapted ℱ Y) (xStar : E) {S : Set Ω} {m : ℕ}
    (hS : MeasurableSet S) (hbnd : ∀ ω ∈ S, ‖Y m ω - xStar‖ ≤ 1) :
    Integrable (S.indicator (fun ω ↦ ‖Y m ω - xStar‖ ^ 2)) P := by
  have hmem : MemLp (S.indicator (fun ω ↦ Y m ω - xStar)) 2 P :=
    MemLp.of_bound
      (((((hY m).sub stronglyMeasurable_const).mono (ℱ.le m)).indicator hS).aestronglyMeasurable)
      1 (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω, hbnd])
  have heq : S.indicator (fun ω ↦ ‖Y m ω - xStar‖ ^ 2) =
      fun ω ↦ ‖S.indicator (fun ω' ↦ Y m ω' - xStar) ω‖ ^ 2 := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  rw [heq]; exact hmem.integrable_norm_pow two_ne_zero

end Helpers

/-! ### Directional Martingale Lindeberg Engine and Remainder Estimate -/

section MultivariateCLTEngine

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {d : ℕ} {𝒢 : Filtration ℕ mΩ}
  {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {scale scale_target : ℕ → ℝ} {N₁ : ℕ}
  {K_F K_Γ τ a M_F κ c s_lim : ℝ} {v : ℝ≥0}

private lemma condLindeberg_of_cond_moment_sup
    (hN₁ : 1 ≤ N₁) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (ha : 0 < a)
    (hscale_pos : ∀ m, 0 < scale m)
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B) (hF_cont : Continuous F)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hZ_cond_sup : ∀ᵐ ω ∂P, ∃ C_Z : ℝ, ∀ n ≥ 1,
      P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ (2 + a) | 𝒢 n] ω ≤ C_Z)
    (hscale_pa : Tendsto (fun m ↦ (scale m) ^ (-(2 + a)) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ (2 + a)) atTop (𝓝 0))
    (u : EuclideanSpace ℝ (Fin d)) :
    let ℱ := dufloShiftFiltration 𝒢
    let ℱℤ : ℤ → MeasurableSpace Ω := fun t ↦ if t ≤ 0 then ℱ 0 else ℱ t.toNat
    let γβ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i
    let ξ : ℕ → ℤ → Ω → ℝ := fun m t ω ↦
      if t ≤ (N₁ : ℤ) then 0 else (scale m)⁻¹ * γβ (t.toNat - 1) *
        ⟪B (t.toNat - 1 + 2) ω - F (A (t.toNat - 1 + 1) ω), u⟫
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → Tendsto (fun m : ℕ ↦ P.real {ω | δ ≤
      ∑ t ∈ Finset.Icc (1 : ℤ) m, P[fun ω' ↦ (ξ m t ω') ^ 2 *
        Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω' | ℱℤ (t - 1)] ω}) atTop (𝓝 0) := by
  intro ℱ ℱℤ γβ ξ ε hε δ hδ
  have hℱ_le : ∀ t : ℤ, ℱℤ t ≤ mΩ := fun t ↦ by dsimp [ℱℤ]; split_ifs <;> exact ℱ.le _
  have hZ_L2 := duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int
  have hγβ_nn : ∀ i, 0 ≤ γβ i := fun i ↦
    div_nonneg (by positivity) (stepContractionProd_pos hN₁τ i).le
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ B (i + 2) ω - F (A (i + 1) ω)
  let L : ℕ → Ω → ℝ := fun m ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) m,
    P[fun ω' ↦ (ξ m t ω') ^ 2 * Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω' | ℱℤ (t - 1)] ω
  have hL_sm : ∀ m, StronglyMeasurable (L m) := fun m ↦
    Finset.stronglyMeasurable_fun_sum _ fun t _ ↦ stronglyMeasurable_condExp.mono (hℱ_le (t - 1))
  have hterm_le : ∀ m : ℕ, ∀ t : ℤ,
      P[fun ω' ↦ (ξ m t ω') ^ 2 * Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω' | ℱℤ (t - 1)] ≤ᵐ[P]
        fun ω ↦ if t ≤ (N₁ : ℤ) then 0 else
          (ε ^ (-a) * ‖u‖ ^ (2 + a) * (scale m) ^ (-(2 + a)) * (γβ (t.toNat - 1)) ^ (2 + a)) *
            P[fun ω' ↦ ‖Z (t.toNat - 1) ω'‖ ^ (2 + a) | 𝒢 (t.toNat - 1 + 1)] ω := fun m t ↦ by
    by_cases htn : t ≤ (N₁ : ℤ)
    · have h0 : (fun ω' ↦ (ξ m t ω') ^ 2 * Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω') = 0 := by
        ext ω'; simp [ξ, htn]
      rw [h0, condExp_zero]; exact ae_of_all _ fun _ ↦ by simp [htn]
    · set i : ℕ := t.toNat - 1
      have hγi : 0 ≤ γβ i := hγβ_nn i
      have hsm : 0 < scale m := hscale_pos m
      have hℱt : ℱℤ (t - 1) = 𝒢 (i + 1) := by
        dsimp only [ℱℤ, ℱ]
        simp only [show ¬(t - 1 ≤ 0) by omega, ↓reduceIte, dufloShiftFiltration_apply]
        congr 1; omega
      let c_mt : ℝ := ε ^ (-a) * ‖u‖ ^ (2 + a) * (scale m) ^ (-(2 + a)) * (γβ i) ^ (2 + a)
      have hc_nn : 0 ≤ c_mt := by positivity
      have hξ_mem : MemLp (ξ m t) 2 P := by
        have h1 : MemLp (fun ω ↦ ⟪Z i ω, u⟫) 2 P :=
          (hZ_L2 (i + 1) (by omega)).of_le_mul
            ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
              (hZ_L2 (i + 1) (by omega)).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ u)
        simpa only [ξ, htn, ite_false] using h1.const_mul ((scale m)⁻¹ * γβ i)
      have hξ_sm : StronglyMeasurable (ξ m t) := by
        have hZ_sm : StronglyMeasurable (Z i) := ((hB_adapt (i + 2)).mono (𝒢.le (i + 2))).sub
          (hF_cont.comp_stronglyMeasurable ((hA_adapt (i + 1)).mono (𝒢.le (i + 1))))
        have hsm' := ((continuous_id.inner (continuous_const (y := u))).comp_stronglyMeasurable
          hZ_sm).const_mul ((scale m)⁻¹ * γβ i)
        simpa only [ξ, htn, ite_false, id_eq, Function.comp_def, Z, i] using hsm'
      have hs_meas : MeasurableSet {ω'' | ε < |ξ m t ω''|} :=
        (continuous_abs.comp_stronglyMeasurable hξ_sm).measurable measurableSet_Ioi
      have hlhs_int : Integrable (fun ω' ↦ (ξ m t ω') ^ 2 *
          Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω') P :=
        (hξ_mem.integrable_sq).mono'
          ((hξ_sm.pow 2).mul (stronglyMeasurable_const.indicator hs_meas)).aestronglyMeasurable
          (ae_of_all _ fun ω' ↦ by
            by_cases hω' : ω' ∈ {ω'' | ε < |ξ m t ω''|} <;>
              simp [hω', Real.norm_of_nonneg (sq_nonneg _), sq_nonneg])
      have hpt : ∀ ω', (ξ m t ω') ^ 2 * Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω' ≤
          c_mt * ‖Z i ω'‖ ^ (2 + a) := fun ω' ↦ by
        by_cases hω' : ε < |ξ m t ω'|
        · simp only [Set.indicator_of_mem (show ω' ∈ {ω'' | ε < |ξ m t ω''|} from hω'),
            Pi.one_apply, mul_one]
          have hξ_pos : 0 < |ξ m t ω'| := hε.trans hω'
          have hpow1 : (ξ m t ω') ^ 2 ≤ ε ^ (-a) * |ξ m t ω'| ^ (2 + a) := by
            have h1 : ε ^ a ≤ |ξ m t ω'| ^ a := Real.rpow_le_rpow hε.le hω'.le ha.le
            have h2 : (ξ m t ω') ^ 2 = ε ^ (-a) * ε ^ a * |ξ m t ω'| ^ (2 : ℝ) := by
              rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
            calc (ξ m t ω') ^ 2 = ε ^ (-a) * ε ^ a * |ξ m t ω'| ^ (2 : ℝ) := h2
              _ ≤ ε ^ (-a) * |ξ m t ω'| ^ a * |ξ m t ω'| ^ (2 : ℝ) := by gcongr
              _ = ε ^ (-a) * (|ξ m t ω'| ^ (2 : ℝ) * |ξ m t ω'| ^ a) := by ring
              _ = ε ^ (-a) * |ξ m t ω'| ^ (2 + a) := by rw [← Real.rpow_add hξ_pos]
          have habs_le : |ξ m t ω'| ≤ ((scale m)⁻¹ * γβ i * ‖u‖) * ‖Z i ω'‖ := by
            have hξ_eq : |ξ m t ω'| = (scale m)⁻¹ * γβ i * |⟪Z i ω', u⟫| := by
              simp only [ξ, htn, ite_false, abs_mul, abs_of_pos (inv_pos.mpr hsm),
                abs_of_nonneg (hγβ_nn _)]; rfl
            rw [hξ_eq]
            exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (Z i ω') u)
              (by positivity)).trans_eq (by ring)
          have hpow2 : |ξ m t ω'| ^ (2 + a) ≤
              (‖u‖ ^ (2 + a) * (scale m) ^ (-(2 + a)) * (γβ i) ^ (2 + a)) *
                ‖Z i ω'‖ ^ (2 + a) := by
            refine (Real.rpow_le_rpow (abs_nonneg _) habs_le (by linarith)).trans_eq ?_
            rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              Real.mul_rpow (by positivity) (norm_nonneg u),
              Real.mul_rpow (by positivity) hγi,
              Real.inv_rpow hsm.le, ← Real.rpow_neg hsm.le]; ring
          exact hpow1.trans ((mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hε.le _)).trans_eq
            (by dsimp only [c_mt]; ring))
        · simp only [Set.indicator_of_notMem (show ω' ∉ {ω'' | ε < |ξ m t ω''|} from hω'),
            mul_zero]
          exact mul_nonneg hc_nn (Real.rpow_nonneg (norm_nonneg _) _)
      rw [hℱt]
      filter_upwards [condExp_mono hlhs_int ((hZ_int (i + 1) (by omega)).smul c_mt)
          (ae_of_all _ hpt) (m := 𝒢 (i + 1)),
        condExp_smul (μ := P) c_mt (fun ω' ↦ ‖Z i ω'‖ ^ (2 + a)) (𝒢 (i + 1))] with ω h1 h2
      simp only [htn, ite_false, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      exact h1.trans_eq h2
  have hterm_nn : ∀ m : ℕ, ∀ t : ℤ,
      0 ≤ᵐ[P] P[fun ω' ↦ (ξ m t ω') ^ 2 * Set.indicator {ω'' | ε < |ξ m t ω''|} 1 ω' |
        ℱℤ (t - 1)] := fun _ _ ↦ condExp_nonneg (ae_of_all _ fun _ ↦
    mul_nonneg (sq_nonneg _) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one))
  have hL_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ L m ω) atTop (𝓝 0) := by
    filter_upwards [hZ_cond_sup,
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hterm_le m),
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hterm_nn m)] with ω ⟨C_Z, hCZ⟩ hle hnn
    let C₀ : ℝ := max C_Z 0
    have hC₀_nn : 0 ≤ C₀ := le_max_right C_Z 0
    refine squeeze_zero (fun m ↦ Finset.sum_nonneg fun t _ ↦ hnn m t) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hscale_pa.const_mul (ε ^ (-a) * ‖u‖ ^ (2 + a) * C₀))
    have h1 : L m ω ≤ ∑ t ∈ Finset.Icc (1 : ℤ) m, if t ≤ (N₁ : ℤ) then 0 else
        (ε ^ (-a) * ‖u‖ ^ (2 + a) * C₀ * (scale m) ^ (-(2 + a))) * (γβ (t.toNat - 1)) ^ (2 + a) :=
      Finset.sum_le_sum fun t _ ↦ (hle m t).trans (by
        split_ifs with htn
        · exact le_rfl
        · have hγt : 0 ≤ γβ (t.toNat - 1) := hγβ_nn _
          have hsm : 0 < scale m := hscale_pos m
          have hbound : P[fun ω' ↦ ‖Z (t.toNat - 1) ω'‖ ^ (2 + a) |
              𝒢 (t.toNat - 1 + 1)] ω ≤ C₀ :=
            (hCZ (t.toNat - 1 + 1) (by omega)).trans (le_max_left C_Z 0)
          exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring))
    refine h1.trans_eq ?_
    rw [sum_Icc_int_ite_eq_sum_Ico (fun i ↦
        (ε ^ (-a) * ‖u‖ ^ (2 + a) * C₀ * (scale m) ^ (-(2 + a))) * (γβ i) ^ (2 + a)),
      ← Finset.mul_sum]
    by_cases hm0 : m = 0
    · subst hm0; simp [Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ 0)]
    · rw [show Finset.Ico N₁ m = Finset.Icc N₁ (m - 1) from by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]; ring
  have hm_real : Tendsto (fun m ↦ P.real {ω | δ ≤ |L m ω - 0|}) atTop (𝓝 0) := by
    have hm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_of_tendsto_ae (fun m ↦ (hL_sm m).aestronglyMeasurable) hL_ae) δ hδ
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_) hm_real
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢; exact hω.trans (le_abs_self _)

private lemma clt_martingale_part_vec
    (hN₁ : 1 ≤ N₁) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (ha : 0 < a) (hscale_pos : ∀ m, 0 < scale m)
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B) (hF_cont : Continuous F)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hΓ_cont : ContinuousAt Γ xStar)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hZ_cond_sup : ∀ᵐ ω ∂P, ∃ C_Z : ℝ, ∀ n ≥ 1,
      P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ (2 + a) | 𝒢 n] ω ≤ C_Z)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar))
    (hw_top : Tendsto (fun m ↦ ∑ i ∈ Finset.Icc N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop atTop)
    (hscale2 : Tendsto (fun m ↦ (scale m) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 s_lim))
    (hscale_pa : Tendsto (fun m ↦ (scale m) ^ (-(2 + a)) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ (2 + a)) atTop (𝓝 0))
    (u : EuclideanSpace ℝ (Fin d))
    (hv : (v : ℝ) = s_lim * ((WithLp.ofLp u) ⬝ᵥ (Γ xStar).mulVec (WithLp.ofLp u)))
    {Z_u : Ω' → ℝ} (hZu : HasLaw Z_u (gaussianReal 0 v) P') :
    TendstoInDistribution (fun m ω ↦ (scale m)⁻¹ * ∑ i ∈ Finset.Ico N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
        ⟪B (i + 2) ω - F (A (i + 1) ω), u⟫) atTop Z_u (fun _ ↦ P) P' := by
  let ℱ := dufloShiftFiltration 𝒢
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω ↦ B (i + 2) ω - F (A (i + 1) ω)
  have hZ_L2 := duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int
  have hZ_mda := duflo_noise_isMartingaleDifference hA_adapt hB_adapt hF_cont hcond_mean ha hZ_int
  let ℱℤ : ℤ → MeasurableSpace Ω := fun t ↦ if t ≤ 0 then ℱ 0 else ℱ t.toNat
  have hℱ_mono : Monotone ℱℤ := fun s t hst ↦ by
    dsimp [ℱℤ]
    split_ifs with hs ht ht <;> [exact le_rfl; exact ℱ.mono (Nat.zero_le _); omega;
      exact ℱ.mono (by omega)]
  have hℱ_le : ∀ t : ℤ, ℱℤ t ≤ mΩ := fun t ↦ by dsimp [ℱℤ]; split_ifs <;> exact ℱ.le _
  let γβ : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i
  let ξ : ℕ → ℤ → Ω → ℝ := fun m t ω ↦
    if t ≤ (N₁ : ℤ) then 0 else (scale m)⁻¹ * γβ (t.toNat - 1) * ⟪Z (t.toNat - 1) ω, u⟫
  have hξ_meas : ∀ m : ℕ, ∀ t : ℤ, 1 ≤ t → t ≤ m → StronglyMeasurable[ℱℤ t] (ξ m t) :=
    fun m t ht _ ↦ by
      dsimp [ξ]; split_ifs with htn
      · exact stronglyMeasurable_const
      · rw [show ℱℤ t = ℱ (t.toNat - 1 + 1) from by
          dsimp [ℱℤ]; simp only [show ¬(t ≤ 0) by omega, ↓reduceIte]; congr 1; omega]
        exact ((continuous_id.inner continuous_const).comp_stronglyMeasurable
          (hZ_mda.stronglyMeasurable_succ (t.toNat - 1))).const_mul _
  have hξ_mem : ∀ m : ℕ, ∀ t : ℤ, 1 ≤ t → t ≤ m → MemLp (ξ m t) 2 P := fun m t _ _ ↦ by
    dsimp [ξ]; split_ifs with htn
    · exact memLp_const 0
    · exact ((hZ_L2 (t.toNat - 1 + 1) (by omega)).of_le_mul
        ((continuous_id.inner continuous_const).comp_aestronglyMeasurable
          (hZ_L2 (t.toNat - 1 + 1) (by omega)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ u)).const_mul _
  have hξ_cond : ∀ m : ℕ, ∀ t : ℤ, 1 ≤ t → t ≤ m → P[ξ m t | ℱℤ (t - 1)] =ᵐ[P] 0 :=
    fun m t _ _ ↦ by
      dsimp [ξ]; split_ifs with htn
      · exact .of_forall fun ω ↦ by simp
      · rw [show ℱℤ (t - 1) = ℱ (t.toNat - 1) from by
          dsimp [ℱℤ]; simp only [show ¬(t - 1 ≤ 0) by omega, ↓reduceIte]; congr 1; omega]
        have hinner0 : P[fun ω ↦ ⟪Z (t.toNat - 1) ω, u⟫ | ℱ (t.toNat - 1)] =ᵐ[P] 0 := by
          simpa only [real_inner_comm] using hZ_mda.condExp_inner_left_ae_eq_zero (X := fun _ ↦ u)
            stronglyMeasurable_const (memLp_const u) (hZ_L2 (t.toNat - 1 + 1) (by omega))
        refine (condExp_smul (μ := P) ((scale m)⁻¹ * γβ (t.toNat - 1))
          (fun ω ↦ ⟪Z (t.toNat - 1) ω, u⟫) (ℱ (t.toNat - 1))).trans ?_
        filter_upwards [hinner0] with ω hω; simp [Pi.smul_apply, smul_eq_mul, hω]
  let V : ℕ → Ω → ℝ := fun m ω ↦ (scale m) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (m - 1),
    γβ i ^ 2 * P[fun ω' ↦ ⟪Z i ω', u⟫ ^ 2 | ℱ i] ω
  have hV_ae : ∀ m : ℕ, (fun ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) m,
      P[fun ω' ↦ ξ m t ω' ^ 2 | ℱℤ (t - 1)] ω) =ᵐ[P] V m := fun m ↦ by
    have hall : ∀ t : ℤ, P[fun ω' ↦ ξ m t ω' ^ 2 | ℱℤ (t - 1)] =ᵐ[P] fun ω ↦
        if t ≤ (N₁ : ℤ) then 0 else ((scale m)⁻¹) ^ 2 * (γβ (t.toNat - 1) ^ 2 *
          P[fun ω' ↦ ⟪Z (t.toNat - 1) ω', u⟫ ^ 2 | ℱ (t.toNat - 1)] ω) := fun t ↦ by
      by_cases htn : t ≤ (N₁ : ℤ)
      · have hzero : (fun ω' ↦ ξ m t ω' ^ 2) = 0 := by ext ω'; simp [ξ, htn]
        rw [hzero, condExp_zero]; simp only [htn, ite_true]; rfl
      · have heq : ℱℤ (t - 1) = ℱ (t.toNat - 1) := by
          dsimp [ℱℤ]; simp only [show ¬(t - 1 ≤ 0) by omega, ↓reduceIte]; congr 1; omega
        have hsq : (fun ω' ↦ ξ m t ω' ^ 2) = ((scale m)⁻¹ * γβ (t.toNat - 1)) ^ 2 •
            fun ω' ↦ ⟪Z (t.toNat - 1) ω', u⟫ ^ 2 := by
          ext ω'; simp only [ξ, htn, ite_false, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq, hsq]
        filter_upwards [condExp_smul (μ := P) (((scale m)⁻¹ * γβ (t.toNat - 1)) ^ 2)
          (fun ω' ↦ ⟪Z (t.toNat - 1) ω', u⟫ ^ 2) (ℱ (t.toNat - 1))] with ω hω
        simp only [htn, ite_false, Pi.smul_apply, smul_eq_mul] at hω ⊢; rw [hω, mul_pow]; ring
    filter_upwards [ae_all_iff.mpr hall] with ω hω
    have hsum1 : ∑ t ∈ Finset.Icc (1 : ℤ) m, P[fun ω' ↦ ξ m t ω' ^ 2 | ℱℤ (t - 1)] ω =
        ∑ t ∈ Finset.Icc (1 : ℤ) m, if t ≤ (N₁ : ℤ) then 0 else ((scale m)⁻¹) ^ 2 *
          (γβ (t.toNat - 1) ^ 2 * P[fun ω' ↦ ⟪Z (t.toNat - 1) ω', u⟫ ^ 2 |
            ℱ (t.toNat - 1)] ω) := Finset.sum_congr rfl fun t _ ↦ hω t
    rw [hsum1, sum_Icc_int_ite_eq_sum_Ico (fun i ↦ ((scale m)⁻¹) ^ 2 *
        (γβ i ^ 2 * P[fun ω' ↦ ⟪Z i ω', u⟫ ^ 2 | ℱ i] ω)), ← Finset.mul_sum]
    have hsc2 : ((scale m)⁻¹) ^ 2 = (scale m) ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (hscale_pos m).le]; norm_num
    rw [hsc2]; dsimp [V]
    by_cases hm0 : m = 0
    · subst hm0; simp [Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ 0)]
    · rw [show Finset.Ico N₁ m = Finset.Icc N₁ (m - 1) from by
        ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  have hcov_all : ∀ᵐ ω ∂P, ∀ i : ℕ, P[fun ω' ↦ ⟪Z i ω', u⟫ ^ 2 | ℱ i] ω =
      (WithLp.ofLp u) ⬝ᵥ (Γ (A (i + 1) ω)).mulVec (WithLp.ofLp u) :=
    ae_all_iff.mpr fun i ↦ by
      have h1 := duflo_noise_condExp_inner_sq hA_adapt hB_adapt hF_cont hcond_cov ha hZ_int u
        (n := i + 1) (by omega)
      rwa [← dufloShiftFiltration_apply 𝒢 i] at h1
  have hV_lim_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ V m ω) atTop (𝓝 (v : ℝ)) := by
    filter_upwards [hAS, hcov_all] with ω hAω hcovω
    have ha_lim : Tendsto (fun i ↦ P[fun ω' ↦ ⟪Z i ω', u⟫ ^ 2 | ℱ i] ω)
        atTop (𝓝 ((WithLp.ofLp u) ⬝ᵥ (Γ xStar).mulVec (WithLp.ofLp u))) :=
      ((continuous_quadForm_matrix (WithLp.ofLp u)).continuousAt.tendsto.comp
        (hΓ_cont.tendsto.comp (hAω.comp (tendsto_add_atTop_nat 1)))).congr fun i ↦ (hcovω i).symm
    have hces := (duflo_lem_2_2_13 (fun _ _ ↦ sq_nonneg _) hw_top ha_lim).comp
      (tendsto_sub_atTop_nat 1)
    have hW_pos := (hw_top.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_gt_atTop 0)
    have hprod := hscale2.mul hces; rw [← hv] at hprod
    refine hprod.congr' (hW_pos.mono fun m hWm ↦ ?_)
    dsimp only [Function.comp_def, V, γβ] at hWm ⊢; rw [mul_assoc, mul_div_cancel₀ _ hWm.ne']
  have hV_sm : ∀ m, StronglyMeasurable (V m) := fun m ↦
    StronglyMeasurable.const_mul (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      StronglyMeasurable.const_mul (stronglyMeasurable_condExp.mono (ℱ.le i)) _) _
  have hV_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦ P.real {ω | ε ≤
      |(∑ t ∈ Finset.Icc (1 : ℤ) m, P[fun ω' ↦ ξ m t ω' ^ 2 | ℱℤ (t - 1)] ω) - (v : ℝ)|})
      atTop (𝓝 0) := fun ε hε ↦ by
    have hm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_of_tendsto_ae (fun m ↦ (hV_sm m).aestronglyMeasurable) hV_lim_ae) ε hε
    have hm_real : Tendsto (fun m ↦ P.real {ω | ε ≤ |V m ω - (v : ℝ)|}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    refine hm_real.congr fun m ↦ measureReal_congr ((hV_ae m).mono fun ω hω ↦ ?_)
    change ∑ t ∈ Finset.Icc (1 : ℤ) m, P[fun ω' ↦ ξ m t ω' ^ 2 | ℱℤ (t - 1)] ω = V m ω at hω
    simp only [Set.mem_ofPred_eq]; rw [hω]
  have hL := condLindeberg_of_cond_moment_sup hN₁ hN₁τ ha hscale_pos hA_adapt hB_adapt hF_cont
    hZ_int hZ_cond_sup hscale_pa u
  have hclt := tendstoInDistribution_sum_Icc_of_condLindeberg hℱ_mono hℱ_le hξ_meas hξ_mem hξ_cond
    hV_prob hL hZu
  have hsum_eq : (fun (m : ℕ) ω ↦ ∑ t ∈ Finset.Icc (1 : ℤ) m, ξ m t ω) =
      fun m ω ↦ (scale m)⁻¹ * ∑ i ∈ Finset.Ico N₁ m, γβ i * ⟪Z i ω, u⟫ := by
    ext m ω
    rw [show (fun t ↦ ξ m t ω) = fun t ↦ if t ≤ (N₁ : ℤ) then 0 else
        (fun i ↦ (scale m)⁻¹ * (γβ i * ⟪Z i ω, u⟫)) (t.toNat - 1) from
      funext fun t ↦ by dsimp [ξ]; split_ifs <;> [rfl; ring],
      sum_Icc_int_ite_eq_sum_Ico (fun i ↦ (scale m)⁻¹ * (γβ i * ⟪Z i ω, u⟫)), Finset.mul_sum]
  exact hsum_eq ▸ hclt

private lemma duflo_remainder_tendstoInMeasure_zero
    (hτ : 0 < τ) (hM_F : 0 ≤ M_F) (hκ : 0 < κ) (hκτ : κ < τ) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1)
    (hscale_pos : ∀ m, 0 < scale m) (hscale_top : Tendsto scale atTop atTop)
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_cont : Continuous F) (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (hF_quad : ∀ y ∈ Metric.closedBall xStar 1, ‖F y + τ • (y - xStar)‖ ≤ M_F * ‖y - xStar‖ ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar))
    (hpow_lim1 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ *
      ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0))
    (hpow_lim2 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ * ∑ i ∈ Finset.Icc j m,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P.real {ω | ε ≤ |(scale m)⁻¹ *
      (⟪A (N₁ + 1) ω - xStar, u⟫ + ∑ i ∈ Finset.Ico N₁ m,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          ⟪F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar), u⟫)|}) atTop (𝓝 0) := by
  intro ε₀ hε₀; rw [Metric.tendsto_nhds]; intro η hη
  let ℱ := dufloShiftFiltration 𝒢
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ A (m + 1) ω
  have hY_adapt : StronglyAdapted ℱ Y := fun m ↦ by
    rw [dufloShiftFiltration_apply]; exact hA_adapt (m + 1)
  have hAS_Y : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Y m ω) atTop (𝓝 xStar) :=
    hAS.mono fun _ hω ↦ hω.comp (tendsto_add_atTop_nat 1)
  let δ_loc : ℝ := min 1 ((τ - κ) / (M_F + 1))
  have hδ_pos : 0 < δ_loc := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hδ1 : δ_loc ≤ 1 := min_le_left _ _
  obtain ⟨hT_meas, hT_compl⟩ := duflo_ae_good_tail_compl_tendsto_zero hδ_pos hY_adapt hAS_Y
  let T : ℕ → Set Ω := fun j ↦ {ω | ∀ t, j ≤ t → ‖Y t ω - xStar‖ ≤ δ_loc}
  let J₀ : ℕ := max N₁ (Nat.floor (4 * κ) + 1)
  obtain ⟨K, hK⟩ :=
    eventually_atTop.mp (hT_compl.eventually (gt_mem_nhds (by positivity : 0 < η / 3)))
  let j : ℕ := max J₀ K
  have hjJ : J₀ ≤ j := le_max_left J₀ K
  have hN₁j : N₁ ≤ j := (le_max_left N₁ _).trans hjJ
  have hj_compl : P.real (T j)ᶜ < η / 3 := hK j (le_max_right J₀ K)
  have h4κ : 4 * κ < (j : ℝ) + 1 := by
    have hjfl : ((Nat.floor (4 * κ) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (le_max_right N₁ (Nat.floor (4 * κ) + 1)).trans hjJ
    push_cast at hjfl; linarith [Nat.lt_floor_add_one (4 * κ)]
  obtain ⟨C_u, hCu_nn, hu_bnd⟩ := duflo_stoppedSqNormIntegral_closed_bound hAB_rec hA_adapt
    hB_adapt hcond_mean hcond_cov hF_cont hK_F hF_bdd hK_Γ hΓ_bdd hZ_L2
    hM_F hκ hκτ h4κ hF_quad
  change ∀ i ≥ j, ∫ ω, (duflo_goodTailPrefix Y xStar δ_loc j i).indicator
      (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P ≤ C_u * ((i : ℝ) + 1) ^ (-2 * κ) +
      C_u * ((i : ℝ) + 1) ^ (-2 * κ) * ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)
    at hu_bnd
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ := stepContractionProd_two_sided_bound hτ hN₁τ
  let S_init : Ω → ℝ := fun ω ↦ |⟪A (N₁ + 1) ω - xStar, u⟫| + ∑ i ∈ Finset.Ico N₁ j,
    |(((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
      ⟪F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar), u⟫|
  have hS_init_sm : StronglyMeasurable S_init := by
    have hA_sm : ∀ k, StronglyMeasurable (A k) := fun k ↦ (hA_adapt k).mono (𝒢.le k)
    exact (continuous_abs.comp_stronglyMeasurable
      ((continuous_id.inner continuous_const).comp_stronglyMeasurable
        ((hA_sm (N₁ + 1)).sub stronglyMeasurable_const))).add
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ continuous_abs.comp_stronglyMeasurable
        (((continuous_id.inner continuous_const).comp_stronglyMeasurable
          ((hF_cont.comp_stronglyMeasurable (hA_sm (i + 1))).add
            (((hA_sm (i + 1)).sub stronglyMeasurable_const).const_smul τ))).const_mul _))
  have hS_init_prob : Tendsto (fun m ↦ P.real {ω | ε₀ / 2 ≤ (scale m)⁻¹ * S_init ω})
      atTop (𝓝 0) := by
    have hae0 : ∀ᵐ ω ∂P, Tendsto (fun m ↦ (scale m)⁻¹ * S_init ω) atTop (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        simpa only [Function.comp_def, zero_mul] using
          (tendsto_inv_atTop_zero.comp hscale_top).mul_const (S_init ω)
    have hm := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_of_tendsto_ae (fun m ↦ (hS_init_sm.const_mul _).aestronglyMeasurable) hae0)
      (ε₀ / 2) (half_pos hε₀)
    have hm_real : Tendsto (fun m ↦ P.real {ω | ε₀ / 2 ≤ |(scale m)⁻¹ * S_init ω - 0|})
        atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    refine hm_real.congr fun m ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero]
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hscale_pos m).le)
        (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))]
  let Z_rem : ℕ → Ω → ℝ := fun m ω ↦ ‖u‖ * M_F * c_lo⁻¹ * (scale m)⁻¹ * ∑ i ∈ Finset.Ico j m,
    ((i : ℝ) + 1) ^ (τ - 1) * (T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω
  have hTj_int : ∀ i ≥ j, Integrable ((T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2)) P :=
    fun i hij ↦ integrable_indicator_sq_norm_of_le_one hY_adapt xStar (hT_meas j)
      fun _ hω ↦ (hω i hij).trans hδ1
  have hZ_rem_int : ∀ m, Integrable (Z_rem m) P := fun m ↦
    (integrable_finsetSum _ fun i hi ↦ (hTj_int i (Finset.mem_Ico.mp hi).1).const_mul _).const_mul _
  have hZ_rem_nn : ∀ m ω, 0 ≤ Z_rem m ω := fun m ω ↦
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg u) hM_F)
      (inv_nonneg.mpr hlo_pos.le)) (inv_nonneg.mpr (hscale_pos m).le))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _))
  have hZ_int_tendsto : Tendsto (fun m ↦ ∫ ω, Z_rem m ω ∂P) atTop (𝓝 0) := by
    have hdom := (hpow_lim1 j).add (hpow_lim2 j); rw [add_zero] at hdom
    refine squeeze_zero (fun m ↦ integral_nonneg (hZ_rem_nn m)) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hdom.const_mul (‖u‖ * M_F * c_lo⁻¹ * C_u))
    have hsum_int : ∫ ω, Z_rem m ω ∂P = ‖u‖ * M_F * c_lo⁻¹ * (scale m)⁻¹ * ∑ i ∈ Finset.Ico j m,
        ((i : ℝ) + 1) ^ (τ - 1) *
          ∫ ω, (T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P := by
      dsimp only [Z_rem]
      rw [integral_const_mul, integral_finsetSum _ fun i hi ↦
        (hTj_int i (Finset.mem_Ico.mp hi).1).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    rw [hsum_int]
    have hsum_le : ∑ i ∈ Finset.Ico j m, ((i : ℝ) + 1) ^ (τ - 1) *
          ∫ ω, (T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P ≤
        C_u * (∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
          ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) := by
      have hterm : ∀ i ∈ Finset.Ico j m, ((i : ℝ) + 1) ^ (τ - 1) *
            ∫ ω, (T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P ≤
          C_u * (((i : ℝ) + 1) ^ (τ - 2 * κ - 1) + ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) := fun i hi ↦ by
        have hij := (Finset.mem_Ico.mp hi).1
        have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hEi_int := integrable_indicator_sq_norm_of_le_one (P := P) hY_adapt xStar
          (ℱ.le i _ (duflo_goodTailPrefix_measurable hY_adapt xStar δ_loc j i))
          fun _ hω ↦ ((mem_duflo_goodTailPrefix_iff _ _ _ _ _ _).mp hω i hij le_rfl).trans hδ1
        have hmono := integral_mono (hTj_int i hij) hEi_int
          (Set.indicator_le_indicator_of_subset
            (fun _ hω ↦ (mem_duflo_goodTailPrefix_iff _ _ _ _ _ _).mpr fun t hjt _ ↦ hω t hjt)
            fun _ ↦ sq_nonneg _)
        have hpow_comb : ((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ) =
            ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) := by
          rw [← Real.rpow_add hi1, show τ - 1 + -2 * κ = τ - 2 * κ - 1 by ring]
        calc ((i : ℝ) + 1) ^ (τ - 1) * _
            ≤ ((i : ℝ) + 1) ^ (τ - 1) * ∫ ω, (duflo_goodTailPrefix Y xStar δ_loc j i).indicator
                (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P :=
              mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hi1.le _)
          _ ≤ ((i : ℝ) + 1) ^ (τ - 1) * (C_u * ((i : ℝ) + 1) ^ (-2 * κ) +
                C_u * ((i : ℝ) + 1) ^ (-2 * κ) *
                  ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) :=
              mul_le_mul_of_nonneg_left (hu_bnd i hij) (Real.rpow_nonneg hi1.le _)
          _ = C_u * ((((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ)) +
                (((i : ℝ) + 1) ^ (τ - 1) * ((i : ℝ) + 1) ^ (-2 * κ)) *
                  ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) := by ring
          _ = _ := by rw [hpow_comb]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hs1 : ∑ i ∈ Finset.Ico j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) ≤
          ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
          fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
      have hs2 : ∑ i ∈ Finset.Ico j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
          ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2.le⟩)
          fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
      exact mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hCu_nn
    exact (mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg u) hM_F) (inv_nonneg.mpr hlo_pos.le))
        (inv_nonneg.mpr (hscale_pos m).le))).trans_eq (by ring)
  filter_upwards [eventually_ge_atTop j,
    hS_init_prob.eventually (gt_mem_nhds (by positivity : 0 < η / 3)),
    hZ_int_tendsto.eventually (gt_mem_nhds (by positivity : 0 < (ε₀ / 2) * (η / 3)))]
    with m hm hS_m hZ_m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hZ_meas : P.real {ω | ε₀ / 2 ≤ Z_rem m ω} < η / 3 :=
    lt_of_mul_lt_mul_left ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hZ_rem_nn m))
      (hZ_rem_int m) (ε₀ / 2)).trans_lt hZ_m) (by positivity : (0 : ℝ) ≤ ε₀ / 2)
  have hsub : {ω | ε₀ ≤ |(scale m)⁻¹ * (⟪A (N₁ + 1) ω - xStar, u⟫ + ∑ i ∈ Finset.Ico N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
        ⟪F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar), u⟫)|} ⊆
      (T j)ᶜ ∪ ({ω | ε₀ / 2 ≤ (scale m)⁻¹ * S_init ω} ∪ {ω | ε₀ / 2 ≤ Z_rem m ω}) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not, not_le] at hnot
    obtain ⟨hωT, hS_lt, hZ_lt⟩ := hnot
    let f_rem : ℕ → ℝ := fun i ↦ (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
      ⟪F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar), u⟫
    have hsplit : ∑ i ∈ Finset.Ico N₁ m, f_rem i =
        ∑ i ∈ Finset.Ico N₁ j, f_rem i + ∑ i ∈ Finset.Ico j m, f_rem i :=
      (Finset.sum_Ico_consecutive f_rem hN₁j hm).symm
    have htail_le : ∑ i ∈ Finset.Ico j m, |f_rem i| ≤ ‖u‖ * M_F * c_lo⁻¹ *
        ∑ i ∈ Finset.Ico j m, ((i : ℝ) + 1) ^ (τ - 1) *
          (T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have ⟨hγ_nn, hγ_le⟩ := stepContractionRatio_bound hN₁τ hlo_pos (fun k ↦ (hβ_bnd k).1) i
      have hquad := hF_quad (Y i ω) (by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact (hωT i (Finset.mem_Ico.mp hi).1).trans hδ1)
      have hinner : |⟪F (Y i ω) + τ • (Y i ω - xStar), u⟫| ≤ ‖u‖ * M_F * ‖Y i ω - xStar‖ ^ 2 :=
        ((abs_real_inner_le_norm _ u).trans
          (mul_le_mul_of_nonneg_right hquad (norm_nonneg u))).trans_eq (by ring)
      dsimp only [f_rem]; rw [abs_mul, abs_of_nonneg hγ_nn, Set.indicator_of_mem hωT]
      exact (mul_le_mul hγ_le hinner (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htot : |(scale m)⁻¹ * (⟪A (N₁ + 1) ω - xStar, u⟫ + ∑ i ∈ Finset.Ico N₁ m, f_rem i)| ≤
        (scale m)⁻¹ * S_init ω + Z_rem m ω := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hscale_pos m)), hsplit]
      have htri : |⟪A (N₁ + 1) ω - xStar, u⟫ +
            (∑ i ∈ Finset.Ico N₁ j, f_rem i + ∑ i ∈ Finset.Ico j m, f_rem i)| ≤
          S_init ω + ∑ i ∈ Finset.Ico j m, |f_rem i| := by
        dsimp only [S_init, f_rem]
        linarith [abs_add_le ⟪A (N₁ + 1) ω - xStar, u⟫
            (∑ i ∈ Finset.Ico N₁ j, f_rem i + ∑ i ∈ Finset.Ico j m, f_rem i),
          abs_add_le (∑ i ∈ Finset.Ico N₁ j, f_rem i) (∑ i ∈ Finset.Ico j m, f_rem i),
          Finset.abs_sum_le_sum_abs f_rem (Finset.Ico N₁ j),
          Finset.abs_sum_le_sum_abs f_rem (Finset.Ico j m)]
      have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl htail_le))
        (inv_nonneg.mpr (hscale_pos m).le)
      dsimp only [Z_rem]; linarith
    simp only [Set.mem_ofPred_eq] at hω; linarith
  calc P.real {ω | ε₀ ≤ |(scale m)⁻¹ * (⟪A (N₁ + 1) ω - xStar, u⟫ + ∑ i ∈ Finset.Ico N₁ m,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
          ⟪F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar), u⟫)|}
      ≤ P.real ((T j)ᶜ ∪ ({ω | ε₀ / 2 ≤ (scale m)⁻¹ * S_init ω} ∪
          {ω | ε₀ / 2 ≤ Z_rem m ω})) := measureReal_mono hsub
    _ ≤ P.real (T j)ᶜ + (P.real {ω | ε₀ / 2 ≤ (scale m)⁻¹ * S_init ω} +
          P.real {ω | ε₀ / 2 ≤ Z_rem m ω}) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ < η / 3 + (η / 3 + η / 3) := by linarith
    _ = η := by ring

private lemma duflo_sa_clt_core
    (hN₁ : 1 ≤ N₁) (hτ : 0 < τ) (ha : 0 < a) (hM_F : 0 ≤ M_F) (hκ : 0 < κ) (hκτ : κ < τ)
    (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (hc_pos : 0 < c) (hs_nn : 0 ≤ s_lim)
    (hc_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ m) atTop (𝓝 c))
    (hscale_pos : ∀ m, 0 < scale m) (hscale_top : Tendsto scale atTop atTop)
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_cont : Continuous F) (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hΓ_cont : ContinuousAt Γ xStar)
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hZ_cond_sup : ∀ᵐ ω ∂P, ∃ C_Z : ℝ, ∀ n ≥ 1,
      P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ (2 + a) | 𝒢 n] ω ≤ C_Z)
    (hF_quad : ∀ y ∈ Metric.closedBall xStar 1, ‖F y + τ • (y - xStar)‖ ≤ M_F * ‖y - xStar‖ ^ 2)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar))
    (hΓ_psd : (Γ xStar).PosSemidef)
    (hw_top : Tendsto (fun m ↦ ∑ i ∈ Finset.Icc N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop atTop)
    (hscale2 : Tendsto (fun m ↦ (scale m) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 s_lim))
    (hscale_pa : Tendsto (fun m ↦ (scale m) ^ (-(2 + a)) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ (2 + a)) atTop (𝓝 0))
    (hpow_lim1 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ *
      ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0))
    (hpow_lim2 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ * ∑ i ∈ Finset.Icc j m,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0))
    (htarget_eq : ∀ᶠ m in atTop, (scale m)⁻¹ * (((m : ℝ) + 1) ^ τ / c) = scale_target (m + 1))
    {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (s_lim • Γ xStar)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ scale_target n • (A n ω - xStar))
      atTop Z (fun _ ↦ P) P' := by
  have hS_psd : (s_lim • Γ xStar).PosSemidef := hΓ_psd.smul hs_nn
  have hA_sm : ∀ k, StronglyMeasurable (A k) := fun k ↦ (hA_adapt k).mono (𝒢.le k)
  have hX_meas : ∀ n, AEMeasurable (fun ω ↦ scale_target n • (A n ω - xStar)) P := fun n ↦
    (((hA_sm n).sub (stronglyMeasurable_const (b := xStar))).const_smul
      (scale_target n)).aemeasurable
  rw [tendstoInDistribution_iff_forall_inner hX_meas hZ.aemeasurable]
  intro u
  have hZu : HasLaw (fun ω' ↦ ⟪Z ω', u⟫) (gaussianReal 0
      ⟨u.ofLp ⬝ᵥ (s_lim • Γ xStar).mulVec u.ofLp,
        hS_psd.dotProduct_mulVec_nonneg u.ofLp⟩) P' := by
    simpa only [inner_zero_left] using hasLaw_inner_right_multivariateGaussian hS_psd hZ u
  have hv : (⟨u.ofLp ⬝ᵥ (s_lim • Γ xStar).mulVec u.ofLp,
      hS_psd.dotProduct_mulVec_nonneg u.ofLp⟩ : ℝ≥0) =
      s_lim * ((WithLp.ofLp u) ⬝ᵥ (Γ xStar).mulVec (WithLp.ofLp u)) := by
    change u.ofLp ⬝ᵥ (s_lim • Γ xStar).mulVec u.ofLp = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hZ_L2 := duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int
  have hmart := clt_martingale_part_vec hN₁ hN₁τ ha hscale_pos hA_adapt hB_adapt hF_cont
    hcond_mean hcond_cov hΓ_cont hZ_int hZ_cond_sup hAS hw_top hscale2 hscale_pa u hv hZu
  have hrem := duflo_remainder_tendstoInMeasure_zero hτ hM_F hκ hκτ hN₁τ hscale_pos hscale_top
    hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_cont hK_F hF_bdd hK_Γ hΓ_bdd hZ_L2
    hF_quad hAS hpow_lim1 hpow_lim2 u
  let W_rem : ℕ → Ω → ℝ := fun m ω ↦ (scale m)⁻¹ *
    (⟪A (N₁ + 1) ω - xStar, u⟫ + ∑ i ∈ Finset.Ico N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) *
        ⟪F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar), u⟫)
  let D : ℕ → Ω → ℝ := fun m _ ↦ c / (((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ (m - 1))
  have hW_meas : ∀ m, AEMeasurable (W_rem m) P := fun m ↦
    ((((continuous_id.inner continuous_const).comp_stronglyMeasurable
      ((hA_sm (N₁ + 1)).sub stronglyMeasurable_const)).add
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        ((continuous_id.inner continuous_const).comp_stronglyMeasurable
          ((hF_cont.comp_stronglyMeasurable (hA_sm (i + 1))).add
            (((hA_sm (i + 1)).sub stronglyMeasurable_const).const_smul τ))).const_mul _)).const_mul
      _).aemeasurable
  have hD_lim : Tendsto (fun m : ℕ ↦ c / (((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ (m - 1)))
      atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := c)).div
      (tendsto_rpow_mul_stepContractionProd_pred hN₁ hN₁τ hc_lim) hc_pos.ne'
    rwa [div_self hc_pos.ne'] at hdiv
  have hD_prob : ∀ ε > 0, Tendsto (fun m ↦ P.real {ω | ε ≤ |D m ω - 1|}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr' ((hD_lim.eventually (Metric.ball_mem_nhds 1 hε)).mono
      fun m hm ↦ by
        have hemp : {ω : Ω | ε ≤ |D m ω - 1|} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          exact Real.dist_eq (D m ω) 1 ▸ hm
        dsimp only; rw [hemp, measureReal_empty])
  have hslut := (hmart.add_of_tendstoInMeasure_zero hW_meas
    (by simpa only [Real.norm_eq_abs] using hrem)).div_of_tendsto_measure_abs_sub_ge (s := D)
    one_ne_zero (fun _ ↦ aemeasurable_const) hD_prob
  rw [show (fun ω' ↦ ⟪Z ω', u⟫ / (1 : ℝ)) = fun ω' ↦ ⟪Z ω', u⟫ from funext fun _ ↦ div_one _]
    at hslut
  have hshift : TendstoInDistribution
      (fun (m : ℕ) ω ↦ scale_target (m + 1) * ⟪A (m + 1) ω - xStar, u⟫)
      atTop (fun ω' ↦ ⟪Z ω', u⟫) (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hslut (fun m ↦
      (((continuous_id.inner continuous_const).comp_stronglyMeasurable
        ((hA_sm (m + 1)).sub stronglyMeasurable_const)).const_mul _).aemeasurable) fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' ((htarget_eq.and (eventually_ge_atTop N₁)).mono
      fun m ⟨htm, hm⟩ ↦ ?_)
    have hβ_ne : stepContractionProd N₁ τ (m - 1) ≠ 0 :=
      (stepContractionProd_pos hN₁τ (m - 1)).ne'
    have hmτ_ne : ((m : ℝ) + 1) ^ τ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) τ).ne'
    have hemp : {ω : Ω | ε ≤ dist (scale_target (m + 1) * ⟪A (m + 1) ω - xStar, u⟫)
        (((scale m)⁻¹ * ∑ i ∈ Finset.Ico N₁ m, (((i : ℝ) + 1)⁻¹ /
          stepContractionProd N₁ τ i) * ⟪B (i + 2) ω - F (A (i + 1) ω), u⟫ + W_rem m ω) /
          D m ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hid : ((scale m)⁻¹ * ∑ i ∈ Finset.Ico N₁ m, (((i : ℝ) + 1)⁻¹ /
            stepContractionProd N₁ τ i) * ⟪B (i + 2) ω - F (A (i + 1) ω), u⟫ + W_rem m ω) /
          D m ω = scale_target (m + 1) * ⟪A (m + 1) ω - xStar, u⟫ := by
        dsimp only [W_rem, D]
        have hit := congrArg (fun x ↦ ⟪x, u⟫)
          (duflo_sa_iterated_eq (F := F) hAB_rec xStar τ hN₁ hN₁τ hm ω)
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, sum_inner, sum_inner] at hit
        simp_rw [real_inner_smul_left] at hit
        rw [hit, ← htm]; field_simp [hβ_ne, hmτ_ne, hc_pos.ne']; ring
      rw [hid, dist_self]; exact not_le_of_gt hε
    change 0 = P.real {ω : Ω | ε ≤ dist (scale_target (m + 1) * ⟪A (m + 1) ω - xStar, u⟫)
      (((scale m)⁻¹ * ∑ i ∈ Finset.Ico N₁ m, (((i : ℝ) + 1)⁻¹ /
        stepContractionProd N₁ τ i) * ⟪B (i + 2) ω - F (A (i + 1) ω), u⟫ + W_rem m ω) /
        D m ω)}
    rw [hemp, measureReal_empty]
  have hshift' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ scale_target (n - 1 + 1) * ⟪A (n - 1 + 1) ω - xStar, u⟫)
      atTop (fun ω' ↦ ⟪Z ω', u⟫) (fun _ ↦ P) P' :=
    ⟨fun n ↦ hshift.forall_aemeasurable (n - 1), hshift.aemeasurable_limit,
      hshift.tendsto.comp (tendsto_sub_atTop_nat 1)⟩
  have hdir : TendstoInDistribution (fun (n : ℕ) ω ↦ scale_target n * ⟪A n ω - xStar, u⟫)
      atTop (fun ω' ↦ ⟪Z ω', u⟫) (fun _ ↦ P) P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hshift'
      (fun n ↦ (((continuous_id.inner continuous_const).comp_stronglyMeasurable
        ((hA_sm n).sub stronglyMeasurable_const)).const_mul _).aemeasurable) fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hemp : {ω : Ω | ε ≤ dist (scale_target n * ⟪A n ω - xStar, u⟫)
        (scale_target (n - 1 + 1) * ⟪A (n - 1 + 1) ω - xStar, u⟫)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [Nat.sub_add_cancel hn, dist_self]; exact not_le_of_gt hε
    change 0 = P.real {ω : Ω | ε ≤ dist (scale_target n * ⟪A n ω - xStar, u⟫)
      (scale_target (n - 1 + 1) * ⟪A (n - 1 + 1) ω - xStar, u⟫)}
    rw [hemp, measureReal_empty]
  simpa only [real_inner_smul_left] using hdir

end MultivariateCLTEngine

/-! ### Main Multivariate CLT Theorems (`τ = 1/2`, `τ > 1/2`, and Full Theorem 2.2.12) -/

/-- Critical-regime multivariate central limit theorem (`τ = 1 / 2`):
`√(n / log n) • (A n - xStar)` converges in distribution to `multivariateGaussian 0 (Γ xStar)`
under Duflo Theorem 2.2.12 hypotheses `(H1)`–`(H3)`, without assuming `Γ xStar` is nonsingular. -/
theorem duflo_sa_clt_of_eq_half {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ a τ : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hΓ_cont : ContinuousAt Γ xStar)
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hZ_cond_sup : ∀ᵐ ω ∂P, ∃ C_Z : ℝ, ∀ n ≥ 1,
      P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ (2 + a) | 𝒢 n] ω ≤ C_Z)
    (hF_fderiv : fderiv ℝ F xStar = (-τ) • ContinuousLinearMap.id ℝ _)
    (hτ_eq : τ = 1 / 2) {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 (Γ xStar)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) • (A n ω - xStar))
      atTop Z (fun _ ↦ P) P' := by
  subst hτ_eq
  have hAS := duflo_sa_a_s_converges hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
    hF_attr hK_F hF_bdd hK_Γ hΓ_bdd ha hZ_int
  have hΓ_psd := duflo_cov_posSemidef hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
    hF_attr hK_F hF_bdd hΓ_cont hK_Γ hΓ_bdd ha hZ_int
  obtain ⟨M_F, hM_F, hF_quad⟩ := duflo_taylor_quad_bound hF_c2 hF_zero hF_fderiv
  let N₁ : ℕ := 2
  have hN₁ : 1 ≤ N₁ := by decide
  have hN₁τ : 2 * (1 / 2 : ℝ) < (N₁ : ℝ) + 1 := by norm_num [N₁]
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow (by norm_num) hN₁τ
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ :=
    stepContractionProd_two_sided_bound (by norm_num : (0 : ℝ) < 1 / 2) hN₁τ
  let scale : ℕ → ℝ := fun m ↦ if m ≤ 1 then 1 else c⁻¹ * Real.sqrt (Real.log ((m : ℝ) + 1))
  have hscale_pos : ∀ m, 0 < scale m := fun m ↦ by
    dsimp only [scale]; split_ifs with h
    · norm_num
    · exact mul_pos (inv_pos.mpr hc_pos)
        (Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))))
  have hscale_top : Tendsto scale atTop atTop :=
    (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc_pos)
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)))).congr'
      ((eventually_ge_atTop 2).mono fun m hm ↦ by dsimp only [scale]; split_ifs <;> [omega; rfl])
  have hw_log := tendsto_inv_log_mul_sum_stepContractionRatio_sq hN₁ hc_pos hc_lim
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hw_top : Tendsto (fun m ↦ ∑ i ∈ Finset.Icc N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 2) atTop atTop := by
    refine (hlog_top.atTop_mul_pos (by positivity : 0 < c⁻¹ ^ 2) hw_log).congr'
      ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hl : Real.log ((m : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))).ne'
    simp only [div_pow, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  have hscale2 : Tendsto (fun m ↦ (scale m) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ 2) atTop (𝓝 1) := by
    have h1 := ((hw_log.comp (tendsto_sub_atTop_nat 1)).const_mul (c ^ 2)).mul
      tendsto_log_div_log_add_one
    rw [← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow, mul_one] at h1
    refine h1.congr' ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    have hsc_eq : scale m = c⁻¹ * Real.sqrt (Real.log ((m : ℝ) + 1)) := by
      dsimp only [scale]; split_ifs <;> [omega; rfl]
    have hlog_m : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hlog_m1 : 0 < Real.log ((m : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
    have hpow2 : (scale m) ^ (-2 : ℝ) = c ^ 2 * (Real.log ((m : ℝ) + 1))⁻¹ := by
      rw [hsc_eq, Real.rpow_neg (by positivity), Real.rpow_two, mul_pow, Real.sq_sqrt hlog_m1.le,
        inv_pow, mul_inv, inv_inv]
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
    dsimp only [Function.comp_def]; rw [hpow2, hcast]; simp only [div_pow]
    field_simp [hlog_m.ne', hlog_m1.ne']
  have hscale_pa : Tendsto (fun m ↦ (scale m) ^ (-(2 + a)) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ (2 + a)) atTop (𝓝 0) := by
    let S_pa : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (-(1 + a / 2))
    have hS_pa : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(1 + a / 2))) :=
      summable_one_add_rpow_of_lt_neg_one (by linarith)
    have hlim : Tendsto (fun m ↦ (scale m) ^ (-(2 + a)) * (c_lo⁻¹ ^ (2 + a) * S_pa))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 + a)).comp hscale_top).mul_const
          (c_lo⁻¹ ^ (2 + a) * S_pa)
    refine squeeze_zero (fun m ↦ mul_nonneg (Real.rpow_nonneg (hscale_pos m).le _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
        (stepContractionRatio_bound hN₁τ hlo_pos (fun k ↦ (hβ_bnd k).1) i).1 _)) (fun m ↦ ?_) hlim
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hscale_pos m).le _)
    calc ∑ i ∈ Finset.Icc N₁ (m - 1),
          (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ (1 / 2) i) ^ (2 + a)
        ≤ c_lo⁻¹ ^ (2 + a) * ∑ i ∈ Finset.Icc N₁ (m - 1), ((i : ℝ) + 1) ^ (-(1 + a / 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          have ⟨hγ_nn, hγ_le⟩ := stepContractionRatio_bound hN₁τ hlo_pos (fun k ↦ (hβ_bnd k).1) i
          refine (Real.rpow_le_rpow hγ_nn hγ_le (by linarith)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]; congr 2; ring
      _ ≤ c_lo⁻¹ ^ (2 + a) * S_pa :=
          mul_le_mul_of_nonneg_left
            (hS_pa.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _) (by positivity)
  let κ : ℝ := 3 / 8
  let S_p1 : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1)
  have hS_p1 : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1)) :=
    summable_one_add_rpow_of_lt_neg_one (by norm_num [κ])
  let S_p2 : ℝ := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 2)
  have hS_p2 : Summable (fun t : ℕ ↦ ((t : ℝ) + 1) ^ (2 * κ - 2)) :=
    summable_one_add_rpow_of_lt_neg_one (by norm_num [κ])
  have hS_p2_nn : 0 ≤ S_p2 := tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hpow_lim1 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ *
      ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1)) atTop (𝓝 0) := fun j ↦
    squeeze_zero (fun m ↦ mul_nonneg (inv_nonneg.mpr (hscale_pos m).le)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
      (fun m ↦ mul_le_mul_of_nonneg_left
        (hS_p1.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
        (inv_nonneg.mpr (hscale_pos m).le))
      (zero_mul S_p1 ▸ (tendsto_inv_atTop_zero.comp hscale_top).mul_const S_p1)
  have hpow_lim2 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ * ∑ i ∈ Finset.Icc j m,
      ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0) := fun j ↦
    squeeze_zero (fun m ↦ mul_nonneg (inv_nonneg.mpr (hscale_pos m).le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)))
      (fun m ↦ mul_le_mul_of_nonneg_left (calc
        ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)
          ≤ ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1) * S_p2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (hS_p2.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (by positivity) _)
        _ = (∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ ((1 / 2 : ℝ) - 2 * κ - 1)) * S_p2 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ S_p1 * S_p2 := mul_le_mul_of_nonneg_right
            (hS_p1.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (by positivity) _) hS_p2_nn)
        (inv_nonneg.mpr (hscale_pos m).le))
      (zero_mul (S_p1 * S_p2) ▸ (tendsto_inv_atTop_zero.comp hscale_top).mul_const (S_p1 * S_p2))
  have htarget_eq : ∀ᶠ m in atTop, (scale m)⁻¹ * (((m : ℝ) + 1) ^ (1 / 2 : ℝ) / c) =
      Real.sqrt (((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) :=
    (eventually_ge_atTop 2).mono fun m hm ↦ by
      have hsc_eq : (scale m)⁻¹ = c * (Real.sqrt (Real.log ((m : ℝ) + 1)))⁻¹ := by
        have hs : scale m = c⁻¹ * Real.sqrt (Real.log ((m : ℝ) + 1)) := by
          dsimp only [scale]; split_ifs <;> [omega; rfl]
        rw [hs, mul_inv, inv_inv]
      push_cast; rw [hsc_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), div_eq_mul_inv]
      field_simp [hc_pos.ne']
  exact duflo_sa_clt_core hN₁ (by norm_num) ha hM_F (by norm_num [κ]) (by norm_num [κ]) hN₁τ
    hc_pos zero_le_one hc_lim hscale_pos hscale_top hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov
    hF_c2.continuous hK_F hF_bdd hΓ_cont hK_Γ hΓ_bdd hZ_int hZ_cond_sup hF_quad hAS hΓ_psd hw_top
    hscale2 hscale_pa hpow_lim1 hpow_lim2 htarget_eq (by simpa only [one_smul] using hZ)

/-- Supercritical-regime multivariate central limit theorem (`τ > 1 / 2`):
`√n • (A n - xStar)` converges in distribution to `multivariateGaussian 0 ((2 * τ - 1)⁻¹ • Γ xStar)`
under Duflo Theorem 2.2.12 hypotheses `(H1)`–`(H3)`, without assuming `Γ xStar` is nonsingular. -/
theorem duflo_sa_clt_of_gt_half {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ a τ : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hΓ_cont : ContinuousAt Γ xStar)
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hZ_cond_sup : ∀ᵐ ω ∂P, ∃ C_Z : ℝ, ∀ n ≥ 1,
      P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ (2 + a) | 𝒢 n] ω ≤ C_Z)
    (hF_fderiv : fderiv ℝ F xStar = (-τ) • ContinuousLinearMap.id ℝ _)
    (hτ_gt : 1 / 2 < τ) {Z : Ω' → EuclideanSpace ℝ (Fin d)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((2 * τ - 1)⁻¹ • Γ xStar)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (A n ω - xStar))
      atTop Z (fun _ ↦ P) P' := by
  have hτ : 0 < τ := by linarith
  have hAS := duflo_sa_a_s_converges hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
    hF_attr hK_F hF_bdd hK_Γ hΓ_bdd ha hZ_int
  have hΓ_psd := duflo_cov_posSemidef hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
    hF_attr hK_F hF_bdd hΓ_cont hK_Γ hΓ_bdd ha hZ_int
  obtain ⟨M_F, hM_F, hF_quad⟩ := duflo_taylor_quad_bound hF_c2 hF_zero hF_fderiv
  let N₁ : ℕ := Nat.floor (2 * τ) + 1
  have hN₁ : 1 ≤ N₁ := Nat.le_add_left 1 _
  have hN₁τ : 2 * τ < (N₁ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * τ); dsimp only [N₁]; push_cast; linarith
  obtain ⟨c, hc_pos, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow hτ hN₁τ
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ := stepContractionProd_two_sided_bound hτ hN₁τ
  let scale : ℕ → ℝ := fun m ↦ c⁻¹ * ((m : ℝ) + 1) ^ (τ - 1 / 2)
  have hscale_pos : ∀ m, 0 < scale m := fun m ↦
    mul_pos (inv_pos.mpr hc_pos) (Real.rpow_pos_of_pos (by positivity) _)
  have hscale_inv : ∀ m, (scale m)⁻¹ = c * ((m : ℝ) + 1) ^ (1 / 2 - τ) := fun m ↦ by
    dsimp only [scale]
    rw [mul_inv, inv_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]; congr 2; ring
  have hscale_top : Tendsto scale atTop atTop :=
    Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc_pos)
      ((tendsto_rpow_atTop (by linarith : 0 < τ - 1 / 2)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hw_rpow := tendsto_rpow_mul_sum_stepContractionRatio_sq hτ_gt hN₁τ hc_pos hc_lim
  have hw_top : Tendsto (fun m ↦ ∑ i ∈ Finset.Icc N₁ m,
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop atTop := by
    have hrpow_top : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (2 * τ - 1)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 2 * τ - 1)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    refine (hrpow_top.atTop_mul_pos (div_pos (by positivity : 0 < c⁻¹ ^ 2) (by linarith))
      hw_rpow).congr' ((eventually_ge_atTop 1).mono fun m _ ↦ ?_)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [div_pow]
    calc ((m : ℝ) + 1) ^ (2 * τ - 1) * (((m : ℝ) + 1) ^ (1 - 2 * τ) *
          ∑ i ∈ Finset.Icc N₁ m, (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2)
        = (((m : ℝ) + 1) ^ (2 * τ - 1) * ((m : ℝ) + 1) ^ (1 - 2 * τ)) *
            ∑ i ∈ Finset.Icc N₁ m, (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2 := by
          ring
      _ = _ := by
          rw [← Real.rpow_add hm1, show (2 * τ - 1) + (1 - 2 * τ) = 0 by ring, Real.rpow_zero,
            one_mul]
  have hscale2 : Tendsto (fun m ↦ (scale m) ^ (-2 : ℝ) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ 2) atTop (𝓝 ((2 * τ - 1)⁻¹)) := by
    have h1 := ((hw_rpow.comp (tendsto_sub_atTop_nat 1)).const_mul (c ^ 2)).mul
      (tendsto_div_add_one_rpow (2 * τ - 1))
    have hlim_eq : c ^ 2 * (c⁻¹ ^ 2 / (2 * τ - 1)) * 1 = (2 * τ - 1)⁻¹ := by
      field_simp [hc_pos.ne']
    rw [hlim_eq] at h1
    refine h1.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpow2 : (scale m) ^ (-2 : ℝ) = c ^ 2 * ((m : ℝ) + 1) ^ (1 - 2 * τ) := by
      dsimp only [scale]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hm1.le _), ← Real.rpow_mul hm1.le,
        Real.rpow_neg (by positivity), Real.rpow_two, inv_pow, inv_inv]; congr 2; ring
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    have hrat : (m : ℝ) ^ (1 - 2 * τ) * ((m : ℝ) / ((m : ℝ) + 1)) ^ (2 * τ - 1) =
        ((m : ℝ) + 1) ^ (1 - 2 * τ) := by
      rw [Real.div_rpow hm_pos.le hm1.le, ← mul_div_assoc, ← Real.rpow_add hm_pos,
        show (1 - 2 * τ) + (2 * τ - 1) = 0 by ring, Real.rpow_zero, one_div,
        ← Real.rpow_neg hm1.le, show -(2 * τ - 1) = 1 - 2 * τ by ring]
    dsimp only [Function.comp_def]; rw [hpow2, hcast]; simp only [div_pow]
    calc c ^ 2 * ((m : ℝ) ^ (1 - 2 * τ) * ∑ i ∈ Finset.Icc N₁ (m - 1),
            (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2) *
          ((m : ℝ) / ((m : ℝ) + 1)) ^ (2 * τ - 1)
        = c ^ 2 * ((m : ℝ) ^ (1 - 2 * τ) * ((m : ℝ) / ((m : ℝ) + 1)) ^ (2 * τ - 1)) *
            ∑ i ∈ Finset.Icc N₁ (m - 1),
              (((i : ℝ) + 1)⁻¹) ^ 2 / (stepContractionProd N₁ τ i) ^ 2 := by ring
      _ = _ := by rw [hrat]
  have hscale_pa : Tendsto (fun m ↦ (scale m) ^ (-(2 + a)) * ∑ i ∈ Finset.Icc N₁ (m - 1),
      (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ (2 + a)) atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := N₁)
      (β := (2 + a) * (1 / 2 - τ)) (α := (2 + a) * (τ - 1))
      (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)).const_mul
      (c ^ (2 + a) * c_lo⁻¹ ^ (2 + a))
    rw [mul_zero] at hlim
    refine squeeze_zero (fun m ↦ mul_nonneg (Real.rpow_nonneg (hscale_pos m).le _)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
        (stepContractionRatio_bound hN₁τ hlo_pos (fun k ↦ (hβ_bnd k).1) i).1 _)) (fun m ↦ ?_) hlim
    have hsc_pa : (scale m) ^ (-(2 + a)) =
        c ^ (2 + a) * ((m : ℝ) + 1) ^ ((2 + a) * (1 / 2 - τ)) := by
      dsimp only [scale]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le,
        neg_neg]
      congr 2; ring
    have hsum_le : ∑ i ∈ Finset.Icc N₁ (m - 1),
          (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ (2 + a) ≤
        c_lo⁻¹ ^ (2 + a) * ∑ i ∈ Finset.Icc N₁ m, ((i : ℝ) + 1) ^ ((2 + a) * (τ - 1)) := by
      have h1 : ∑ i ∈ Finset.Icc N₁ (m - 1),
            (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) ^ (2 + a) ≤
          ∑ i ∈ Finset.Icc N₁ (m - 1), c_lo⁻¹ ^ (2 + a) * ((i : ℝ) + 1) ^ ((2 + a) * (τ - 1)) :=
        Finset.sum_le_sum fun i _ ↦ by
          have ⟨hγ_nn, hγ_le⟩ := stepContractionRatio_bound hN₁τ hlo_pos (fun k ↦ (hβ_bnd k).1) i
          refine (Real.rpow_le_rpow hγ_nn hγ_le (by linarith)).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]; congr 2; ring
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le m 1))
          fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _) (by positivity))
    rw [hsc_pa]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  let κ : ℝ := (1 / 2 + τ) / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hκτ : κ < τ := by dsimp only [κ]; linarith
  have hpow_lim1 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ *
      ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1)) atTop (𝓝 0) := fun j ↦ by
    have hlim := (tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := j) (β := 1 / 2 - τ)
      (α := τ - 2 * κ - 1) (by linarith) (by dsimp only [κ]; linarith)).const_mul c
    rw [mul_zero] at hlim
    exact hlim.congr fun m ↦ by rw [hscale_inv m, mul_assoc]
  have hpow_lim2 : ∀ j, Tendsto (fun m ↦ (scale m)⁻¹ * ∑ i ∈ Finset.Icc j m,
      ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
        ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) atTop (𝓝 0) := fun j ↦ by
    let C₂ : ℝ := (2 * κ - 1)⁻¹ * (2 : ℝ) ^ (2 * κ - 1)
    have hlim_a := tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := j) (β := 1 / 2 - τ)
      (α := τ - 2 * κ - 1) (by linarith) (by dsimp only [κ]; linarith)
    have hlim_b := (tendsto_rpow_mul_sum_Icc_rpow_zero_of_gt (n₀ := j) (β := 1 / 2 - τ)
      (α := τ - 2) (by linarith) (by linarith)).const_mul C₂
    have hlim := (hlim_a.add hlim_b).const_mul c
    simp only [mul_zero, add_zero] at hlim
    refine squeeze_zero (fun m ↦ mul_nonneg (inv_nonneg.mpr (hscale_pos m).le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))) (fun m ↦ ?_) hlim
    have hsum_in : ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
          ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
        ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
          C₂ * ∑ i ∈ Finset.Icc j m, ((i : ℝ) + 1) ^ (τ - 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hinner : ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) ≤
          1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
        have h1 := sum_Icc_rpow_le_of_gt j (i - 1) (by dsimp only [κ]; linarith : (-1 : ℝ) < 2 * κ -
          2)
        have h2 : (((i - 1 : ℕ) : ℝ) + 2) ^ (2 * κ - 1) ≤
            (2 : ℝ) ^ (2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1) := by
          have hbase : ((i - 1 : ℕ) : ℝ) + 2 ≤ 2 * ((i : ℝ) + 1) := by
            have : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.sub_le i 1); linarith
          exact (Real.rpow_le_rpow (by positivity) hbase (by dsimp only [κ]; linarith)).trans_eq
            (Real.mul_rpow (by norm_num) hi1.le)
        rw [show 2 * κ - 2 + 1 = 2 * κ - 1 by ring] at h1
        have h3 := mul_le_mul_of_nonneg_left h2
          (inv_nonneg.mpr (by dsimp only [κ]; linarith : 0 ≤ 2 * κ - 1))
        dsimp only [C₂]; linarith
      calc ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)
          ≤ ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * (1 + C₂ * ((i : ℝ) + 1) ^ (2 * κ - 1)) :=
            mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg hi1.le _)
        _ = ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) +
              C₂ * (((i : ℝ) + 1) ^ (τ - 2 * κ - 1) * ((i : ℝ) + 1) ^ (2 * κ - 1)) := by ring
        _ = ((i : ℝ) + 1) ^ (τ - 2 * κ - 1) + C₂ * ((i : ℝ) + 1) ^ (τ - 2) := by
            rw [← Real.rpow_add hi1, show τ - 2 * κ - 1 + (2 * κ - 1) = τ - 2 by ring]
    rw [hscale_inv m]
    exact (mul_le_mul_of_nonneg_left hsum_in (by positivity)).trans_eq (by ring)
  have htarget_eq : ∀ᶠ m in atTop,
      (scale m)⁻¹ * (((m : ℝ) + 1) ^ τ / c) = Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Eventually.of_forall fun m ↦ by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [hscale_inv m, Nat.cast_add, Nat.cast_one, Real.sqrt_eq_rpow]
      calc c * ((m : ℝ) + 1) ^ (1 / 2 - τ) * (((m : ℝ) + 1) ^ τ / c)
          = ((m : ℝ) + 1) ^ (1 / 2 - τ) * ((m : ℝ) + 1) ^ τ := by field_simp [hc_pos.ne']
        _ = ((m : ℝ) + 1) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hm1, sub_add_cancel]
  exact duflo_sa_clt_core hN₁ hτ ha hM_F hκ_pos hκτ hN₁τ hc_pos (inv_nonneg.mpr (by linarith))
    hc_lim hscale_pos hscale_top hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2.continuous
    hK_F hF_bdd hΓ_cont hK_Γ hΓ_bdd hZ_int hZ_cond_sup hF_quad hAS hΓ_psd hw_top hscale2 hscale_pa
    hpow_lim1 hpow_lim2 htarget_eq hZ

/-- **Theorem 2.2.12 of Duflo**: full three-regime asymptotic distribution and almost-sure rate
theorem for multivariate stochastic approximation `A_{n+1} = A_n + n⁻¹ B_{n+1}` in
`EuclideanSpace ℝ (Fin d)` under hypotheses `(H1)`–`(H3)` with Jacobian `-τ I` (`τ > 0`):
* Supercritical (`τ > 1 / 2`): `√n • (A n - xStar) → N(0, (2τ - 1)⁻¹ Γ(xStar))` in distribution;
* Critical (`τ = 1 / 2`): `√(n / log n) • (A n - xStar) → N(0, Γ(xStar))` in distribution;
* Subcritical (`τ < 1 / 2`): `n^τ • (A n - xStar)` converges almost surely to a finite limit. -/
theorem duflo_thm_2_2_12.{u, v} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ a τ : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hΓ_cont : ContinuousAt Γ xStar)
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hZ_cond_sup : ∀ᵐ ω ∂P, ∃ C_Z : ℝ, ∀ n ≥ 1,
      P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ (2 + a) | 𝒢 n] ω ≤ C_Z)
    (hτ : 0 < τ) (hF_fderiv : fderiv ℝ F xStar = (-τ) • ContinuousLinearMap.id ℝ _) :
    (1 / 2 < τ → ∀ {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → EuclideanSpace ℝ (Fin d)},
      HasLaw Z (multivariateGaussian 0 ((2 * τ - 1)⁻¹ • Γ xStar)) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (A n ω - xStar))
        atTop Z (fun _ ↦ P) P') ∧
    (τ = 1 / 2 → ∀ {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'}
      [IsProbabilityMeasure P'] {Z : Ω' → EuclideanSpace ℝ (Fin d)},
      HasLaw Z (multivariateGaussian 0 (Γ xStar)) P' →
      TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt ((n : ℝ) / Real.log n) • (A n ω - xStar))
        atTop Z (fun _ ↦ P) P') ∧
    (τ < 1 / 2 → ∃ W : Ω → EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ • (A n ω - xStar)) atTop (𝓝 (W ω))) :=
  ⟨fun hτ_gt _ _ _ _ _ hZ ↦
      duflo_sa_clt_of_gt_half hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
        hF_attr hK_F hF_bdd hΓ_cont hK_Γ hΓ_bdd ha hZ_int hZ_cond_sup hF_fderiv hτ_gt hZ,
    fun hτ_eq _ _ _ _ _ hZ ↦
      duflo_sa_clt_of_eq_half hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
        hF_attr hK_F hF_bdd hΓ_cont hK_Γ hΓ_bdd ha hZ_int hZ_cond_sup hF_fderiv hτ_eq hZ,
    fun hτ_lt ↦
      duflo_sa_rate_ae_of_lt_half hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero
        hF_attr hK_F hF_bdd hK_Γ hΓ_bdd ha hZ_int hτ hF_fderiv hτ_lt⟩

end

end Papers.arxiv_2507_14626
