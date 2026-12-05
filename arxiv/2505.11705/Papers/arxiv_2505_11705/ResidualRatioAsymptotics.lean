module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11705.ResidualRatioBounds

import PaperLib.Statistics.LinearModel.GaussianProjection
import PaperLib.Probability.Concentration.JohnsonLindenstrauss

/-!
# Residual Ratio Concentration, Tightness, and Lemma 1 Asymptotics

General finite-sample concentration bounds, asymptotic tightness in probability under $M_0$,
Lemma 1 (`\label{AdistrBp0}`) limits in probability of $\mathcal{B}_{p0}$ in both sublinear
($0 \le b < 1$) and proportional ($b = 1$) regimes, and genuine-carrier counterexamples to the
factor-$1/2$ pseudo-distance formula (proved under standard Lean axioms) for `arXiv:2505.11705v1`.

## Main declarations

- **Probability convergence utilities**: `tendstoInMeasure_const_of_tendsto_measureReal` and
  `not_tendstoInMeasure_const_of_ne`.
- **General finite-sample concentration**: `measureReal_abs_residualRatioStat_sub_inv_le` and
  `measureReal_abs_residualRatioStat_sub_le`.
- **Null-model tightness and scaling**: `tight_card_mul_one_sub_residualRatioStat_null`,
  `tight_residualRatioStat_neg_half_pow_null`,
  `tendsto_limsup_measureReal_residualRatioStat_neg_half_pow_null`, and
  `tendstoInMeasure_scaled_one_sub_residualRatioStat_null`.
- **Lemma 1 (`\label{AdistrBp0}`) and Discrepancy 1**:
  `tendstoInMeasure_residualRatioStat_sublinear`, `tendstoInMeasure_residualRatioStat_proportional`,
  `discrepancy1_sublinear_counterexample`, and `discrepancy1_proportional_counterexample`.

## Source correspondence

From `Consistency_of_Bayes_factors_for_linear_models.tex`
(`arXiv:2505.11705v1`): Lemma 1 (`\label{AdistrBp0}`, parts i and ii) and Appendix A.2
(`\label{secA2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_11705
section ProbabilityUtilities

private lemma cubic_pos_of_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 < η ^ 2 / 2 - η ^ 3 / 3 := by
  nlinarith only [show 0 < η ^ 2 by positivity, show 0 < 1 / 2 - η / 3 by linarith only [hη1]]

/-- Sufficient tail-vanishing criterion for convergence in probability to a constant. -/
theorem tendstoInMeasure_const_of_tendsto_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P.real {ω | ε ≤ |f k ω - c|}) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  simpa only [ENNReal.ofReal_zero, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _),
    Real.norm_eq_abs] using ENNReal.tendsto_ofReal (h ε hε)

/-- Distinct constant limits in probability are mutually exclusive. -/
theorem not_tendstoInMeasure_const_of_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {c₁ c₂ : ℝ}
    (h1 : TendstoInMeasure P f atTop (fun _ ↦ c₁)) (hne : c₁ ≠ c₂) :
    ¬ TendstoInMeasure P f atTop (fun _ ↦ c₂) :=
  fun h2 ↦ hne (tendstoInMeasure_ae_unique h1 h2).exists.choose_spec


end ProbabilityUtilities

/-! ### Section 1: General Concentration and Tightness -/

section FiniteSampleBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma abs_div_add_sub_lt {A C A₀ C₀ η : ℝ} (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀)
    (hη : 4 * η ≤ C₀ + A₀) (hA : |A - A₀| ≤ η) (hC : |C - C₀| < η) :
    |A / (C + A) - A₀ / (C₀ + A₀)| < 2 * η / (C₀ + A₀) := by
  have hpos : 0 < C₀ + A₀ := by linarith only [hA₀, hC₀]
  have hCA_lo : (C₀ + A₀) / 2 ≤ C + A :=
    by linarith only [(abs_sub_le_iff.mp hA).2, (abs_sub_le_iff.mp hC.le).2, hη]
  have hCA_pos : 0 < C + A := lt_of_lt_of_le (by positivity) hCA_lo
  rw [show A / (C + A) - A₀ / (C₀ + A₀) = ((A - A₀) * C₀ - A₀ * (C - C₀)) /
      ((C + A) * (C₀ + A₀)) by field_simp [hCA_pos.ne', hpos.ne']; ring,
    abs_div, abs_of_pos (mul_pos hCA_pos hpos)]
  have hnum : |(A - A₀) * C₀ - A₀ * (C - C₀)| < η * (C₀ + A₀) := by
    have htri := (abs_sub ((A - A₀) * C₀) (A₀ * (C - C₀))).trans
      (by rw [abs_mul, abs_mul, abs_of_nonneg hC₀, abs_of_pos hA₀])
    linarith only [htri, add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hA hC₀)
      (mul_lt_mul_of_pos_left hC hA₀), show η * C₀ + A₀ * η = η * (C₀ + A₀) by ring]
  refine (div_lt_div_of_pos_right hnum (by positivity)).trans_le ?_
  rw [show η * (C₀ + A₀) / ((C + A) * (C₀ + A₀)) = η / (C + A) by
    field_simp [hCA_pos.ne', hpos.ne']]
  exact (div_le_div_of_nonneg_left ((abs_nonneg _).trans hA) (by positivity) hCA_lo).trans_eq
    (by rw [div_div_eq_mul_div, mul_comm η 2])

private lemma tendsto_two_mul_exp_neg {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    {c d₀ : ℝ} (hc : 0 < c) (hd₀ : 0 < d₀) :
    Tendsto (fun k ↦ 2 * Real.exp (-(d k) * c / d₀)) atTop (𝓝 0) := by
  simp_rw [show ∀ k, -(d k) * c / d₀ = -(d k * c / d₀) from fun k ↦ by ring]
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atBot_iff.mpr ((hd.atTop_mul_const hc).atTop_div_const hd₀)))

private lemma tendsto_card_div_and_sub_top {ιSeq κSeq : ℕ → Type*}
    [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
    (hp : ∀ᶠ k in atTop, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) {L : ℝ} (hL : L < 1)
    (hp_lim : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun k ↦ (Fintype.card (κSeq k) : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 L) ∧
      Tendsto (fun k ↦ Fintype.card (ιSeq k) - Fintype.card (κSeq k)) atTop atTop := by
  have hsum : Tendsto (fun k ↦ (Fintype.card (κSeq k) : ℝ) / (Fintype.card (ιSeq k) : ℝ))
      atTop (𝓝 L) := by
    have hadd : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
        (Fintype.card (ιSeq k) : ℝ) + (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 L) := by
      simpa using hp_lim.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hn_top))
    refine hadd.congr' ?_
    filter_upwards [hp] with k hpk
    have hr : (((Fintype.card (κSeq k) - 1) + 1 : ℕ) : ℝ) = (Fintype.card (κSeq k) : ℝ) :=
      by exact_mod_cast (by omega : Fintype.card (κSeq k) - 1 + 1 = Fintype.card (κSeq k))
    push_cast at hr; rw [← hr, add_div, one_div]
  refine ⟨hsum, tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  have hn1 := (tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop
    (sub_pos.mpr (by linarith only [hL] : (L + 1) / 2 < 1))
  have hIic := hsum.eventually (Iic_mem_nhds (by linarith only [hL] : L < (L + 1) / 2))
  obtain ⟨k₀, hk₀⟩ := (hIic.and ((hn1.eventually (eventually_ge_atTop (b : ℝ))).and
    (hn_top.eventually (eventually_ge_atTop 1)))).exists_forall_of_atTop
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hk₀ k hk; dsimp only [Function.comp_apply] at h2
  have hle := (div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < _)).mp h1
  have hcast : ((Fintype.card (ιSeq k) - Fintype.card (κSeq k) : ℕ) : ℝ) =
      (Fintype.card (ιSeq k) : ℝ) - (Fintype.card (κSeq k) : ℝ) :=
    by exact_mod_cast Nat.cast_sub (hcard k).le
  exact_mod_cast (by linarith only [h2, hle, hcast] :
    (b : ℝ) ≤ ((Fintype.card (ιSeq k) - Fintype.card (κSeq k) : ℕ) : ℝ))

private lemma eventually_tight_of_bound {ιSeq κSeq : ℕ → Type*}
    [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)] {C : ℕ} {a L ε : ℝ}
    (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
    (ha : 0 < a) (hL : 0 < L) (hε : 0 < ε) (hLC : a * (C : ℝ) / L ≤ ε / 2) (F : ℕ → ℝ)
    (hF : ∀ k, 2 * Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k) →
      F k ≤ a * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / L +
        Real.exp (-((Fintype.card (ιSeq k) - Fintype.card (κSeq k) : ℕ) : ℝ) / 16)) :
    ∀ᶠ k in atTop, F k ≤ ε := by
  have hd_top : Tendsto (fun k ↦ Fintype.card (ιSeq k) - Fintype.card (κSeq k)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      let ⟨k₀, hk₀⟩ :=
        (hn_top.eventually (eventually_ge_atTop (b + (C + 1)))).exists_forall_of_atTop
      ⟨k₀, fun k hk ↦ by have := hk₀ k hk; have := hp_bd k; omega⟩
  have hexp1 : Tendsto (fun k ↦ Real.exp (-((Fintype.card (ιSeq k) -
      Fintype.card (κSeq k) : ℕ) : ℝ) / 16)) atTop (𝓝 0) := by
    simpa [mul_one, ← mul_assoc] using (tendsto_two_mul_exp_neg
      (tendsto_natCast_atTop_atTop.comp hd_top) one_pos (by norm_num : (0 : ℝ) < 16)).const_mul
      (1 / 2 : ℝ)
  filter_upwards [hn_top.eventually (eventually_ge_atTop (2 * (C + 1))),
    hexp1.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with k hk_n hk_exp
  have hp_le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((by exact_mod_cast hp_bd k : ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≤ (C : ℝ))) ha.le) hL.le
  linarith only [hF k (by have := hp_bd k; omega), hp_le, hLC, hk_exp]

private lemma mul_div_max_le_half {a C ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    a * C / max 1 (2 * a * (C + 1) / ε) ≤ ε / 2 := by
  rw [div_le_iff₀ (by positivity : 0 < max 1 (2 * a * (C + 1) / ε))]
  nlinarith only [le_max_right (1 : ℝ) (2 * a * (C + 1) / ε),
    show (ε / 2) * (2 * a * (C + 1) / ε) = a * (C + 1) by field_simp [hε.ne'], hε, ha]


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_linear_tail_decomp [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε * (Fintype.card ι : ℝ) * σ ^ 2 / 8 ≤
        |⟪Y ω - WithLp.toLp 2 (X *ᵥ β),
          (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
            (WithLp.toLp 2 (X *ᵥ β))⟫|} ≤
      2 * Real.exp (-((Fintype.card ι : ℝ) * ε ^ 2) /
        (128 * (noncentralityPseudoDistance X β σ + 1))) := by
  set n : ℕ := Fintype.card ι; set Δ : ℝ := noncentralityPseudoDistance X β σ
  set v := (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection (WithLp.toLp 2 (X *ᵥ β))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hΔ_nn : 0 ≤ Δ := noncentralityPseudoDistance_nonneg hX h1 β σ
  have hv_norm : σ ^ 2 * ‖v‖ ^ 2 ≤ (n : ℝ) * σ ^ 4 * (Δ + 1) := by
    have h : Δ = 1 / σ ^ 2 * (‖v‖ ^ 2 / (n : ℝ)) :=
      noncentralityPseudoDistance_eq_proj_norm_sq hX h1 β σ
    rw [show ‖v‖ ^ 2 = (n : ℝ) * σ ^ 2 * Δ by rw [h]; field_simp [hn_pos.ne', hσ]]
    nlinarith only [hΔ_nn, show (0 : ℝ) ≤ (n : ℝ) * σ ^ 4 by positivity]
  refine (measureReal_abs_inner_linearModel_ge_le hY hσ v (ε := ε * (n : ℝ) * σ ^ 2 / 8)
    (V := (n : ℝ) * σ ^ 4 * (Δ + 1)) (by positivity) hv_norm
    (mul_pos (mul_pos hn_pos (by positivity)) (by linarith only [hΔ_nn]))).trans_eq ?_
  congr 2; field_simp [hn_pos.ne', hσ]; ring

private lemma hasLaw_std_inf_sq [Nonempty ι] {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ ι} (hY : HasLaw Y (linearModelLaw X β σ) P)
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
        (σ⁻¹ • (Y ω - WithLp.toLp 2 (X *ᵥ β)))‖ ^ 2)
      (chiSquaredMeasure ((Fintype.card κ - 1 : ℕ) : ℝ)) P := by
  have h := (hasLaw_standardized_linearModel hY hσ).norm_sq_orthogonalProjectionOnto_stdGaussian
    (designSubspace X ⊓ (interceptSubspace ι)ᗮ)
  rw [finrank_designSubspace_inf_interceptSubspace_orthogonal hX h1] at h
  simpa only [Submodule.starProjection_apply, Submodule.norm_coe] using h

private lemma measureReal_abs_residualRatioStat_sub_core [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) (hcard : Fintype.card κ < Fintype.card ι)
    {A₀ C₀ ε B_W : ℝ} (hA₀ : 0 < A₀) (hC₀ : 0 ≤ C₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hsum : C₀ + A₀ = 1 + noncentralityPseudoDistance X β σ)
    (hdR_sub : |((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) / (Fintype.card ι : ℝ) - A₀| ≤ ε / 4)
    (E_W : Set Ω) (hEW_bd : P.real E_W ≤ B_W)
    (hEW_ok : ∀ ω, ω ∉ E_W → |‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
        (σ⁻¹ • (Y ω - WithLp.toLp 2 (X *ᵥ β)))‖ ^ 2 / (Fintype.card ι : ℝ) -
      (C₀ - noncentralityPseudoDistance X β σ)| ≤ ε / 4) :
    P.real {ω | ε ≤ |residualRatioStat X (Y ω) -
        A₀ * (1 + noncentralityPseudoDistance X β σ)⁻¹|} ≤
      2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2) + B_W +
        2 * Real.exp (-((Fintype.card ι : ℝ) * ε ^ 2) /
          (128 * (noncentralityPseudoDistance X β σ + 1))) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  set n : ℕ := Fintype.card ι; set dR : ℕ := Fintype.card ι - Fintype.card κ
  set Δ : ℝ := noncentralityPseudoDistance X β σ
  have hΔ := noncentralityPseudoDistance_nonneg hX h1 β σ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdR_pos : (0 : ℝ) < (dR : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ := WithLp.toLp 2 (X *ᵥ β)
  let v := (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection μ
  let U : Ω → EuclideanSpace ℝ ι := fun ω ↦ σ⁻¹ • (Y ω - μ)
  let QR : Ω → ℝ := fun ω ↦ ‖(designSubspace X)ᗮ.starProjection (U ω)‖ ^ 2
  let QW : Ω → ℝ := fun ω ↦ ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection (U ω)‖ ^ 2
  have hQR_law : HasLaw QR (chiSquaredMeasure dR) P := by
    have h := (hasLaw_standardized_linearModel hY hσ).norm_sq_orthogonalProjectionOnto_stdGaussian
      (designSubspace X)ᗮ
    rw [finrank_designSubspace_orthogonal hX] at h; simpa only [QR, Submodule.starProjection_apply,
      Submodule.norm_coe] using h
  have hsub : {ω | ε ≤ |residualRatioStat X (Y ω) - A₀ * (1 + Δ)⁻¹|} ⊆
      ({ω | QR ω / (dR : ℝ) < 1 - ε / 4 ∨ 1 + ε / 4 < QR ω / (dR : ℝ)} ∪ E_W) ∪
      {ω | ε * (n : ℝ) * σ ^ 2 / 8 ≤ |⟪Y ω - μ, v⟫|} := fun ω hω ↦ by
    by_contra hnot; simp only [Set.mem_ofPred_eq, mem_union, not_or, not_lt, not_le] at hnot hω
    have hQR_bd : |QR ω / (dR : ℝ) - 1| ≤ ε / 4 :=
      abs_sub_le_iff.mpr ⟨by linarith only [hnot.1.1.2], by linarith only [hnot.1.1.1]⟩
    have hA_bd : |QR ω / (n : ℝ) - A₀| ≤ ε / 2 := by
      rw [show QR ω / (n : ℝ) - A₀ = ((dR : ℝ) / (n : ℝ)) * (QR ω / (dR : ℝ) - 1) +
          ((dR : ℝ) / (n : ℝ) - A₀) by field_simp [hdR_pos.ne', hn_pos.ne']; ring]
      have htri := abs_add_le (((dR : ℝ) / (n : ℝ)) * (QR ω / (dR : ℝ) - 1))
        ((dR : ℝ) / (n : ℝ) - A₀)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (dR : ℝ) / (n : ℝ))] at htri
      have h1 := mul_le_mul (div_le_one_of_le₀
        ((by exact_mod_cast (show dR ≤ n by omega) : (dR : ℝ) ≤ (n : ℝ))) hn_pos.le)
        hQR_bd (abs_nonneg _) zero_le_one
      linarith only [htri, h1, hdR_sub]
    have hL_bd : |(2 / ((n : ℝ) * σ)) * ⟪U ω, v⟫| < ε / 4 := by
      rw [show (2 / ((n : ℝ) * σ)) * ⟪U ω, v⟫ = (2 / ((n : ℝ) * σ ^ 2)) * ⟪Y ω - μ, v⟫ by
          dsimp [U]; rw [real_inner_smul_left]; field_simp [hσ],
        abs_mul, abs_of_pos (by positivity : 0 < 2 / ((n : ℝ) * σ ^ 2))]
      exact (mul_lt_mul_of_pos_left hnot.2 (by positivity)).trans_eq
        (by field_simp [hn_pos.ne', hσ]; ring)
    have hC_bd : |(Δ + (2 / ((n : ℝ) * σ)) * ⟪U ω, v⟫ + QW ω / (n : ℝ)) - C₀| < ε / 2 := by
      rw [show (Δ + (2 / ((n : ℝ) * σ)) * ⟪U ω, v⟫ + QW ω / (n : ℝ)) - C₀ =
        (2 / ((n : ℝ) * σ)) * ⟪U ω, v⟫ + (QW ω / (n : ℝ) - (C₀ - Δ)) by ring]
      linarith only [abs_add_le ((2 / ((n : ℝ) * σ)) * ⟪U ω, v⟫) (QW ω / (n : ℝ) - (C₀ - Δ)),
        hL_bd, hEW_ok ω hnot.1.2]
    have hpert := abs_div_add_sub_lt hA₀ hC₀ (by rw [hsum]; linarith only [hε1, hΔ]) hA_bd hC_bd
    rw [← residualRatioStat_eq_decomp (β := β) hX h1 hσ (Y ω), hsum, div_eq_mul_inv A₀] at hpert
    linarith only [hω, hpert, (show 2 * (ε / 2) / (1 + Δ) = ε / (1 + Δ) by ring) ▸
      div_le_self hε0.le (by linarith only [hΔ])]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (hQR_law.chiSquared_div_two_sided_le_exp
      (η := ε / 4) hdR_pos (by positivity) (by linarith only [hε1])) hEW_bd))
    (measureReal_linear_tail_decomp hY hX h1 hσ hε0.le)))

/-- Finite-sample concentration bound for `residualRatioStat X (Y ω)` around `(1 + Δ)⁻¹`
(suited for the sublinear regime `0 ≤ b < 1`). -/
theorem measureReal_abs_residualRatioStat_sub_inv_le [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (hcard : Fintype.card κ < Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hkn : (Fintype.card κ : ℝ) / (Fintype.card ι : ℝ) ≤ ε / 4) :
    P.real {ω | ε ≤ |residualRatioStat X (Y ω) - (1 + noncentralityPseudoDistance X β σ)⁻¹|} ≤
      2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2) +
        4 * ((Fintype.card κ - 1 : ℕ) : ℝ) / (ε * (Fintype.card ι : ℝ)) +
        2 * Real.exp (-((Fintype.card ι : ℝ) * ε ^ 2) /
          (128 * (noncentralityPseudoDistance X β σ + 1))) := by
  set n : ℕ := Fintype.card ι; set dR : ℕ := Fintype.card ι - Fintype.card κ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdR_sub : |(dR : ℝ) / (n : ℝ) - 1| ≤ ε / 4 := by
    have hr : ((dR + Fintype.card κ : ℕ) : ℝ) = (n : ℝ) :=
      by exact_mod_cast (show dR + Fintype.card κ = n by dsimp [dR, n]; omega)
    push_cast at hr
    rw [show (dR : ℝ) = (n : ℝ) - (Fintype.card κ : ℝ) by linarith only [hr], sub_div,
      div_self hn_pos.ne', sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
    exact hkn
  simpa only [one_mul] using measureReal_abs_residualRatioStat_sub_core hY hX h1 hσ hcard
    (A₀ := 1) (C₀ := noncentralityPseudoDistance X β σ)
    (B_W := 4 * ((Fintype.card κ - 1 : ℕ) : ℝ) / (ε * (Fintype.card ι : ℝ))) zero_lt_one
    (noncentralityPseudoDistance_nonneg hX h1 β σ) hε0 hε1 (add_comm _ _) hdR_sub _
    ((measureReal_ge_le_of_hasLaw_chiSquared (hasLaw_std_inf_sq hY hX h1 hσ) (Nat.cast_nonneg _)
      (by positivity : 0 < ε / 4 * (n : ℝ))).trans_eq (by ring))
    fun ω hω ↦ by rw [sub_self, sub_zero, abs_of_nonneg (by positivity)]; exact
      ((div_lt_iff₀ hn_pos).mpr (not_le.mp hω)).le

/-- Finite-sample concentration bound for `residualRatioStat X (Y ω)` around
`(1 - p / n) * (1 + Δ)⁻¹` (suited for the proportional regime `b = 1`). -/
theorem measureReal_abs_residualRatioStat_sub_le [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) (hp : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card κ < Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hnε : 4 / ε ≤ (Fintype.card ι : ℝ)) :
    P.real {ω | ε ≤ |residualRatioStat X (Y ω) -
        (1 - ((Fintype.card κ - 1 : ℕ) : ℝ) / (Fintype.card ι : ℝ)) *
          (1 + noncentralityPseudoDistance X β σ)⁻¹|} ≤
      2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2) +
        2 * Real.exp (-((Fintype.card κ - 1 : ℕ) : ℝ) *
          ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2) +
        2 * Real.exp (-((Fintype.card ι : ℝ) * ε ^ 2) /
          (128 * (noncentralityPseudoDistance X β σ + 1))) := by
  set n : ℕ := Fintype.card ι; set p : ℕ := Fintype.card κ - 1
  set dR : ℕ := Fintype.card ι - Fintype.card κ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA₀_pos : 0 < 1 - (p : ℝ) / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (show p < n by dsimp [p, n]; omega)))
  have hdR_sub : |(dR : ℝ) / (n : ℝ) - (1 - (p : ℝ) / (n : ℝ))| ≤ ε / 4 := by
    have hr : ((dR + p + 1 : ℕ) : ℝ) = (n : ℝ) :=
      by exact_mod_cast (show dR + p + 1 = n by dsimp [dR, p, n]; omega)
    push_cast at hr
    rw [show (dR : ℝ) = (n : ℝ) - (p : ℝ) - 1 by linarith only [hr],
      show ((n : ℝ) - (p : ℝ) - 1) / (n : ℝ) - (1 - (p : ℝ) / (n : ℝ)) = -(1 / (n : ℝ)) by
        field_simp [hn_pos.ne']; ring,
      abs_neg, abs_of_nonneg (one_div_nonneg.mpr hn_pos.le), div_le_iff₀ hn_pos]
    linarith only [(div_le_iff₀' hε0).mp hnε]
  refine measureReal_abs_residualRatioStat_sub_core hY hX h1 hσ hcard
    (A₀ := 1 - (p : ℝ) / (n : ℝ)) (C₀ := noncentralityPseudoDistance X β σ + (p : ℝ) / (n : ℝ))
    (B_W := 2 * Real.exp (-((p : ℝ)) * ((ε / 4) ^ 2 / 2 - (ε / 4) ^ 3 / 3) / 2))
    hA₀_pos (add_nonneg (noncentralityPseudoDistance_nonneg hX h1 β σ) (by positivity))
    hε0 hε1 (by ring) hdR_sub _ ((hasLaw_std_inf_sq hY hX h1 hσ).chiSquared_div_two_sided_le_exp
      (η := ε / 4) hp_pos (by positivity) (by linarith only [hε1])) fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hω
    set qw := ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (σ⁻¹ • (Y ω - WithLp.toLp 2 (X *ᵥ β)))‖ ^ 2
    rw [add_sub_cancel_left, show qw / (n : ℝ) - (p : ℝ) / (n : ℝ) =
        ((p : ℝ) / (n : ℝ)) * (qw / (p : ℝ) - 1) by field_simp [hp_pos.ne', hn_pos.ne'],
      abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (div_le_one_of_le₀
        ((by exact_mod_cast (show p ≤ n by dsimp [p, n]; omega) : (p : ℝ) ≤ (n : ℝ))) hn_pos.le)
      (abs_sub_le_iff.mpr ⟨by linarith only [hω.2], by linarith only [hω.1]⟩)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

section SeqTightness

variable {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)] [∀ k, Nonempty (ιSeq k)]

/-- Asymptotic tightness in probability of `n_k * (1 - residualRatioStat (X_k) (Y_k))` under
`M_0` when `p_k` stays bounded and `n_k → ∞`. -/
theorem tight_card_mul_one_sub_residualRatioStat_null
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ k in atTop, P.real {ω | K ≤
      (Fintype.card (ιSeq k) : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω))} ≤ ε :=
  fun ε hε ↦ ⟨max 1 (2 * 4 * ((C : ℝ) + 1) / ε), by positivity, eventually_tight_of_bound hp_bd
    hn_top (by norm_num) (by positivity) hε (mul_div_max_le_half (by norm_num) hε) _ fun k hk ↦
      measureReal_card_mul_one_sub_residualRatioStat_ge_le_null
        (hY k) (hX k) (h1 k) (hσ k) (h0 k) hk (by positivity)⟩

/-- Asymptotic tightness in probability of
`(residualRatioStat (X_k) (Y_k)) ^ (-((n_k - 1 : ℝ) / 2))` under `M_0` when `p_k` stays bounded
and `n_k → ∞`. -/
theorem tight_residualRatioStat_neg_half_pow_null
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 < M ∧ ∀ᶠ k in atTop, P.real {ω | M ≤
      (residualRatioStat (XSeq k) (YSeq k ω)) ^ (-(((Fintype.card (ιSeq k) : ℝ) - 1) / 2))} ≤
      ε := fun ε hε ↦ by
  set M : ℝ := Real.exp (max 1 (2 * 2 * ((C : ℝ) + 1) / ε))
  have hM1 : 1 < M := Real.one_lt_exp_iff.mpr (by positivity)
  have hMC : 2 * (C : ℝ) / Real.log M ≤ ε / 2 :=
    by rw [Real.log_exp]; exact mul_div_max_le_half (by norm_num) hε
  exact ⟨M, hM1, eventually_tight_of_bound hp_bd hn_top (by norm_num) (Real.log_pos hM1) hε hMC _
    fun k hk ↦ measureReal_residualRatioStat_neg_half_pow_ge_le_null
      (hY k) (hX k) (h1 k) (hσ k) (h0 k) hk hM1⟩

/-- Limsup tail vanishing for `(residualRatioStat (X_k) (Y_k)) ^ (-((n_k - 1 : ℝ) / 2))` under
`M_0` with bounded `p_k` and `n_k → ∞`. -/
theorem tendsto_limsup_measureReal_residualRatioStat_neg_half_pow_null
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) :
    Tendsto (fun M : ℝ ↦ Filter.limsup (fun k ↦ P.real {ω | M ≤
      (residualRatioStat (XSeq k) (YSeq k ω)) ^ (-(((Fintype.card (ιSeq k) : ℝ) - 1) / 2))})
      atTop) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  let g : ℕ → Ω → ℝ := fun k ω ↦
    (residualRatioStat (XSeq k) (YSeq k ω)) ^ (-(((Fintype.card (ιSeq k) : ℝ) - 1) / 2))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, _, hM₀⟩ := tight_residualRatioStat_neg_half_pow_null XSeq βSeq σSeq YSeq
    hY hX h1 hσ h0 hp_bd hn_top (ε / 2) (by positivity)
  refine ⟨M₀, fun M hMM₀ ↦ ?_⟩
  have hls_nn : 0 ≤ Filter.limsup (fun k ↦ P.real {ω | M ≤ g k ω}) atTop :=
    Filter.le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
      ⟨1, eventually_map.mpr <| Eventually.of_forall fun _ ↦ measureReal_le_one⟩
  have hls_le : Filter.limsup (fun k ↦ P.real {ω | M ≤ g k ω}) atTop ≤ ε / 2 :=
    Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le atTop (fun _ ↦ measureReal_nonneg))
      (hM₀.mono fun k hk ↦ (measureReal_mono (s₁ := {ω | M ≤ g k ω}) (s₂ := {ω | M₀ ≤ g k ω})
        fun _ (h : M ≤ g k _) ↦ hMM₀.trans h).trans hk)
  change dist (Filter.limsup (fun k ↦ P.real {ω | M ≤ g k ω}) atTop) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hls_nn]; linarith only [hls_le, hε]

/-- Under `M_0`, when `p_k / n_k → 0` and `p_k → ∞`, `(n_k / p_k) * (1 - residualRatioStat
(X_k) (Y_k))` converges in probability to `1`. -/
theorem tendstoInMeasure_scaled_one_sub_residualRatioStat_null
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hp_top : Tendsto (fun k ↦ Fintype.card (κSeq k) - 1) atTop atTop)
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ((Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) * (1 - residualRatioStat (XSeq k) (YSeq k ω)))
      atTop (fun _ ↦ (1 : ℝ)) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  refine tendstoInMeasure_const_of_tendsto_measureReal fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by have := hcard k; omega) hp_top
  have hp_ev : ∀ᶠ k in atTop, 2 ≤ Fintype.card (κSeq k) :=
    (hp_top.eventually (eventually_ge_atTop 1)).mono fun _ h ↦ by omega
  have hratio_lim : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (ιSeq k) : ℝ) - 1)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hn_top))).inv₀ (by norm_num) :
      Tendsto (fun k ↦ (1 - (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ))⁻¹) atTop (𝓝 1))
    filter_upwards [hn_top.eventually (eventually_ge_atTop 2)] with k hk
    rw [one_sub_div (by exact_mod_cast (by omega : Fintype.card (ιSeq k) ≠ 0)), inv_div]
  have hdR_top := (tendsto_card_div_and_sub_top hp_ev hcard hn_top (by norm_num) hpn).2
  have hrate := cubic_pos_of_le (by positivity : 0 < δ / 3) (by linarith only [hδ1])
  have hbound_lim : Tendsto (fun k ↦ 2 * Real.exp (-((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) *
        ((δ / 3) ^ 2 / 2 - (δ / 3) ^ 3 / 3) / 2) +
      2 * Real.exp (-((Fintype.card (ιSeq k) - Fintype.card (κSeq k) : ℕ) : ℝ) *
        ((δ / 3) ^ 2 / 2 - (δ / 3) ^ 3 / 3) / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_two_mul_exp_neg (tendsto_natCast_atTop_atTop.comp hp_top) hrate
      (by norm_num)).add (tendsto_two_mul_exp_neg (tendsto_natCast_atTop_atTop.comp hdR_top)
        hrate (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hratio_lim.eventually (Metric.ball_mem_nhds 1 hδ0),
    hratio_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hp_ev, hn_top.eventually (eventually_ge_atTop 2)] with k hk1 hk2 hpk hnk
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_scaled_one_sub_residualRatioStat_eps_le_null (hY k) (hX k) (h1 k) (hσ k) (h0 k)
      hpk (hcard k) hδ0.le hδ1)
  by_contra hnot; simp only [Set.mem_ofPred_eq, not_or, not_lt] at hnot hω
  set S := ((Fintype.card (ιSeq k) : ℝ) - 1) * (1 - residualRatioStat (XSeq k) (YSeq k ω)) /
    ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)
  set R := (Fintype.card (ιSeq k) : ℝ) / ((Fintype.card (ιSeq k) : ℝ) - 1)
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ) := by exact_mod_cast hnk
  have hprod : ((Fintype.card (ιSeq k) : ℝ) / ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) *
      (1 - residualRatioStat (XSeq k) (YSeq k ω)) = R * S := by
    dsimp [R, S]; field_simp [show (Fintype.card (ιSeq k) : ℝ) - 1 ≠ 0 by linarith only [hn_ge2]]
  have hdiff : |R * S - 1| ≤ R * |S - 1| + |R - 1| := by
    rw [show R * S - 1 = R * (S - 1) + (R - 1) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg
      (div_nonneg (Nat.cast_nonneg _) (by linarith only [hn_ge2]))])
  have hS : |S - 1| ≤ δ :=
    abs_sub_le_iff.mpr ⟨by linarith only [hnot.2], by linarith only [hnot.1]⟩
  have h3 := add_le_add (mul_le_mul hk2.le hS (abs_nonneg _) (by positivity))
    (Real.dist_eq _ _ ▸ hk1).le
  rw [hprod] at hω; linarith only [hω, hdiff, h3, min_le_left (ε / 4) (1 / 2), hε]

/-- Specialization of `tendstoInMeasure_scaled_one_sub_residualRatioStat_null` to
`nullModelLaw`. -/
theorem tendstoInMeasure_scaled_one_sub_residualRatioStat_nullModel
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (nullModelLaw (ιSeq k) (αSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hp_top : Tendsto (fun k ↦ Fintype.card (κSeq k) - 1) atTop atTop)
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ((Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) * (1 - residualRatioStat (XSeq k) (YSeq k ω)))
      atTop (fun _ ↦ (1 : ℝ)) := by
  choose βSeq hβ using fun k ↦
    exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) (αSeq k) (σSeq k)
  exact tendstoInMeasure_scaled_one_sub_residualRatioStat_null XSeq βSeq σSeq YSeq
    (fun k ↦ (hβ k).1 ▸ hY k) hX h1 hσ (fun k ↦ (hβ k).2.1) hcard hp_top hpn

end SeqTightness

end FiniteSampleBounds


/-! ### Section 4: Asymptotic Limits of `residualRatioStat` (`\label{AdistrBp0}`) -/

section LemmaOne

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section LemmaOneSeq

variable {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]

private lemma tendstoInMeasure_residualRatioStat_of_exp_bound
    {XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ} {βSeq : ∀ k, κSeq k → ℝ} {σSeq : ℕ → ℝ}
    {YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k)}
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
    (hdR_top : Tendsto (fun k ↦ Fintype.card (ιSeq k) - Fintype.card (κSeq k)) atTop atTop)
    {δ c_lim : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ))
    (targetSeq : ℕ → ℝ) (htarget : Tendsto targetSeq atTop (𝓝 c_lim))
    (midSeq : ℝ → ℕ → ℝ) (hmid : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 / 2 → Tendsto (midSeq ε') atTop (𝓝 0))
    (hbd : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 / 2 → ∀ᶠ k in atTop,
      P.real {ω | ε' ≤ |residualRatioStat (XSeq k) (YSeq k ω) -
          targetSeq k * (1 + noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k))⁻¹|} ≤
        2 * Real.exp (-((Fintype.card (ιSeq k) - Fintype.card (κSeq k) : ℕ) : ℝ) *
            ((ε' / 4) ^ 2 / 2 - (ε' / 4) ^ 3 / 3) / 2) + midSeq ε' k +
          2 * Real.exp (-((Fintype.card (ιSeq k) : ℝ) * ε' ^ 2) /
            (128 * (noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k) + 1)))) :
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω))
      atTop (fun _ ↦ c_lim * (1 + δ)⁻¹) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  refine tendstoInMeasure_const_of_tendsto_measureReal fun ε hε ↦ ?_
  set ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hlim_target :=
    htarget.mul ((tendsto_const_nhds (x := (1 : ℝ)).add hδ).inv₀ (by linarith only [hδ0]))
  have hbound_lim : Tendsto (fun k ↦ 2 * Real.exp (-((Fintype.card (ιSeq k) -
      Fintype.card (κSeq k) : ℕ) : ℝ) * ((ε' / 4) ^ 2 / 2 - (ε' / 4) ^ 3 / 3) / 2) +
        midSeq ε' k + 2 * Real.exp (-((Fintype.card (ιSeq k) : ℝ) * ε' ^ 2) /
          (128 * (δ + 2)))) atTop (𝓝 0) := by
    have h1 := tendsto_two_mul_exp_neg (tendsto_natCast_atTop_atTop.comp hdR_top)
      (cubic_pos_of_le (by positivity : 0 < ε' / 4) (by linarith only [hε'1])) (d₀ := 2)
      (by norm_num)
    have h3 : Tendsto (fun k ↦ 2 * Real.exp (-((Fintype.card (ιSeq k) : ℝ) * ε' ^ 2) /
        (128 * (δ + 2)))) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using tendsto_two_mul_exp_neg
        (tendsto_natCast_atTop_atTop.comp hn_top) (by positivity)
        (by linarith only [hδ0] : 0 < 128 * (δ + 2))
    simpa using (h1.add (hmid ε' hε'0 hε'1)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hlim_target.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2)),
    hδ.eventually (Iic_mem_nhds (lt_add_one δ)), hbd ε' hε'0 hε'1] with k hk_close hk_δ hk_bd
  have hsub : {ω | ε ≤ |residualRatioStat (XSeq k) (YSeq k ω) - c_lim * (1 + δ)⁻¹|} ⊆
      {ω | ε' ≤ |residualRatioStat (XSeq k) (YSeq k ω) -
        targetSeq k * (1 + noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k))⁻¹|} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith only [hω, abs_sub_le (residualRatioStat (XSeq k) (YSeq k ω))
        (targetSeq k * (1 + noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k))⁻¹)
        (c_lim * (1 + δ)⁻¹), (Real.dist_eq _ _ ▸ hk_close).le, min_le_left (ε / 2) (1 / 2)]
  refine (measureReal_mono hsub).trans (hk_bd.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))))
  have hd1 : 0 < 128 * (noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k) + 1) :=
    by linarith only [noncentralityPseudoDistance_nonneg (hX k) (h1 k) (βSeq k) (σSeq k)]
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hd1 (by linarith only [hk_δ]))

/-- **Lemma 1(i) (`0 ≤ b < 1`)**: when `p_k ≥ 1`, `p_k + 2 ≤ n_k`, `p_k / n_k → 0`, `σ_k > 0`,
`X_k` has full column rank with intercept column in range, and
`noncentralityPseudoDistance (X_k) (β_k) (σ_k) → δ`, `residualRatioStat (X_k) (Y_k)` converges
in probability to `(1 + δ)⁻¹`. -/
theorem tendstoInMeasure_residualRatioStat_sublinear
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω))
      atTop (fun _ ↦ (1 + δ)⁻¹) := by
  have hne : ∀ k, Nonempty (ιSeq k) :=
    fun k ↦ Fintype.card_pos_iff.mp (by have := hp k; have := hcard k; omega)
  have hinv_n : Tendsto (fun k ↦ (1 : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpn (fun _ ↦ by positivity)
      fun k ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast (show 1 ≤ Fintype.card (κSeq k) - 1 by have := hp k; omega))
        (Nat.cast_nonneg _)
  have hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      let ⟨k₀, hk₀⟩ := (hinv_n.eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / ((max b 1 : ℕ) : ℝ)))).exists_forall_of_atTop
      ⟨k₀, fun k hk ↦ by
        have hlt := hk₀ k hk
        rw [one_div, one_div, inv_lt_inv₀
          (Nat.cast_pos.mpr (by have := hp k; have := hcard k; omega)) (by positivity)] at hlt
        exact le_trans (le_max_left b 1) (by exact_mod_cast hlt.le)⟩
  obtain ⟨hkn, hdR_top⟩ :=
    tendsto_card_div_and_sub_top (Eventually.of_forall hp) hcard hn_top (by norm_num) hpn
  simpa only [one_mul] using tendstoInMeasure_residualRatioStat_of_exp_bound hY hX h1 hn_top
    hdR_top hδ0 hδ (fun _ ↦ (1 : ℝ)) tendsto_const_nhds
    (fun ε' k ↦ 4 * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (ε' * (Fintype.card (ιSeq k) : ℝ)))
    (fun ε' _ _ ↦ by
      rw [show (fun k ↦ 4 * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
          (ε' * (Fintype.card (ιSeq k) : ℝ))) = fun k ↦ (4 / ε') *
          (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (Fintype.card (ιSeq k) : ℝ)) by ext k; ring]
      simpa using tendsto_const_nhds.mul hpn)
    (fun ε' hε'0 hε'1 ↦ by
      filter_upwards [hkn.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε' / 4))] with k hk
      let _ := hne k; simpa only [one_mul] using measureReal_abs_residualRatioStat_sub_inv_le
        (hY k) (hX k) (h1 k) (hσ k).ne' (hcard k) hε'0 hε'1 hk)

/-- Specialization of `tendstoInMeasure_residualRatioStat_sublinear` to `nullModelLaw`. -/
theorem tendstoInMeasure_residualRatioStat_sublinear_null
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (nullModelLaw (ιSeq k) (αSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω)) atTop (fun _ ↦ 1) := by
  choose βSeq hβ using fun k ↦
    exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) (αSeq k) (σSeq k)
  simpa using tendstoInMeasure_residualRatioStat_sublinear XSeq βSeq σSeq YSeq
    (fun k ↦ (hβ k).1 ▸ hY k) hX h1 hσ hp hcard hpn (le_refl 0)
    (by simp only [fun k ↦ (hβ k).2.2]; exact tendsto_const_nhds)

/-- **Lemma 1(ii) (`b = 1`)**: when `p_k + 2 ≤ n_k`, `n_k → ∞`, `n_k / p_k → r` with `1 < r`,
`σ_k > 0`, `X_k` has full column rank with intercept column in range, and
`noncentralityPseudoDistance (X_k) (β_k) (σ_k) → δ`, `residualRatioStat (X_k) (Y_k)` converges
in probability to `(1 - 1 / r) * (1 + δ)⁻¹`. -/
theorem tendstoInMeasure_residualRatioStat_proportional
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) {r : ℝ} (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω))
      atTop (fun _ ↦ (1 - 1 / r) * (1 + δ)⁻¹) := by
  have hne : ∀ k, Nonempty (ιSeq k) :=
    fun k ↦ Fintype.card_pos_iff.mp (by have := hcard k; omega)
  have hr0 : 0 < r := by linarith only [hr]
  have hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 (1 / r)) := by
    rw [← inv_eq_one_div]; exact (hnp.inv₀ hr0.ne').congr fun k ↦ by rw [inv_div]
  have hp_ev : ∀ᶠ k in atTop, 2 ≤ Fintype.card (κSeq k) :=
    (hnp.eventually (Ioi_mem_nhds hr0)).mono fun k hk ↦ by
      have hne0 : ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≠ 0 :=
        fun h0 ↦ by rw [h0, div_zero] at hk; exact lt_irrefl 0 hk
      have h1p : 1 ≤ Fintype.card (κSeq k) - 1 := Nat.pos_of_ne_zero (by exact_mod_cast hne0)
      omega
  have hp_top : Tendsto (fun k ↦ Fintype.card (κSeq k) - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    have hle := hpn.eventually (Ici_mem_nhds
      (by rw [div_lt_div_iff₀ (by positivity) hr0]; linarith only [hr0] : 1 / (2 * r) < 1 / r))
    obtain ⟨k₀, hk₀⟩ := (hle.and ((tendsto_natCast_atTop_atTop.comp hn_top).eventually
      (eventually_ge_atTop (2 * r * (b : ℝ))))).exists_forall_of_atTop
    refine ⟨k₀, fun k hk ↦ ?_⟩
    have h1 := (div_le_div_iff₀ (by positivity)
      (Nat.cast_pos.mpr (by have := hcard k; omega) : (0 : ℝ) < _)).mp (hk₀ k hk).1
    have h2 : 2 * r * (b : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ) := by simpa using (hk₀ k hk).2
    exact_mod_cast le_of_mul_le_mul_left (h2.trans (by linarith only [h1] :
      (Fintype.card (ιSeq k) : ℝ) ≤ 2 * r * ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)))
      (by positivity : 0 < 2 * r)
  have hdR_top :=
    (tendsto_card_div_and_sub_top hp_ev hcard hn_top ((div_lt_one hr0).mpr hr) hpn).2
  exact tendstoInMeasure_residualRatioStat_of_exp_bound hY hX h1 hn_top hdR_top hδ0 hδ
    (fun k ↦ 1 - ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (Fintype.card (ιSeq k) : ℝ))
    (tendsto_const_nhds.sub hpn)
    (fun ε' k ↦ 2 * Real.exp (-((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) *
      ((ε' / 4) ^ 2 / 2 - (ε' / 4) ^ 3 / 3) / 2))
    (fun ε' hε'0 hε'1 ↦ tendsto_two_mul_exp_neg (tendsto_natCast_atTop_atTop.comp hp_top)
      (cubic_pos_of_le (by positivity : 0 < ε' / 4) (by linarith only [hε'1])) (by norm_num))
    (fun ε' hε'0 hε'1 ↦ by
      filter_upwards [hp_ev,
        (tendsto_natCast_atTop_atTop.comp hn_top).eventually (eventually_ge_atTop (4 / ε'))]
        with k hpk hk_n
      let _ := hne k; exact measureReal_abs_residualRatioStat_sub_le (hY k) (hX k) (h1 k)
        (hσ k).ne' hpk (hcard k) hε'0 hε'1 hk_n)

/-- Variant of `tendstoInMeasure_residualRatioStat_proportional` assuming `p_k → ∞`. -/
theorem tendstoInMeasure_residualRatioStat_proportional_of_tendsto_p
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hp_top : Tendsto (fun k ↦ Fintype.card (κSeq k) - 1) atTop atTop) {r : ℝ} (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω))
      atTop (fun _ ↦ (1 - 1 / r) * (1 + δ)⁻¹) :=
  tendstoInMeasure_residualRatioStat_proportional XSeq βSeq σSeq YSeq hY hX h1 hσ hcard
    (tendsto_atTop_mono (fun k ↦ by have := hcard k; omega) hp_top) hr hnp hδ0 hδ

/-- Specialization of `tendstoInMeasure_residualRatioStat_proportional` to `nullModelLaw`. -/
theorem tendstoInMeasure_residualRatioStat_proportional_null
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (nullModelLaw (ιSeq k) (αSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hcard : ∀ k, Fintype.card (κSeq k) < Fintype.card (ιSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) {r : ℝ} (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (Fintype.card (ιSeq k) : ℝ) /
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r)) :
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω))
      atTop (fun _ ↦ 1 - 1 / r) := by
  choose βSeq hβ using fun k ↦
    exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) (αSeq k) (σSeq k)
  simpa using tendstoInMeasure_residualRatioStat_proportional XSeq βSeq σSeq YSeq
    (fun k ↦ (hβ k).1 ▸ hY k) hX h1 hσ hcard hn_top hr hnp (le_refl 0)
    (by simp only [fun k ↦ (hβ k).2.2]; exact tendsto_const_nhds)

end LemmaOneSeq

/-- Specialization of `tendstoInMeasure_residualRatioStat_sublinear` to `seqMeasure`. -/
theorem tendstoInMeasure_residualRatioStat_sublinear_seqMeasure
    (nSeq : ℕ → ℕ) {κSeq : ℕ → Type*} [∀ k, Fintype (κSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (Fin (nSeq k)) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hp : ∀ k, 2 ≤ Fintype.card (κSeq k)) (hcard : ∀ k, Fintype.card (κSeq k) < nSeq k)
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    TendstoInMeasure (seqMeasure nSeq XSeq βSeq σSeq)
      (fun k ω ↦ residualRatioStat (XSeq k) (ω k)) atTop (fun _ ↦ (1 + δ)⁻¹) :=
  tendstoInMeasure_residualRatioStat_sublinear (ιSeq := fun k ↦ Fin (nSeq k)) XSeq βSeq σSeq _
    (hasLaw_eval_seqMeasure nSeq XSeq βSeq σSeq) hX h1 hσ hp
    (fun k ↦ by simpa using hcard k) (by simpa using hpn) hδ0 hδ

/-- Specialization of `tendstoInMeasure_residualRatioStat_proportional` to `seqMeasure`. -/
theorem tendstoInMeasure_residualRatioStat_proportional_seqMeasure
    (nSeq : ℕ → ℕ) {κSeq : ℕ → Type*} [∀ k, Fintype (κSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (Fin (nSeq k)) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hcard : ∀ k, Fintype.card (κSeq k) < nSeq k) (hn_top : Tendsto nSeq atTop atTop)
    {r : ℝ} (hr : 1 < r)
    (hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ)) atTop (𝓝 r))
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    TendstoInMeasure (seqMeasure nSeq XSeq βSeq σSeq)
      (fun k ω ↦ residualRatioStat (XSeq k) (ω k)) atTop (fun _ ↦ (1 - 1 / r) * (1 + δ)⁻¹) :=
  tendstoInMeasure_residualRatioStat_proportional (ιSeq := fun k ↦ Fin (nSeq k)) XSeq βSeq σSeq _
    (hasLaw_eval_seqMeasure nSeq XSeq βSeq σSeq) hX h1 hσ
    (fun k ↦ by simpa using hcard k) (by simpa using hn_top) hr (by simpa using hnp) hδ0 hδ

end LemmaOne

/-! ### Section 5: Discrepancy 1 Counterexamples (`paperPseudoDistance`) -/

section DiscrepancyOne

private lemma canonical_design_full_rank (nSeq pSeq : ℕ → ℕ) (hpn : ∀ k, pSeq k + 1 ≤ nSeq k) :
    ∀ k, Function.Injective (canonicalDesignMatrix (nSeq k) (pSeq k)).mulVec ∧
      onesVec (Fin (nSeq k)) ∈ designSubspace (canonicalDesignMatrix (nSeq k) (pSeq k)) :=
  fun k ↦ ⟨injective_mulVec_canonicalDesignMatrix (hpn k),
    onesVec_mem_designSubspace_canonicalDesignMatrix _ _⟩

private lemma noncentrality_canonical_sqrt_tendsto_one (nSeq pSeq : ℕ → ℕ)
    (hp : ∀ k, 1 ≤ pSeq k) (hpn : ∀ k, pSeq k + 1 ≤ nSeq k) (hn_top : Tendsto nSeq atTop atTop) :
    Tendsto (fun k ↦ noncentralityPseudoDistance (canonicalDesignMatrix (nSeq k) (pSeq k))
      (canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))) 1) atTop (𝓝 1) ∧
    Tendsto (fun k ↦ paperPseudoDistance (canonicalDesignMatrix (nSeq k) (pSeq k))
      (canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))) 1) atTop (𝓝 (1 / 2)) := by
  have heq : ∀ k, noncentralityPseudoDistance (canonicalDesignMatrix (nSeq k) (pSeq k))
      (canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))) 1 = 1 - 1 / (nSeq k : ℝ) := fun k ↦ by
    have hn : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (by have := hp k; have := hpn k; omega)
    rw [noncentralityPseudoDistance_canonicalDesignMatrix_canonicalBeta (hp k) (hpn k),
      Real.sq_sqrt hn.le]; field_simp [hn.ne']
  have hlim : Tendsto (fun k ↦ noncentralityPseudoDistance (canonicalDesignMatrix (nSeq k)
      (pSeq k)) (canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))) 1) atTop (𝓝 1) := by
    simp_rw [heq]; simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top))
  refine ⟨hlim, ?_⟩
  simp_rw [show ∀ k, paperPseudoDistance (canonicalDesignMatrix (nSeq k) (pSeq k))
      (canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))) 1 = noncentralityPseudoDistance
        (canonicalDesignMatrix (nSeq k) (pSeq k))
        (canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))) 1 / 2 from
    fun k ↦ by rw [noncentralityPseudoDistance_eq_two_mul_paperPseudoDistance]; ring]
  simpa using hlim.div_const 2

/-- Explicit genuine-carrier counterexample in the `b = 0` regime showing `paperPseudoDistance →
1 / 2` while `residualRatioStat → 1 / 2 ≠ 2 / 3 = (1 + 1 / 2)⁻¹`. -/
theorem discrepancy1_sublinear_counterexample :
    let nSeq : ℕ → ℕ := fun k ↦ k + 3
    let pSeq : ℕ → ℕ := fun _ ↦ 1
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let βSeq : ∀ k, Fin (pSeq k + 1) → ℝ :=
      fun k ↦ canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))
    let σSeq : ℕ → ℝ := fun _ ↦ 1
    let P := seqMeasure nSeq XSeq βSeq σSeq
    (∀ k, Function.Injective (XSeq k).mulVec ∧
      onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) ∧
    Tendsto (fun k ↦ (pSeq k : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ paperPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 (1 / 2)) ∧
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (ω k)) atTop (fun _ ↦ (1 / 2 : ℝ)) ∧
    ¬ TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (ω k)) atTop
        (fun _ ↦ (1 + (1 / 2 : ℝ))⁻¹) := by
  intro nSeq pSeq XSeq βSeq σSeq P
  have hfull := canonical_design_full_rank nSeq pSeq (fun k ↦ by dsimp [nSeq, pSeq]; omega)
  have hn_top : Tendsto nSeq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [nSeq]; omega) (tendsto_add_atTop_nat 3)
  have hpn : Tendsto (fun k ↦ (pSeq k : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0) := by
    simpa [pSeq, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
  obtain ⟨hnonc, hpaper⟩ := noncentrality_canonical_sqrt_tendsto_one nSeq pSeq
    (fun _ ↦ by simp [pSeq]) (fun k ↦ by dsimp [nSeq, pSeq]; omega) hn_top
  have hres : TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (ω k))
      atTop (fun _ ↦ (1 / 2 : ℝ)) := by
    have h := tendstoInMeasure_residualRatioStat_sublinear_seqMeasure
      (κSeq := fun k ↦ Fin (pSeq k + 1)) nSeq XSeq βSeq σSeq (fun k ↦ (hfull k).1)
      (fun k ↦ (hfull k).2) (fun _ ↦ zero_lt_one) (fun k ↦ by simp [pSeq])
      (fun _ ↦ by simp [pSeq, nSeq])
      (by simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hpn) zero_le_one hnonc
    norm_num at h; exact h
  refine ⟨hfull, hpn, hpaper, hres, not_tendstoInMeasure_const_of_ne hres (by norm_num)⟩

/-- Explicit genuine-carrier counterexample in the `b = 1`, `r = 2` regime showing
`paperPseudoDistance → 1 / 2` while
`residualRatioStat → 1 / 4 ≠ 1 / 3 = (1 - 1 / 2) * (1 + 1 / 2)⁻¹`. -/
theorem discrepancy1_proportional_counterexample :
    let nSeq : ℕ → ℕ := fun k ↦ 2 * (k + 2)
    let pSeq : ℕ → ℕ := fun k ↦ k + 2
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let βSeq : ∀ k, Fin (pSeq k + 1) → ℝ :=
      fun k ↦ canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))
    let σSeq : ℕ → ℝ := fun _ ↦ 1
    let P := seqMeasure nSeq XSeq βSeq σSeq
    (∀ k, Function.Injective (XSeq k).mulVec ∧
      onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k)) ∧
    Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 2) ∧
    Tendsto (fun k ↦ paperPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 (1 / 2)) ∧
    TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (ω k)) atTop (fun _ ↦ (1 / 4 : ℝ)) ∧
    ¬ TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (ω k)) atTop
        (fun _ ↦ (1 - 1 / 2 : ℝ) * (1 + (1 / 2 : ℝ))⁻¹) := by
  intro nSeq pSeq XSeq βSeq σSeq P
  have hfull := canonical_design_full_rank nSeq pSeq (fun k ↦ by dsimp [nSeq, pSeq]; omega)
  have hnp : Tendsto (fun k ↦ (nSeq k : ℝ) / (pSeq k : ℝ)) atTop (𝓝 2) := by
    simp_rw [show ∀ k, (nSeq k : ℝ) / (pSeq k : ℝ) = 2 from fun k ↦ by
      have : (pSeq k : ℝ) ≠ 0 := by dsimp [pSeq]; positivity
      dsimp [nSeq, pSeq]; push_cast; field_simp]
    exact tendsto_const_nhds
  have hn_top : Tendsto nSeq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [nSeq]; omega) (tendsto_add_atTop_nat 2)
  obtain ⟨hnonc, hpaper⟩ := noncentrality_canonical_sqrt_tendsto_one nSeq pSeq
    (fun k ↦ by dsimp [pSeq]; omega) (fun k ↦ by dsimp [nSeq, pSeq]; omega) hn_top
  have hres : TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (ω k))
      atTop (fun _ ↦ (1 / 4 : ℝ)) := by
    have h := tendstoInMeasure_residualRatioStat_proportional_seqMeasure
      (κSeq := fun k ↦ Fin (pSeq k + 1)) nSeq XSeq βSeq σSeq (fun k ↦ (hfull k).1)
      (fun k ↦ (hfull k).2) (fun _ ↦ zero_lt_one) (fun k ↦ by simp [pSeq, nSeq]; omega) hn_top
      (by norm_num : (1 : ℝ) < 2) (by simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hnp)
      zero_le_one hnonc
    norm_num at h; exact h
  refine ⟨hfull, hnp, hpaper, hres, not_tendstoInMeasure_const_of_ne hres (by norm_num)⟩

end DiscrepancyOne

end Papers.arxiv_2505_11705

end
