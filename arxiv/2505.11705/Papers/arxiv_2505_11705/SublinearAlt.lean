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


public import Papers.arxiv_2505_11705.SublinearNull
public import Papers.arxiv_2505_11705.ResidualRatioAsymptotics
public import Papers.arxiv_2505_11705.SublinearBounds
public import Papers.arxiv_2505_11705.BoundariesAndPosterior

/-!
# Sublinear-Regime Bounded-`p` Inconsistency, Alternative Consistency, and Witness

Bounded-`p` null inconsistency for class $\mathcal{R}$, `bayesFactorCG` (Corollary 1), and
`bayesFactorLiangUnscaled`, sublinear alternative-model consistency for all consistent Bayes factors
(Theorem 1(iii) `\label{asymptoticLRM0b0}`), and a joint growing-`p` canonical non-vacuity witness,
proved under standard Lean axioms for `arXiv:2505.11705v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_11705


/-! ### Section 4: Bounded-`p` Null Inconsistency and Tightness -/

section BoundedPNullInconsistency

private lemma robustNullBaseline_antitone_p {a d : ℝ} {p C : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hpC : p ≤ C) : robustNullBaseline a d C ≤ robustNullBaseline a d p := by
  have hint : ∀ m : ℕ, IntegrableOn (fun g : ℝ ↦ (1 + g) ^ (-((m : ℝ) / 2)) *
      (g + d) ^ (-(a + 1))) (Set.Ioi 0) := fun m ↦ by
    refine (integrableOn_add_rpow_Ioi_of_lt (a := -(a + 1)) (m := d) (by linarith only [ha])
      (by linarith only [hd])).mono'
        ((Measurable.stronglyMeasurable (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hg0]) _)
      (Real.rpow_nonneg (by linarith only [hg0, hd]) _)), mul_comm]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith only [hg0, hd]) _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hg0])
        (neg_nonpos.mpr (by positivity)))
  rw [robustNullBaseline_def, robustNullBaseline_def]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint C) (hint p) measurableSet_Ioi
    fun g hg ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [mem_Ioi.mp hg])
      (by linarith only [(by exact_mod_cast hpC : (p : ℝ) ≤ (C : ℝ))]))
      (Real.rpow_nonneg (by linarith only [mem_Ioi.mp hg, hd]) _)) (by positivity)

private lemma one_sub_le_half_of_mul_lt {n K b : ℝ} (hn : 0 < n) (hnK : 2 * K ≤ n)
    (hlt : n * (1 - b) < K) : 1 - b ≤ 1 / 2 := by
  have h1' := (le_div_iff₀' hn).mpr hlt.le
  have h2' : K / n ≤ 1 / 2 := by rw [div_le_iff₀ hn]; linarith only [hnK]
  linarith only [h1', h2']

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)] [∀ k, Nonempty (ιSeq k)]

/-- Under `M_0` with bounded `p_k ≤ C` and `n_k → ∞`, any robust Bayes factor in class `ℛ`
(`ρ_k = d / (d + n_k)`) fails to converge in measure to `0`. -/
theorem not_isConsistentUnderNull_bayesFactorRobust_classR {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) :
    ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorRobust a d
      (d / (d + (Fintype.card (ιSeq k) : ℝ))) (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨K, _, htight⟩ := tight_card_mul_one_sub_residualRatioStat_null XSeq βSeq σSeq YSeq
    hY hX h1 hσ h0 hp_bd hn_top (1 / 2) (by norm_num)
  set ε₀ : ℝ := robustNullBaseline a d C
  refine not_isConsistentUnderNull_of_frequently_measureReal (robustNullBaseline_pos C ha hd)
    (by norm_num : (0 : ℝ) < 1 / 2) (Filter.Eventually.frequently ?_)
  filter_upwards [htight, hn_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp hn_top).eventually (eventually_ge_atTop (2 * K))] with
    k hk_tight hn1 hnK
  have hn_pos : (0 : ℝ) < (Fintype.card (ιSeq k) : ℝ) := by exact_mod_cast hn1
  dsimp only [Function.comp_apply] at hnK
  have h1m := one_sub_le_measureReal_of_union_univ (P := P)
    (E := {ω | K ≤ (Fintype.card (ιSeq k) : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω))})
    (A := {ω | ε₀ ≤ |bayesFactorRobust a d (d / (d + (Fintype.card (ιSeq k) : ℝ)))
      (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)
      (residualRatioStat (XSeq k) (YSeq k ω))|}) fun ω _ ↦ by
    by_cases hlt : K ≤ (Fintype.card (ιSeq k) : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω))
    · exact Or.inl hlt
    · push Not at hlt
      have h1b := one_sub_le_half_of_mul_lt hn_pos hnK hlt
      have hbf := (robustNullBaseline_antitone_p ha hd (hp_bd k)).trans
        (robustNullBaseline_le_bayesFactorRobust ha hd hn1 (by linarith only [h1b])
          (residualRatioStat_le_one (hX k) (h1 k) (YSeq k ω)))
      exact Or.inr (hbf.trans (le_abs_self _))
  linarith only [hk_tight, h1m]

/-- Under `M_0` with bounded `p_k ≤ C` and `n_k → ∞`, any robust Bayes factor in class `ℛ`
(`ρ_k = d / (d + n_k)`) remains bounded in probability (`¬ TendstoInProbToInfty`). -/
theorem not_tendstoInProbToInfty_bayesFactorRobust_classR {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
      (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) :
    ¬ TendstoInProbToInfty P (fun k ω ↦ bayesFactorRobust a d
      (d / (d + (Fintype.card (ιSeq k) : ℝ))) (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) atTop := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨K, _, htight_K⟩ := tight_card_mul_one_sub_residualRatioStat_null XSeq βSeq σSeq YSeq
    hY hX h1 hσ h0 hp_bd hn_top (1 / 4) (by norm_num)
  obtain ⟨M, _, htight_M⟩ := tight_residualRatioStat_neg_half_pow_null XSeq βSeq σSeq YSeq
    hY hX h1 hσ h0 hp_bd hn_top (1 / 4) (by norm_num)
  set M₀ : ℝ := M * robustNullBaseline a d 0
  refine not_tendstoInProbToInfty_of_frequently_measureReal (M := M₀) (c := 1 / 2) (by norm_num)
    (Filter.Eventually.frequently ?_)
  filter_upwards [htight_K, htight_M, hn_top.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp hn_top).eventually (eventually_ge_atTop (2 * K))] with
    k hkK hkM hn1 hnK
  have hn_pos : (0 : ℝ) < (Fintype.card (ιSeq k) : ℝ) := by exact_mod_cast hn1
  dsimp only [Function.comp_apply] at hnK
  let E₁ : Set Ω :=
    {ω | K ≤ (Fintype.card (ιSeq k) : ℝ) * (1 - residualRatioStat (XSeq k) (YSeq k ω))}
  let E₂ : Set Ω :=
    {ω | M ≤ (residualRatioStat (XSeq k) (YSeq k ω)) ^ (-(((Fintype.card (ιSeq k) : ℝ) - 1) / 2))}
  have h1m := one_sub_le_measureReal_of_union_univ (P := P) (E := E₁ ∪ E₂)
    (A := {ω | bayesFactorRobust a d (d / (d + (Fintype.card (ιSeq k) : ℝ)))
      (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)
      (residualRatioStat (XSeq k) (YSeq k ω)) ≤ M₀}) fun ω _ ↦ by
    by_cases h1_k : ω ∈ E₁
    · exact Or.inl (Or.inl h1_k)
    · by_cases h2_k : ω ∈ E₂
      · exact Or.inl (Or.inr h2_k)
      · simp only [E₁, E₂, Set.mem_ofPred_eq, not_le] at h1_k h2_k
        have h1b := one_sub_le_half_of_mul_lt hn_pos hnK h1_k
        have hbf := bayesFactorRobust_le_rpow_mul_baseline (a := a) (d := d)
          (p := Fintype.card (κSeq k) - 1) ha hd hn1 (by linarith only [h1b])
          (residualRatioStat_le_one (hX k) (h1 k) (YSeq k ω))
        have hbase :=
          robustNullBaseline_antitone_p ha hd (Nat.zero_le (Fintype.card (κSeq k) - 1))
        exact Or.inr (hbf.trans (mul_le_mul h2_k.le hbase
          (robustNullBaseline_pos _ ha hd).le (by positivity)))
  have hE : P.real (E₁ ∪ E₂) ≤ 1 / 2 :=
    (measureReal_union_le E₁ E₂).trans (by linarith only [hkK, hkM])
  linarith only [h1m, hE]

section BoundedPCorollaries

variable (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
  (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
  (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
  (hX : ∀ k, Function.Injective (XSeq k).mulVec)
  (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
  (h0 : ∀ k, (designSubspace (XSeq k) ⊓ (interceptSubspace (ιSeq k))ᗮ).starProjection
    (WithLp.toLp 2 (XSeq k *ᵥ βSeq k)) = 0)
  {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
  (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
include XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp_bd hn_top

/-- Under `M_0` with bounded `p_k ≤ C` and `n_k → ∞`, `bayesFactorCG` is inconsistent under `M_0`
(derived from class `ℛ` at `a = 1, d = 1`). -/
theorem corollary1_not_isConsistentUnderNull_bayesFactorCG :
    ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorCG (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  simp_rw [← bayesFactorRobust_eq_bayesFactorCG]
  exact not_isConsistentUnderNull_bayesFactorRobust_classR zero_lt_one zero_lt_one
    XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp_bd hn_top

/-- Under `M_0` with bounded `p_k ≤ C` and `n_k → ∞`, `bayesFactorCG` remains bounded in
probability (`¬ TendstoInProbToInfty`). -/
theorem not_tendstoInProbToInfty_bayesFactorCG :
    ¬ TendstoInProbToInfty P (fun k ω ↦ bayesFactorCG (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) atTop := by
  simp_rw [← bayesFactorRobust_eq_bayesFactorCG]
  exact not_tendstoInProbToInfty_bayesFactorRobust_classR zero_lt_one zero_lt_one
    XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp_bd hn_top

/-- Under `M_0` with bounded `p_k ≤ C` and `n_k → ∞`, `bayesFactorLiangUnscaled` fails to
converge in measure to `0` (derived from class `ℛ` at `a = 1/2, d = 1`). -/
theorem not_isConsistentUnderNull_bayesFactorLiangUnscaled :
    ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorLiangUnscaled (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  simp_rw [← bayesFactorRobust_eq_bayesFactorLiangUnscaled]
  exact not_isConsistentUnderNull_bayesFactorRobust_classR (by norm_num) zero_lt_one
    XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp_bd hn_top

/-- Under `M_0` with bounded `p_k ≤ C` and `n_k → ∞`, `bayesFactorLiangUnscaled` remains bounded
in probability (`¬ TendstoInProbToInfty`), refuting the `+∞` limit claim in probability. -/
theorem not_tendstoInProbToInfty_bayesFactorLiangUnscaled :
    ¬ TendstoInProbToInfty P (fun k ω ↦ bayesFactorLiangUnscaled (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) atTop := by
  simp_rw [← bayesFactorRobust_eq_bayesFactorLiangUnscaled]
  exact not_tendstoInProbToInfty_bayesFactorRobust_classR (by norm_num) zero_lt_one
    XSeq βSeq σSeq YSeq hY hX h1 hσ h0 hp_bd hn_top

end BoundedPCorollaries

/-- Specialization of `not_isConsistentUnderNull_bayesFactorRobust_classR` and
`not_tendstoInProbToInfty_bayesFactorRobust_classR` to `nullModelLaw`. -/
theorem not_isConsistentUnderNull_and_not_infty_bayesFactorRobust_classR_nullModel
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ)
    (αSeq σSeq : ℕ → ℝ) (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (nullModelLaw (ιSeq k) (αSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, σSeq k ≠ 0)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C)
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop) :
    ¬ IsConsistentUnderNull P (fun k ω ↦ bayesFactorRobust a d
        (d / (d + (Fintype.card (ιSeq k) : ℝ))) (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      ¬ TendstoInProbToInfty P (fun k ω ↦ bayesFactorRobust a d
        (d / (d + (Fintype.card (ιSeq k) : ℝ))) (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) atTop := by
  choose βSeq hβ using fun k ↦
    exists_beta_nullModelLaw_eq_linearModelLaw (hX k) (h1 k) (αSeq k) (σSeq k)
  exact ⟨not_isConsistentUnderNull_bayesFactorRobust_classR ha hd XSeq βSeq σSeq YSeq
      (fun k ↦ (hβ k).1 ▸ hY k) hX h1 hσ (fun k ↦ (hβ k).2.1) hp_bd hn_top,
    not_tendstoInProbToInfty_bayesFactorRobust_classR ha hd XSeq βSeq σSeq YSeq
      (fun k ↦ (hβ k).1 ▸ hY k) hX h1 hσ (fun k ↦ (hβ k).2.1) hp_bd hn_top⟩

end BoundedPNullInconsistency

/-! ### Section 5: Sublinear Alternative-Model Consistency (`δ_k → δ > 0`) and Theorem 1(iii) -/

section SublinearAltConsistency

private lemma isConsistentUnderAlt_of_altScale_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
    [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
    (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
    (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
    (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
    (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
      (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ))
    (bf : ℕ → ℕ → ℝ → ℝ) (L : ℝ → ℕ → ℕ → ℝ)
    (hbf_ge : ∀ {c : ℝ}, 0 < c → c < 1 → ∀ᶠ k in atTop, ∀ {b : ℝ}, 0 < b → b ≤ c →
      L c (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1) ≤
        bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1) b)
    (hL : ∀ {c : ℝ}, 0 < c → c < 1 →
      Tendsto (fun k ↦ L c (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)) atTop atTop) :
    IsConsistentUnderAlt P (fun k ω ↦ bf (Fintype.card (ιSeq k)) (Fintype.card (κSeq k) - 1)
      (residualRatioStat (XSeq k) (YSeq k ω))) := by
  let _ : IsProbabilityMeasure P := (hY 0).isProbabilityMeasure
  obtain ⟨k₀, hk₀⟩ := (sublinear_dim_facts hp hcard hpn).2.2.2.1.exists_forall_of_atTop
  have hshift := tendstoInMeasure_residualRatioStat_sublinear
    (ιSeq := fun k ↦ ιSeq (k + k₀)) (κSeq := fun k ↦ κSeq (k + k₀))
    (fun k ↦ XSeq (k + k₀)) (fun k ↦ βSeq (k + k₀)) (fun k ↦ σSeq (k + k₀))
    (fun k ↦ YSeq (k + k₀)) (fun k ↦ hY (k + k₀)) (fun k ↦ hX (k + k₀)) (fun k ↦ h1 (k + k₀))
    (fun k ↦ hσ (k + k₀)) (fun k ↦ hp (k + k₀))
    (fun k ↦ by have := hk₀ (k + k₀) (by omega); have := hp (k + k₀); omega)
    ((tendsto_add_atTop_iff_nat k₀).mpr hpn) hδ0.le ((tendsto_add_atTop_iff_nat k₀).mpr hδ)
  have hb_lim : TendstoInMeasure P (fun k ω ↦ residualRatioStat (XSeq k) (YSeq k ω))
      atTop (fun _ ↦ (1 + δ)⁻¹) := by
    rw [tendstoInMeasure_iff_norm] at hshift ⊢
    exact fun ε hε ↦ (tendsto_add_atTop_iff_nat k₀).mp (hshift ε hε)
  set m : ℝ := (1 + δ)⁻¹; have hm0 : 0 < m := by positivity
  have hm1 : m < 1 := inv_lt_one_of_one_lt₀ (by linarith only [hδ0])
  set c : ℝ := (m + 1) / 2; have hc0 : 0 < c := by dsimp [c]; linarith only [hm0]
  have hc1 : c < 1 := by dsimp [c]; linarith only [hm1]
  set η : ℝ := min (m / 2) ((1 - m) / 2); have hη : 0 < η := lt_min (by positivity) (by linarith)
  rw [tendstoInMeasure_iff_norm] at hb_lim
  have hprob : Tendsto (fun k ↦ P.real {ω | η ≤ |residualRatioStat (XSeq k) (YSeq k ω) - m|})
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, Real.norm_eq_abs] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hb_lim η hη)
  rw [isConsistentUnderAlt_iff]; refine tendstoInProbToInfty_of_tendsto_measureReal fun M ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprob
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hbf_ge hc0 hc1, (hL hc0 hc1).eventually (eventually_gt_atTop M)] with k hge hLM
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hb_sub := abs_sub_lt_iff.mp hlt
  have hb0 : 0 < residualRatioStat (XSeq k) (YSeq k ω) :=
    by linarith only [hb_sub.2, min_le_left (m / 2) ((1 - m) / 2), hm0]
  have hbc : residualRatioStat (XSeq k) (YSeq k ω) ≤ c := by
    dsimp [c]; linarith only [hb_sub.1, min_le_right (m / 2) ((1 - m) / 2)]
  linarith only [hω, hge hb0 hbc, hLM]

private lemma tendsto_atTop_ratio_alt_lower {nSeq pSeq : ℕ → ℕ} {A c : ℝ} (hA : 0 < A)
    (hc0 : 0 < c) (hc1 : c < 1) (hp : ∀ k, 1 ≤ pSeq k) (hn : ∀ k, 1 ≤ nSeq k)
    (hpn : Tendsto (fun k ↦ (pSeq k : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0))
    (hn_top : Tendsto nSeq atTop atTop) {D : ℕ → ℝ} (hD1 : ∀ᶠ k in atTop, 1 ≤ D k)
    (hD_le : ∀ᶠ k in atTop, D k ≤ 4 * (nSeq k : ℝ) / ((pSeq k : ℝ) + 1)) :
    Tendsto (fun k ↦ A * D k ^ (-((pSeq k : ℝ) / 2)) *
      (2 / (1 + c)) ^ (((nSeq k : ℝ) - 1) / 2)) atTop atTop := by
  set ρ : ℝ := Real.log (2 / (1 + c)) / 2
  have hρ : 0 < ρ := div_pos
    (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hc1]))) (by norm_num)
  have hexp_lim : Tendsto (fun k ↦ A * Real.exp ((ρ / 4) * (nSeq k : ℝ))) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop
      (by positivity : 0 < ρ / 4))).const_mul_atTop hA)
  refine tendsto_atTop_mono' atTop ?_ hexp_lim
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt ((pSeq k : ℝ) / (nSeq k : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hpn
  filter_upwards [hD1, hD_le, hn_top.eventually (eventually_ge_atTop 2),
    hsqrt_lim.eventually (Iic_mem_nhds (by positivity : 0 < ρ / 8))] with k hkD1 hkD hnk hsq
  have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := by exact_mod_cast hn k
  have hp_pos : (0 : ℝ) < (pSeq k : ℝ) := by exact_mod_cast hp k
  have hD_pos : 0 < D k := by linarith only [hkD1]
  have hlog_D : ((pSeq k : ℝ) / 2) * Real.log (D k) ≤ (ρ / 4) * (nSeq k : ℝ) := by
    have h1 := log_le_two_sqrt hD_pos
    have h2 : Real.sqrt (D k) ≤ Real.sqrt (4 * (nSeq k : ℝ) / (pSeq k : ℝ)) :=
      Real.sqrt_le_sqrt (hkD.trans (div_le_div_of_nonneg_left (by positivity) hp_pos
        (by linarith only [hp_pos])))
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h3 : (pSeq k : ℝ) * Real.sqrt (4 * (nSeq k : ℝ) / (pSeq k : ℝ)) =
        2 * (nSeq k : ℝ) * Real.sqrt ((pSeq k : ℝ) / (nSeq k : ℝ)) := by
      have hsq_p := (Real.sq_sqrt hp_pos.le).symm; have hsq_n := (Real.sq_sqrt hn_pos.le).symm
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), hsqrt4,
        Real.sqrt_div hp_pos.le]
      field_simp [(Real.sqrt_pos.mpr hp_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [← hsq_p, ← hsq_n]
    calc ((pSeq k : ℝ) / 2) * Real.log (D k)
        ≤ ((pSeq k : ℝ) / 2) * (2 * Real.sqrt (D k)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (pSeq k : ℝ) * Real.sqrt (D k) := by ring
      _ ≤ (pSeq k : ℝ) * Real.sqrt (4 * (nSeq k : ℝ) / (pSeq k : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hp_pos.le
      _ = 2 * (nSeq k : ℝ) * Real.sqrt ((pSeq k : ℝ) / (nSeq k : ℝ)) := h3
      _ ≤ 2 * (nSeq k : ℝ) * (ρ / 8) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (ρ / 4) * (nSeq k : ℝ) := by ring
  have hn_half : (nSeq k : ℝ) / 2 ≤ (nSeq k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (nSeq k : ℝ) := by exact_mod_cast hnk
    linarith only [this]
  have hlog_c : (ρ / 2) * (nSeq k : ℝ) ≤ (((nSeq k : ℝ) - 1) / 2) * Real.log (2 / (1 + c)) := by
    rw [show Real.log (2 / (1 + c)) = 2 * ρ by dsimp [ρ]; ring]; nlinarith only [hn_half, hρ]
  have heq : D k ^ (-((pSeq k : ℝ) / 2)) * (2 / (1 + c)) ^ (((nSeq k : ℝ) - 1) / 2) =
      Real.exp ((((nSeq k : ℝ) - 1) / 2) * Real.log (2 / (1 + c)) -
        ((pSeq k : ℝ) / 2) * Real.log (D k)) := by
    rw [Real.rpow_def_of_pos hD_pos, Real.rpow_def_of_pos (by positivity : 0 < 2 / (1 + c)),
      ← Real.exp_add, sub_eq_add_neg]; congr 1; ring
  rw [mul_assoc, heq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hlog_D, hlog_c])) hA.le

private lemma tendsto_atTop_log_alt_lower {nSeq pSeq : ℕ → ℕ} {A c : ℝ} (hA : 0 < A) (hc0 : 0 < c)
    (hc1 : c < 1) (hn : ∀ k, 1 ≤ nSeq k)
    (hpn_log : Tendsto (fun k ↦ (pSeq k : ℝ) * Real.log (nSeq k : ℝ) / (nSeq k : ℝ))
      atTop (𝓝 0)) (hn_top : Tendsto nSeq atTop atTop) :
    Tendsto (fun k ↦ A * (3 * (nSeq k : ℝ)) ^ (-((pSeq k : ℝ) / 2)) *
      (2 / (1 + c)) ^ (((nSeq k : ℝ) - 1) / 2)) atTop atTop := by
  set ρ : ℝ := Real.log (2 / (1 + c)) / 2
  have hρ : 0 < ρ := div_pos
    (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith only [hc1]))) (by norm_num)
  have hexp_lim : Tendsto (fun k ↦ A * Real.exp ((ρ / 4) * (nSeq k : ℝ))) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp hn_top).const_mul_atTop
      (by positivity : 0 < ρ / 4))).const_mul_atTop hA)
  refine tendsto_atTop_mono' atTop ?_ hexp_lim
  filter_upwards [hn_top.eventually (eventually_ge_atTop 3),
    hpn_log.eventually (Iic_mem_nhds (by positivity : 0 < ρ / 4))] with k hnk hlog_k
  have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := by exact_mod_cast hn k
  have h3n : 3 * (nSeq k : ℝ) ≤ (nSeq k : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ (nSeq k : ℝ) := by exact_mod_cast hnk
    nlinarith only [this]
  have hlog3n : ((pSeq k : ℝ) / 2) * Real.log (3 * (nSeq k : ℝ)) ≤
      (pSeq k : ℝ) * Real.log (nSeq k : ℝ) := by
    have h1 : Real.log (3 * (nSeq k : ℝ)) ≤ 2 * Real.log (nSeq k : ℝ) := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h3n
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) (pSeq k)]
  have hplog_le : (pSeq k : ℝ) * Real.log (nSeq k : ℝ) ≤ (ρ / 4) * (nSeq k : ℝ) :=
    (div_le_iff₀ hn_pos).mp hlog_k
  have hn_half : (nSeq k : ℝ) / 2 ≤ (nSeq k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (nSeq k : ℝ) := by exact_mod_cast hnk
    linarith only [this]
  have hlog_c : (ρ / 2) * (nSeq k : ℝ) ≤ (((nSeq k : ℝ) - 1) / 2) * Real.log (2 / (1 + c)) := by
    rw [show Real.log (2 / (1 + c)) = 2 * ρ by dsimp [ρ]; ring]; nlinarith only [hn_half, hρ]
  have heq : (3 * (nSeq k : ℝ)) ^ (-((pSeq k : ℝ) / 2)) * (2 / (1 + c)) ^ (((nSeq k : ℝ) - 1) / 2)
      = Real.exp ((((nSeq k : ℝ) - 1) / 2) * Real.log (2 / (1 + c)) -
        ((pSeq k : ℝ) / 2) * Real.log (3 * (nSeq k : ℝ))) := by
    rw [Real.rpow_def_of_pos (by positivity),
      Real.rpow_def_of_pos (by positivity : 0 < 2 / (1 + c)), ← Real.exp_add, sub_eq_add_neg]
    congr 1; ring
  rw [mul_assoc, heq]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hlog3n, hplog_le, hlog_c])) hA.le

section SublinearAltPublic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
  [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
  (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)
  (YSeq : ∀ k, Ω → EuclideanSpace ℝ (ιSeq k))
  (hY : ∀ k, HasLaw (YSeq k) (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) P)
  (hX : ∀ k, Function.Injective (XSeq k).mulVec)
  (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k)) (hσ : ∀ k, 0 < σSeq k)
  (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
  (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
include XSeq βSeq σSeq YSeq hY hX h1 hσ hp hcard

section SublinearAltRatio

variable (hpn : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) /
    (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ0 : 0 < δ)
  (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ))
include hpn hδ0 hδ

/-- Alternative-model consistency of `bayesFactorIP` for `p_k / n_k → 0` when `δ_k → δ > 0`. -/
theorem isConsistentUnderAlt_bayesFactorIP_sublinear :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorIP (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have ⟨_, hn_top, hkn, h2card, _, _⟩ := sublinear_dim_facts hp hcard hpn
  refine isConsistentUnderAlt_of_altScale_lower XSeq βSeq σSeq YSeq
    hY hX h1 hσ hp hcard hpn hδ0 hδ bayesFactorIP
    (fun c n p ↦ (1 / 2 : ℝ) * (3 * (n : ℝ) / ((p : ℝ) + 2)) ^ (-((p : ℝ) / 2)) *
      (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2))
    (fun {c} _ hc1 ↦ by
      filter_upwards [hkn.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with k hk3
      intro b hb0 hbc
      have hn_pos : (0 : ℝ) < (Fintype.card (ιSeq k) : ℝ) :=
        Nat.cast_pos.mpr (by have := hp k; have := hcard k; omega)
      have h3card : 3 * Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k) := by
        exact_mod_cast (by linarith only [(div_le_iff₀ hn_pos).mp hk3] :
          3 * (Fintype.card (κSeq k) : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ))
      exact bayesFactorIP_ge_of_b_le (by have := hp k; omega) hb0 hbc hc1)
    fun {c} hc0 hc1 ↦ tendsto_atTop_ratio_alt_lower (by norm_num) hc0 hc1
      (fun k ↦ by have := hp k; omega) (fun k ↦ by have := hp k; have := hcard k; omega) hpn
      hn_top (h2card.mono fun k hk ↦ by
        have h3 : (3 * (Fintype.card (ιSeq k) : ℝ)) ≥
            ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 2 := by
          have := hp k
          exact_mod_cast (by omega : Fintype.card (κSeq k) - 1 + 2 ≤ 3 * Fintype.card (ιSeq k))
        exact (one_le_div (by positivity)).mpr h3)
      (Eventually.of_forall fun k ↦ by
        have hn0 : (0 : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ) := Nat.cast_nonneg _
        have hp0 : (0 : ℝ) ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        exact div_le_div₀ (by positivity) (by linarith only [hn0]) (by positivity)
          (by linarith only [hp0]))

/-- Alternative-model consistency of `bayesFactorIPH` for all `p_k / n_k → 0` when
`δ_k → δ > 0`. -/
theorem isConsistentUnderAlt_bayesFactorIPH_sublinear :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have ⟨_, hn_top, _, h2card, _, _⟩ := sublinear_dim_facts hp hcard hpn
  refine isConsistentUnderAlt_of_altScale_lower XSeq βSeq σSeq YSeq
    hY hX h1 hσ hp hcard hpn hδ0 hδ bayesFactorIPH
    (fun c n p ↦ 1 * (3 * (n : ℝ) / ((p : ℝ) + 1)) ^ (-((p : ℝ) / 2)) *
      (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2))
    (fun {c} _ hc1 ↦ by
      filter_upwards [h2card] with k hk2; intro b hb0 hbc
      have hp1 : 2 * (Fintype.card (κSeq k) - 1 + 1) ≤ Fintype.card (ιSeq k) := by
        have := hp k; omega
      simpa only [one_mul] using bayesFactorIPH_ge_of_b_le hp1 hb0 hbc hc1)
    fun {c} hc0 hc1 ↦ tendsto_atTop_ratio_alt_lower one_pos hc0 hc1
      (fun k ↦ by have := hp k; omega) (fun k ↦ by have := hp k; have := hcard k; omega) hpn
      hn_top (h2card.mono fun k hk ↦ by
        have h3 : (Fintype.card (κSeq k) - 1 : ℕ) + 1 ≤ 3 * Fintype.card (ιSeq k) := by
          have := hp k; omega
        exact (one_le_div (by positivity)).mpr (by exact_mod_cast h3))
      (Eventually.of_forall fun k ↦ by
        have hn0 : (0 : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ) := Nat.cast_nonneg _
        exact div_le_div_of_nonneg_right (by linarith only [hn0])
          (by positivity : (0 : ℝ) ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1))

/-- Alternative-model consistency of `bayesFactorBayarri` for all `p_k / n_k → 0` when
`δ_k → δ > 0`. -/
theorem isConsistentUnderAlt_bayesFactorBayarri_sublinear :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have ⟨_, hn_top, _, h2card, _, _⟩ := sublinear_dim_facts hp hcard hpn
  refine isConsistentUnderAlt_of_altScale_lower XSeq βSeq σSeq YSeq
    hY hX h1 hσ hp hcard hpn hδ0 hδ bayesFactorBayarri
    (fun c n p ↦ (1 / 4 : ℝ) * (2 * ((1 + (n : ℝ)) / (1 + (p : ℝ)))) ^
      (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2))
    (fun {c} _ hc1 ↦ by
      filter_upwards [h2card] with k hk2; intro b hb0 hbc
      have hp1 : 2 * (Fintype.card (κSeq k) - 1 + 1) ≤ Fintype.card (ιSeq k) := by
        have := hp k; omega
      exact bayesFactorBayarri_ge_of_b_le hp1 hb0 hbc hc1)
    fun {c} hc0 hc1 ↦ tendsto_atTop_ratio_alt_lower (by norm_num) hc0 hc1
      (fun k ↦ by have := hp k; omega) (fun k ↦ by have := hp k; have := hcard k; omega) hpn
      hn_top (Eventually.of_forall fun k ↦ by
        have h1n : (Fintype.card (κSeq k) - 1 : ℕ) + 1 ≤ 2 * (1 + Fintype.card (ιSeq k)) := by
          have := hp k; have := hcard k; omega
        rw [show 2 * ((1 + (Fintype.card (ιSeq k) : ℝ)) /
            (1 + ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ))) =
            2 * (1 + (Fintype.card (ιSeq k) : ℝ)) /
            (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1) by ring]
        exact (one_le_div (by positivity)).mpr (by exact_mod_cast h1n))
      (Eventually.of_forall fun k ↦ by
        have hn1 : (1 : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ) :=
          by exact_mod_cast (by have := hp k; have := hcard k; omega : 1 ≤ Fintype.card (ιSeq k))
        rw [show 2 * ((1 + (Fintype.card (ιSeq k) : ℝ)) /
            (1 + ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ))) =
            (2 * (1 + (Fintype.card (ιSeq k) : ℝ))) /
            (((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) + 1) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [hn1]) (by positivity))

/-- Alternative posterior probability convergence to `0` for `bayesFactorIP`, `bayesFactorIPH`,
and `bayesFactorBayarri` when `p_k / n_k → 0` and `δ_k → δ > 0`. -/
theorem tendstoInMeasure_posteriorProbNull_IP_IPH_Bayarri_sublinear_alt :
    TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIP (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 :=
  ⟨tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
      (isConsistentUnderAlt_bayesFactorIP_sublinear XSeq βSeq σSeq YSeq
        hY hX h1 hσ hp hcard hpn hδ0 hδ),
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
      (isConsistentUnderAlt_bayesFactorIPH_sublinear XSeq βSeq σSeq YSeq
        hY hX h1 hσ hp hcard hpn hδ0 hδ),
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
      (isConsistentUnderAlt_bayesFactorBayarri_sublinear XSeq βSeq σSeq YSeq
        hY hX h1 hσ hp hcard hpn hδ0 hδ)⟩

end SublinearAltRatio

section SublinearAltLog

variable (hpn_log : Tendsto (fun k ↦ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) *
    Real.log (Fintype.card (ιSeq k) : ℝ) / (Fintype.card (ιSeq k) : ℝ)) atTop (𝓝 0))
  {δ : ℝ} (hδ0 : 0 < δ)
  (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ))
include hpn_log hδ0 hδ

/-- Alternative-model consistency of `bayesFactorFS` when `p_k * log n_k / n_k → 0` and
`δ_k → δ > 0`. -/
theorem isConsistentUnderAlt_bayesFactorFS_sublinear :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hn_top, hpn⟩ := sublinear_dim_facts_of_log hp hcard hpn_log
  refine isConsistentUnderAlt_of_altScale_lower XSeq βSeq σSeq YSeq
    hY hX h1 hσ hp hcard hpn hδ0 hδ bayesFactorFS
    (fun c n p ↦ 1 * (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2))
    (fun {c} _ hc1 ↦ Eventually.of_forall fun k {b} hb0 hbc ↦ by
      have hn1 : 1 ≤ Fintype.card (ιSeq k) := by have := hp k; have := hcard k; omega
      have hn_r : (1 : ℝ) ≤ (Fintype.card (ιSeq k) : ℝ) := by exact_mod_cast hn1
      have hpow := Real.rpow_le_rpow_of_nonpos
        (by positivity : 0 < 1 + (Fintype.card (ιSeq k) : ℝ))
        (by linarith only [hn_r] :
          1 + (Fintype.card (ιSeq k) : ℝ) ≤ 3 * (Fintype.card (ιSeq k) : ℝ))
        (neg_nonpos.mpr (by positivity : 0 ≤ ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) / 2))
      rw [one_mul]
      exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
        (bayesFactorFS_ge_of_b_le hn1 hb0 hbc hc1))
    fun {c} hc0 hc1 ↦ tendsto_atTop_log_alt_lower one_pos hc0 hc1
      (fun k ↦ by have := hp k; have := hcard k; omega) hpn_log hn_top

/-- Alternative-model consistency of `bayesFactorZS` when `p_k * log n_k / n_k → 0` and
`δ_k → δ > 0`. -/
theorem isConsistentUnderAlt_bayesFactorZS_sublinear :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hn_top, hpn⟩ := sublinear_dim_facts_of_log hp hcard hpn_log
  refine isConsistentUnderAlt_of_altScale_lower XSeq βSeq σSeq YSeq
    hY hX h1 hσ hp hcard hpn hδ0 hδ bayesFactorZS
    (fun c n p ↦ (4 * Real.Gamma (1 / 2) * Real.exp (1 / 2))⁻¹ *
      (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2))
    (fun {c} _ hc1 ↦ Eventually.of_forall fun k {b} hb0 hbc ↦
      bayesFactorZS_ge_of_b_le (by have := hp k; have := hcard k; omega) hb0 hbc hc1)
    fun {c} hc0 hc1 ↦ tendsto_atTop_log_alt_lower
      (inv_pos.mpr (mul_pos (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)))
        (Real.exp_pos _)))
      hc0 hc1 (fun k ↦ by have := hp k; have := hcard k; omega) hpn_log hn_top

/-- Alternative-model consistency of `bayesFactorLiang` when `p_k * log n_k / n_k → 0` and
`δ_k → δ > 0`. -/
theorem isConsistentUnderAlt_bayesFactorLiang_sublinear :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorLiang (Fintype.card (ιSeq k))
      (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  obtain ⟨hn_top, hpn⟩ := sublinear_dim_facts_of_log hp hcard hpn_log
  refine isConsistentUnderAlt_of_altScale_lower XSeq βSeq σSeq YSeq
    hY hX h1 hσ hp hcard hpn hδ0 hδ bayesFactorLiang
    (fun c n p ↦ ((1 / 2 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ)) *
      (3 * (n : ℝ)) ^ (-((p : ℝ) / 2)) * (2 / (1 + c)) ^ (((n : ℝ) - 1) / 2))
    (fun {c} _ hc1 ↦ Eventually.of_forall fun k {b} hb0 hbc ↦
      bayesFactorLiang_ge_of_b_le (by have := hp k; have := hcard k; omega) hb0 hbc hc1)
    fun {c} hc0 hc1 ↦ tendsto_atTop_log_alt_lower (by positivity) hc0 hc1
      (fun k ↦ by have := hp k; have := hcard k; omega) hpn_log hn_top

/-- Alternative posterior probability convergence to `0` for `bayesFactorFS`, `bayesFactorZS`,
and `bayesFactorLiang` when `p_k * log n_k / n_k → 0` and `δ_k → δ > 0`. -/
theorem tendstoInMeasure_posteriorProbNull_FS_ZS_Liang_sublinear_alt :
    TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 ∧
      TendstoInMeasure P (fun k ω ↦ posteriorProbNull (bayesFactorLiang (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω)))) atTop 0 :=
  ⟨tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
      (isConsistentUnderAlt_bayesFactorFS_sublinear XSeq βSeq σSeq YSeq
        hY hX h1 hσ hp hcard hpn_log hδ0 hδ),
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
      (isConsistentUnderAlt_bayesFactorZS_sublinear XSeq βSeq σSeq YSeq
        hY hX h1 hσ hp hcard hpn_log hδ0 hδ),
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty
      (isConsistentUnderAlt_bayesFactorLiang_sublinear XSeq βSeq σSeq YSeq
        hY hX h1 hσ hp hcard hpn_log hδ0 hδ)⟩

end SublinearAltLog

/-- Polynomial-growth `p_k = O(n_k^b)` (`0 ≤ b < 1`) alternative consistency for `bayesFactorFS`,
`bayesFactorZS`, and `bayesFactorLiang`. -/
theorem isConsistentUnderAlt_FS_ZS_Liang_poly
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
    (hp_poly : ∃ C b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ k,
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≤ C * (Fintype.card (ιSeq k) : ℝ) ^ b)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderAlt P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderAlt P (fun k ω ↦ bayesFactorLiang (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) := by
  have hlog := tendsto_mul_log_div_zero_of_poly_growth hn_top hp_poly
  exact ⟨isConsistentUnderAlt_bayesFactorFS_sublinear XSeq βSeq σSeq YSeq
      hY hX h1 hσ hp hcard hlog hδ0 hδ,
    isConsistentUnderAlt_bayesFactorZS_sublinear XSeq βSeq σSeq YSeq
      hY hX h1 hσ hp hcard hlog hδ0 hδ,
    isConsistentUnderAlt_bayesFactorLiang_sublinear XSeq βSeq σSeq YSeq
      hY hX h1 hσ hp hcard hlog hδ0 hδ⟩

/-- Bounded/fixed-`p` alternative consistency for `bayesFactorFS`, `bayesFactorZS`, and
`bayesFactorLiang` (`p_k ≤ C`, `n_k → ∞`, `δ_k → δ > 0`). -/
theorem isConsistentUnderAlt_FS_ZS_Liang_bounded
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
    {C : ℕ} (hp_bd : ∀ k, Fintype.card (κSeq k) - 1 ≤ C) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 δ)) :
    IsConsistentUnderAlt P (fun k ω ↦ bayesFactorFS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderAlt P (fun k ω ↦ bayesFactorZS (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) ∧
      IsConsistentUnderAlt P (fun k ω ↦ bayesFactorLiang (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (YSeq k ω))) :=
  isConsistentUnderAlt_FS_ZS_Liang_poly XSeq βSeq σSeq YSeq hY hX h1 hσ hp hcard hn_top
    ⟨(C : ℝ), 0, le_rfl, zero_lt_one, fun k ↦ by
      simpa using (by exact_mod_cast hp_bd k : ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≤ (C : ℝ))⟩
    hδ0 hδ

end SublinearAltPublic

/-- **Theorem 1(iii)**: when `p_k = O(n_k^b)` (`0 ≤ b < 1`) and `n_k → ∞`, both `bayesFactorIPH`
and `bayesFactorBayarri` are consistent under `M_0` and under `M_p` (`δ_k → δ > 0`), with
null posterior probabilities converging in measure to `1` and `0` respectively. -/
theorem theorem1_part_iii_consistency {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁}
    {ιSeq κSeq : ℕ → Type*} [∀ k, Fintype (ιSeq k)] [∀ k, Fintype (κSeq k)]
    [∀ k, DecidableEq (ιSeq k)] [∀ k, DecidableEq (κSeq k)]
    (XSeq : ∀ k, Matrix (ιSeq k) (κSeq k) ℝ) (αSeq σ₀Seq : ℕ → ℝ)
    (Y₀Seq : ∀ k, Ω₀ → EuclideanSpace ℝ (ιSeq k))
    (hY₀ : ∀ k, HasLaw (Y₀Seq k) (nullModelLaw (ιSeq k) (αSeq k) (σ₀Seq k)) P₀)
    (βSeq : ∀ k, κSeq k → ℝ) (σ₁Seq : ℕ → ℝ) (Y₁Seq : ∀ k, Ω₁ → EuclideanSpace ℝ (ιSeq k))
    (hY₁ : ∀ k, HasLaw (Y₁Seq k) (linearModelLaw (XSeq k) (βSeq k) (σ₁Seq k)) P₁)
    (hX : ∀ k, Function.Injective (XSeq k).mulVec)
    (h1 : ∀ k, onesVec (ιSeq k) ∈ designSubspace (XSeq k))
    (hσ₀ : ∀ k, σ₀Seq k ≠ 0) (hσ₁ : ∀ k, 0 < σ₁Seq k) (hp : ∀ k, 2 ≤ Fintype.card (κSeq k))
    (hcard : ∀ k, Fintype.card (κSeq k) ≤ Fintype.card (ιSeq k))
    (hn_top : Tendsto (fun k ↦ Fintype.card (ιSeq k)) atTop atTop)
    (hp_poly : ∃ C b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ k,
      ((Fintype.card (κSeq k) - 1 : ℕ) : ℝ) ≤ C * (Fintype.card (ιSeq k) : ℝ) ^ b)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σ₁Seq k)) atTop (𝓝 δ)) :
    IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω))) ∧
      TendstoInMeasure P₀ (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω)))) atTop 1 ∧
      TendstoInMeasure P₀ (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₀Seq k ω)))) atTop 1 ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω))) ∧
      TendstoInMeasure P₁ (fun k ω ↦ posteriorProbNull (bayesFactorIPH (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) atTop 0 ∧
      TendstoInMeasure P₁ (fun k ω ↦ posteriorProbNull (bayesFactorBayarri (Fintype.card (ιSeq k))
        (Fintype.card (κSeq k) - 1) (residualRatioStat (XSeq k) (Y₁Seq k ω)))) atTop 0 := by
  have hpn := (sublinear_dim_facts_of_log hp hcard
    (tendsto_mul_log_div_zero_of_poly_growth hn_top hp_poly)).2
  have hnull := isConsistentUnderNull_sublinear_nullModel XSeq αSeq σ₀Seq Y₀Seq hY₀ hX h1 hσ₀ hp
    hcard hpn
  have halt_IPH := isConsistentUnderAlt_bayesFactorIPH_sublinear
    XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hp hcard hpn hδ0 hδ
  have halt_B := isConsistentUnderAlt_bayesFactorBayarri_sublinear
    XSeq βSeq σ₁Seq Y₁Seq hY₁ hX h1 hσ₁ hp hcard hpn hδ0 hδ
  exact ⟨hnull.2.1, hnull.2.2.2.1,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hnull.2.1,
    tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero hnull.2.2.2.1,
    halt_IPH, halt_B,
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty halt_IPH,
    tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty halt_B⟩

end SublinearAltConsistency

/-! ### Section 6: Joint Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint non-vacuity witness on a non-degenerate growing-`p` canonical linear model
(`n_k = (k + 4)^2`, `p_k = k + 2`, `δ = 1 > 0`), simultaneously witnessing all hypotheses and
null/alternative consistency conclusions for `FS`, `IPH`, `IP`, `Bayarri`, `ZS`, and `Liang`. -/
theorem sublinearRegime_nonvacuity_witness :
    let nSeq : ℕ → ℕ := fun k ↦ (k + 4) ^ 2
    let pSeq : ℕ → ℕ := fun k ↦ k + 2
    let XSeq : ∀ k, Matrix (Fin (nSeq k)) (Fin (pSeq k + 1)) ℝ :=
      fun k ↦ canonicalDesignMatrix (nSeq k) (pSeq k)
    let βSeq : ∀ k, Fin (pSeq k + 1) → ℝ :=
      fun k ↦ canonicalBeta (pSeq k) (Real.sqrt (nSeq k : ℝ))
    let αSeq : ℕ → ℝ := fun _ ↦ 0
    let σSeq : ℕ → ℝ := fun _ ↦ 1
    let P₀ := nullSeqMeasure nSeq αSeq σSeq
    let P₁ := seqMeasure nSeq XSeq βSeq σSeq
    (∀ k, Function.Injective (XSeq k).mulVec ∧
      onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k) ∧
      2 ≤ pSeq k + 1 ∧ pSeq k + 1 ≤ nSeq k ∧
      (pSeq k : ℝ) ≤ 1 * (nSeq k : ℝ) ^ (1 / 2 : ℝ)) ∧
    Tendsto (fun k ↦ (pSeq k : ℝ) * Real.log (nSeq k : ℝ) / (nSeq k : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) atTop (𝓝 1) ∧
    (IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorFS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorIP (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorBayarri (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorZS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderNull P₀ (fun k ω ↦ bayesFactorLiang (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) ∧
    (IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorFS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIPH (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorIP (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorBayarri (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorZS (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k))) ∧
      IsConsistentUnderAlt P₁ (fun k ω ↦ bayesFactorLiang (nSeq k) (pSeq k)
        (residualRatioStat (XSeq k) (ω k)))) := by
  intro nSeq pSeq XSeq βSeq αSeq σSeq P₀ P₁
  have hgeom : ∀ k, Function.Injective (XSeq k).mulVec ∧
      onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k) ∧
      2 ≤ pSeq k + 1 ∧ pSeq k + 1 ≤ nSeq k ∧
      (pSeq k : ℝ) ≤ 1 * (nSeq k : ℝ) ^ (1 / 2 : ℝ) := fun k ↦ by
    have hle : pSeq k + 1 ≤ nSeq k := by dsimp [nSeq, pSeq]; nlinarith
    have hsqrt : (nSeq k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) + 4 := by
      dsimp [nSeq]; push_cast; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    refine ⟨injective_mulVec_canonicalDesignMatrix hle,
      onesVec_mem_designSubspace_canonicalDesignMatrix _ _, by dsimp [pSeq]; omega, hle, ?_⟩
    rw [one_mul, hsqrt]; dsimp [pSeq]; push_cast; linarith
  have hn_top : Tendsto nSeq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by dsimp [nSeq]; nlinarith) (tendsto_add_atTop_nat 4)
  have hpn_log : Tendsto (fun k ↦ (pSeq k : ℝ) * Real.log (nSeq k : ℝ) / (nSeq k : ℝ))
      atTop (𝓝 0) :=
    tendsto_mul_log_div_zero_of_poly_growth hn_top
      ⟨1, 1 / 2, by norm_num, by norm_num, fun k ↦ (hgeom k).2.2.2.2⟩
  have hpn : Tendsto (fun k ↦ ((Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) : ℝ) /
      (Fintype.card (Fin (nSeq k)) : ℝ)) atTop (𝓝 0) := by
    refine (sublinear_dim_facts_of_log (ιSeq := fun k ↦ Fin (nSeq k))
      (κSeq := fun k ↦ Fin (pSeq k + 1)) (fun k ↦ by simp [pSeq])
      (fun k ↦ by simp only [Fintype.card_fin]; exact (hgeom k).2.2.2.1) ?_).2
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hpn_log
  have hδ : Tendsto (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k))
      atTop (𝓝 1) := by
    have heq : (fun k ↦ noncentralityPseudoDistance (XSeq k) (βSeq k) (σSeq k)) =
        fun k ↦ 1 - 1 / (nSeq k : ℝ) := funext fun k ↦ by
      have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := by dsimp [nSeq]; positivity
      dsimp [XSeq, βSeq, σSeq]
      rw [noncentralityPseudoDistance_canonicalDesignMatrix_canonicalBeta
        (by dsimp [pSeq]; omega) (hgeom k).2.2.2.1, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    rw [heq]
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top))
  let evalSeq : ∀ k, ((j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j))) →
      EuclideanSpace ℝ (Fin (nSeq k)) := fun k ω ↦ ω k
  have hY₀ := hasLaw_eval_nullSeqMeasure nSeq αSeq σSeq
  have hY₁ := hasLaw_eval_seqMeasure nSeq XSeq βSeq σSeq
  have hX : ∀ k, Function.Injective (XSeq k).mulVec := fun k ↦ (hgeom k).1
  have h1 : ∀ k, onesVec (Fin (nSeq k)) ∈ designSubspace (XSeq k) := fun k ↦ (hgeom k).2.1
  have hp : ∀ k, 2 ≤ Fintype.card (Fin (pSeq k + 1)) := fun k ↦ by simp [pSeq]
  have hcard : ∀ k, Fintype.card (Fin (pSeq k + 1)) ≤ Fintype.card (Fin (nSeq k)) :=
    fun k ↦ by simp only [Fintype.card_fin]; exact (hgeom k).2.2.2.1
  have hpn_log' : Tendsto (fun k ↦ ((Fintype.card (Fin (pSeq k + 1)) - 1 : ℕ) : ℝ) *
      Real.log (Fintype.card (Fin (nSeq k)) : ℝ) / (Fintype.card (Fin (nSeq k)) : ℝ))
      atTop (𝓝 0) := by simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hpn_log
  have hnull := isConsistentUnderNull_sublinear_nullModel XSeq αSeq σSeq evalSeq hY₀ hX h1
    (fun _ ↦ one_ne_zero) hp hcard hpn
  have hFS_alt := isConsistentUnderAlt_bayesFactorFS_sublinear XSeq βSeq σSeq evalSeq hY₁ hX h1
    (fun _ ↦ one_pos) hp hcard hpn_log' zero_lt_one hδ
  have hIPH_alt := isConsistentUnderAlt_bayesFactorIPH_sublinear XSeq βSeq σSeq evalSeq hY₁ hX h1
    (fun _ ↦ one_pos) hp hcard hpn zero_lt_one hδ
  have hIP_alt := isConsistentUnderAlt_bayesFactorIP_sublinear XSeq βSeq σSeq evalSeq hY₁ hX h1
    (fun _ ↦ one_pos) hp hcard hpn zero_lt_one hδ
  have hB_alt := isConsistentUnderAlt_bayesFactorBayarri_sublinear XSeq βSeq σSeq evalSeq hY₁ hX
    h1 (fun _ ↦ one_pos) hp hcard hpn zero_lt_one hδ
  have hZS_alt := isConsistentUnderAlt_bayesFactorZS_sublinear XSeq βSeq σSeq evalSeq hY₁ hX h1
    (fun _ ↦ one_pos) hp hcard hpn_log' zero_lt_one hδ
  have hL_alt := isConsistentUnderAlt_bayesFactorLiang_sublinear XSeq βSeq σSeq evalSeq hY₁ hX h1
    (fun _ ↦ one_pos) hp hcard hpn_log' zero_lt_one hδ
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hnull hFS_alt hIPH_alt
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at hIP_alt hB_alt hZS_alt hL_alt
  exact ⟨hgeom, hpn_log, hδ, hnull, ⟨hFS_alt, hIPH_alt, hIP_alt, hB_alt, hZS_alt, hL_alt⟩⟩

end NonVacuityWitness

end Papers.arxiv_2505_11705

end
