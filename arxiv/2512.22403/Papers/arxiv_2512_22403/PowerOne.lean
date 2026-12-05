/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.Policy

import PaperLib.Probability.Martingale.AdaptiveStrongLaw
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-One Property of Active Sequential Nonparametric Two-Sample Testing

Formalizes the power-one property under the alternative (`arXiv:2512.22403`, `arXiv_v0.tex`,
Section IV-B Theorem 1 part 2 and Section VI-D2) under standard Lean axioms, without any extra
regret-rate assumption beyond the stated `limsup < 0` condition:

1. `ae_tendsto_witness_martingaleDiff_avg_zero`: martingale SLLN for centered witness differences.
2. `ae_tendsto_nonExploit_selection_avg_zero`: martingale SLLN for non-exploitation draws.
3. `sum_roundDiff_subopt_ge`: deterministic greedy-dominance lower bound on source sums.
4. `power_one_control`, `power_one_control_of_tendsto_zero`: power-one stopping-time control.

## Main declarations

- `Papers.arxiv_2512_22403.ae_tendsto_witness_martingaleDiff_avg_zero`
- `Papers.arxiv_2512_22403.ae_tendsto_nonExploit_selection_avg_zero`
- `Papers.arxiv_2512_22403.sum_roundDiff_subopt_ge`
- `Papers.arxiv_2512_22403.power_one_control`
- `Papers.arxiv_2512_22403.power_one_control_of_tendsto_zero`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Theorem 1 part 2 (`\label{thm:main_thm}`),
  `\label{eq:condition_for_power-one}`, and Section VI-D2 (`\label{a:power_one_error_ctrl}`).

## Formalization notes

None for the statement of Theorem 1 part 2: although Section VI-D2 invokes Lemma 3 (`O(√t)`
suboptimal draws, which assumes `R^{(a*)}_t = O(√N_{a*,t})`), the proof here establishes Theorem 1
part 2 directly from `\label{eq:condition_for_power-one}` alone via
`ae_tendsto_nonExploit_selection_avg_zero` and `sum_roundDiff_subopt_ge`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_22403

section PowerOneHelpers

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simpa only [Finset.sum_insert ha, add_zero] using
      (hf a (Finset.mem_insert_self a u)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_inv_mul_sum_range_exploreRate {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, exploreRate C s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C / ε)
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (2 * (N : ℝ) / ε + 1)
  refine ⟨max N (max T₀ 1), fun t ht ↦ ?_⟩
  have hNt : N ≤ t := (le_max_left _ _).trans ht
  have hT₀t : (T₀ : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 1 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    exact_mod_cast (by omega : 0 < t)
  have hfirst : ∑ s ∈ Finset.range N, exploreRate C s ≤ (N : ℝ) :=
    (Finset.sum_le_sum fun s _ ↦ exploreRate_le_one C s).trans_eq (by simp)
  have hsecond : ∑ s ∈ Finset.Ico N t, exploreRate C s ≤ (t : ℝ) * (ε / 2) := by
    have hterm : ∀ s ∈ Finset.Ico N t, exploreRate C s ≤ ε / 2 := fun s hs ↦ by
      have hNs : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hs).1
      have hC_le : 2 * C ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hN
      exact (exploreRate_le_div C s).trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    calc ∑ s ∈ Finset.Ico N t, exploreRate C s
        ≤ ∑ _s ∈ Finset.Ico N t, (ε / 2) := Finset.sum_le_sum hterm
      _ = ((t - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ (t : ℝ) * (ε / 2) := by gcongr; exact_mod_cast Nat.sub_le t N
  have hN_div : (N : ℝ) / (t : ℝ) < ε / 2 :=
    (div_lt_iff₀ ht_pos).mpr (by linarith [(div_lt_iff₀ hε).mp (by linarith : 2 * (N : ℝ) / ε < t)])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ exploreRate_nonneg hC s))]
  calc (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, exploreRate C s
      = (t : ℝ)⁻¹ * ((∑ s ∈ Finset.range N, exploreRate C s) +
          ∑ s ∈ Finset.Ico N t, exploreRate C s) := by rw [Finset.sum_range_add_sum_Ico _ hNt]
    _ ≤ (t : ℝ)⁻¹ * ((N : ℝ) + (t : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = (N : ℝ) / (t : ℝ) + ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := by linarith

private lemma tendsto_log_div_natCast_zero :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun x ↦ by rw [Real.rpow_one]
  exact h.comp tendsto_natCast_atTop_atTop

private lemma ae_tendsto_avg_zero_of_bounded_md {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hd_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (d s))
    (hd_bdd : ∀ s ω, |d s ω| ≤ B) (hd_cond : ∀ s, P[d s | ℱ s] =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, d s ω) atTop (𝓝 0) := by
  have hd_L2 : ∀ s, MemLp (d s) 2 P := fun s ↦
    MemLp.of_bound ((hd_sm s).mono (ℱ.le (s + 1))).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hd_bdd s ω)
  have hd_md : IsMartingaleDifference d ℱ P :=
    isMartingaleDifference_iff.mpr ⟨hd_sm, fun s ↦ (hd_L2 s).integrable one_le_two, hd_cond⟩
  have hd_sq_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ s : ℕ, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ω ≤ C := by
    have hle : ∀ s, P[fun ω' ↦ (d s ω') ^ 2 | ℱ s] ≤ᵐ[P] fun _ ↦ B ^ 2 := fun s ↦ by
      filter_upwards [condExp_mono (m := ℱ s) (hd_L2 s).integrable_sq (integrable_const (B ^ 2))
        (ae_of_all _ fun ω ↦ by nlinarith [sq_abs (d s ω), hd_bdd s ω, abs_nonneg (d s ω), hB])]
        with ω hω
      simpa only [condExp_const (ℱ.le s) (B ^ 2)] using hω
    exact (ae_all_iff.mpr hle).mono fun _ hω ↦ ⟨B ^ 2, hω⟩
  filter_upwards [ae_tendsto_inv_smul_sum_range_smul_zero (E := ℝ) hd_md hd_L2 hd_sq_bdd
    (Z := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ stronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ ⟨1, fun _ ↦ by simp⟩)] with ω hω
  exact hω.congr fun t ↦ by simp only [smul_eq_mul, mul_one]

end PowerOneHelpers

section PowerOne

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {K : ℕ}

/-- Almost-sure martingale strong law for centered witness differences along source `aStar`:
the empirical average of
`1_{δ s = aStar} (gStar (X₁ s aStar) - gStar (X₂ s aStar) - discrepancy P₁ P₂ 𝒢 aStar)`
converges to `0` almost surely. -/
theorem ae_tendsto_witness_martingaleDiff_avg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢) {aStar : Fin K} {gStar : 𝒳 → ℝ}
    (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
        if δ s ω = aStar then
          gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) - discrepancy P₁ P₂ 𝒢 aStar
        else 0)
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (P₁ aStar) := hP₁ aStar
  have _ : IsProbabilityMeasure (P₂ aStar) := hP₂ aStar
  let D : ℝ := discrepancy P₁ P₂ 𝒢 aStar
  let a : ℕ → Ω → ℝ := fun s ω ↦
    if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) - D else 0
  have hD_le : |D| ≤ 1 := by
    dsimp only [D]; rw [← hgStar.2]; exact abs_pairMean_le_one hP₁ hP₂ h𝒢 hgStar.1 aStar
  have ha_bdd : ∀ s ω, |a s ω| ≤ 2 := fun s ω ↦ by
    dsimp only [a]
    split_ifs
    · have h1 := h𝒢.abs_sub_le_one hgStar.1 (X₁ s aStar ω) (X₂ s aStar ω)
      exact (abs_sub _ _).trans (by linarith)
    · norm_num
  have ha_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (a s) := fun s ↦ by
    rw [show a s = {ω | δ s ω = aStar}.indicator
        (fun ω ↦ gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) - D) by
      ext ω; simp [a, Set.indicator_apply]]
    exact (((h𝒢.measurable_of_mem hgStar.1).comp (hSrc.measurable_sample₁ s aStar)).sub
      ((h𝒢.measurable_of_mem hgStar.1).comp (hSrc.measurable_sample₂ s aStar)) |>.sub
      measurable_const).stronglyMeasurable.indicator (hSrc.measurableSet_selection s aStar)
  have ha_cond : ∀ s, P[a s | ℱ s] =ᵐ[P] 0 := fun s ↦ by
    let F : Ω → 𝒳 × 𝒳 → ℝ := fun _ p ↦ gStar p.1 - gStar p.2 - D
    have hF_m : @Measurable (Ω × (𝒳 × 𝒳)) ℝ ((ℱ s).prod (m𝒳.prod m𝒳)) _ F.uncurry := by
      have hg_m := h𝒢.measurable_of_mem hgStar.1
      exact ((hg_m.comp (measurable_fst.comp measurable_snd)).sub
        (hg_m.comp (measurable_snd.comp measurable_snd))).sub measurable_const
    have hF_bdd : ∀ ω p, |F ω p| ≤ 2 := fun _ p ↦
      (abs_sub _ _).trans (by linarith [h𝒢.abs_sub_le_one hgStar.1 p.1 p.2])
    have hF_int : ∀ ω, ∫ p : 𝒳 × 𝒳, F ω p ∂((P₁ aStar).prod (P₂ aStar)) = 0 := fun _ ↦ by
      have hgm : Measurable (fun p : 𝒳 × 𝒳 ↦ gStar p.1 - gStar p.2) :=
        ((h𝒢.measurable_of_mem hgStar.1).comp measurable_fst).sub
          ((h𝒢.measurable_of_mem hgStar.1).comp measurable_snd)
      have hgi : Integrable (fun p : 𝒳 × 𝒳 ↦ gStar p.1 - gStar p.2) ((P₁ aStar).prod (P₂ aStar)) :=
        Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
          simpa only [Real.norm_eq_abs] using h𝒢.abs_sub_le_one hgStar.1 p.1 p.2)
      dsimp only [F]
      rw [integral_sub hgi (integrable_const D), integral_const, probReal_univ, smul_eq_mul,
        one_mul, ← pairMean_eq_integral_prod hP₁ hP₂ h𝒢 hgStar.1 aStar, hgStar.2, sub_self]
    rw [show a s = {ω | δ s ω = aStar}.indicator (fun ω ↦ F ω (X₁ s aStar ω, X₂ s aStar ω)) by
      ext ω; simp [a, F, Set.indicator_apply]]
    filter_upwards [hSrc.condExp_indicator_prod_ae_eq hP₁ hP₂ s aStar hF_m hF_bdd] with ω hω
    rw [hω, hF_int ω, mul_zero]; rfl
  exact ae_tendsto_avg_zero_of_bounded_md (by norm_num) ha_sm ha_bdd ha_cond

/-- Almost-sure vanishing of non-exploitation draw frequency: under `IsVanishingGreedyPolicy`, for
each source `k : Fin K`, the empirical frequency of rounds where `δ s = k` despite
`exploitSource ≠ k` converges to `0` almost surely. -/
theorem ae_tendsto_nonExploit_selection_avg_zero {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero K] {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    {𝒢 : Set (𝒳 → ℝ)} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} (hpred : IsPredStrategy ℱ 𝒢 pred)
    {C : ℝ} (hC : 0 ≤ C) (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) (k : Fin K) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
        if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0)
      atTop (𝓝 0) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos K)
  let nonExp : ℕ → Ω → ℝ := fun s ω ↦
    if exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0
  let sel : ℕ → Ω → ℝ := fun s ↦ {ω | δ s ω = k}.indicator (fun _ ↦ (1 : ℝ))
  let b : ℕ → Ω → ℝ := fun s ω ↦
    nonExp s ω * sel s ω - nonExp s ω * (exploreRate C s / (K : ℝ))
  have hnonExp_sm : ∀ s, StronglyMeasurable[ℱ s] (nonExp s) := fun s ↦ by
    rw [show nonExp s = {ω | exploitSource δ pred X₁ X₂ s ω ≠ k}.indicator (fun _ ↦ (1 : ℝ)) by
      ext ω; simp [nonExp, Set.indicator_apply]]
    exact stronglyMeasurable_const.indicator
      (((measurable_exploitSource hSrc hpred s) (measurableSet_singleton k)).compl)
  have hsel_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (sel s) := fun s ↦
    stronglyMeasurable_const.indicator (hSrc.measurableSet_selection s k)
  have hrate_mem : ∀ s, exploreRate C s / (K : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
    ⟨div_nonneg (exploreRate_nonneg hC s) hK_pos.le,
      (div_le_one hK_pos).mpr ((exploreRate_le_one C s).trans hK_ge1)⟩
  have hb_bdd : ∀ s ω, |b s ω| ≤ 1 := fun s ω ↦ by
    dsimp only [b, nonExp, sel]; rw [Set.indicator_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(hrate_mem s).1, (hrate_mem s).2]
  have hb_sm : ∀ s, StronglyMeasurable[ℱ (s + 1)] (b s) := fun s ↦
    (((hnonExp_sm s).mono (ℱ.mono (Nat.le_succ s))).mul (hsel_sm s)).sub
      (((hnonExp_sm s).mono (ℱ.mono (Nat.le_succ s))).mul stronglyMeasurable_const)
  have hb_cond : ∀ s, P[b s | ℱ s] =ᵐ[P] 0 := fun s ↦ by
    have hsel_int : Integrable (sel s) P :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le (s + 1) _ (hSrc.measurableSet_selection s k))
    have h1_int : Integrable (nonExp s * sel s) P :=
      Integrable.of_bound
        (((hnonExp_sm s).mono (ℱ.le s)).mul ((hsel_sm s).mono (ℱ.le (s + 1)))
          |>.aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, nonExp, sel]
          rw [Set.indicator_apply]; split_ifs <;> norm_num)
    have h2_int : Integrable (nonExp s * fun _ ↦ exploreRate C s / (K : ℝ)) P :=
      Integrable.of_bound
        ((((hnonExp_sm s).mono (ℱ.le s)).mul stronglyMeasurable_const).aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, nonExp]
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(hrate_mem s).1, (hrate_mem s).2])
    have hself := condExp_of_stronglyMeasurable (ℱ.le s)
      ((hnonExp_sm s).mul stronglyMeasurable_const) h2_int
    change P[nonExp s * sel s - nonExp s * (fun _ ↦ exploreRate C s / (K : ℝ)) | ℱ s] =ᵐ[P] 0
    filter_upwards [condExp_sub h1_int h2_int (ℱ s),
      condExp_mul_of_stronglyMeasurable_left (hnonExp_sm s) h1_int hsel_int, hPol s k]
      with ω hsub hp hpol
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
    rw [hsub, hp, hself]; simp only [Pi.mul_apply]; dsimp only [nonExp, sel]; rw [hpol]
    by_cases hex : exploitSource δ pred X₁ X₂ s ω = k <;> simp [hex]
  have hrate_tendsto : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, exploreRate C s / (K : ℝ))
      atTop (𝓝 0) := by
    simpa only [zero_div] using ((tendsto_inv_mul_sum_range_exploreRate hC).div_const (K : ℝ)).congr
      fun t ↦ by rw [← Finset.sum_div]; ring
  filter_upwards [ae_tendsto_avg_zero_of_bounded_md zero_le_one hb_sm hb_bdd hb_cond] with ω hω
  have hdrift : Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, nonExp s ω * (exploreRate C s / (K : ℝ)))
      atTop (𝓝 0) :=
    squeeze_zero
      (fun t ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ by
        dsimp only [nonExp]; split_ifs
        · rw [one_mul]; exact (hrate_mem s).1
        · simp))
      (fun t ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ by
        dsimp only [nonExp]; split_ifs
        · exact (one_mul _).le
        · rw [zero_mul]; exact (hrate_mem s).1) (by positivity))
      hrate_tendsto
  simpa only [add_zero] using (hω.add hdrift).congr fun t ↦ by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [b, nonExp, sel]; rw [Set.indicator_apply]
    by_cases h1 : δ s ω = k <;> by_cases h2 : exploitSource δ pred X₁ X₂ s ω = k <;> simp [h1, h2]

end PowerOne

section DeterministicBound

variable {Ω 𝒳 : Type*} {K : ℕ}

/-- Deterministic lower bound on cumulative test-function differences for any source `k`: if the
optimal source `aStar` maintains empirical average at least `η > 0` for all `t ≥ T₀` and the
per-round differences on source `k` are bounded in magnitude by `1`, then for every horizon `t`,
the cumulative difference sum on source `k` is at least `-(T₀ + 1)` minus the number of
non-exploitation draws of `k`. -/
theorem sum_roundDiff_subopt_ge [NeZero K] {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {aStar k : Fin K} {ω : Ω} {η : ℝ} (hη : 0 < η) {T₀ : ℕ}
    (hround : ∀ s, |roundDiff pred X₁ X₂ s k ω| ≤ 1)
    (hopt : ∀ t, T₀ ≤ t →
      η ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
        if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0)
    (t : ℕ) :
    -((T₀ : ℝ) + 1) -
        (∑ s ∈ Finset.range t,
          if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0) ≤
      ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
  classical
  have hT₀_pos : 1 ≤ T₀ := by
    by_contra h0
    have hopt0 := hopt 0 (by omega); simp at hopt0; linarith
  have hge_neg1 : ∀ s, -1 ≤ roundDiff pred X₁ X₂ s k ω := fun s ↦ (abs_le.mp (hround s)).1
  let E : Finset ℕ := (Finset.range t).filter fun s ↦
    T₀ ≤ s ∧ δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω = k
  by_cases hE : E.Nonempty
  · let s₀ : ℕ := E.max' hE
    have hs₀_mem := Finset.mem_filter.mp (Finset.max'_mem E hE)
    have hs₀_lt : s₀ < t := Finset.mem_range.mp hs₀_mem.1
    have hs₀_ge : T₀ ≤ s₀ := hs₀_mem.2.1
    have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (by omega : 0 < s₀)
    have hopt_s₀ : 0 < ∑ s ∈ Finset.range s₀,
        if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0 := by
      have h2 := mul_le_mul_of_nonneg_left (hopt s₀ hs₀_ge) hs₀_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hs₀_pos.ne', one_mul] at h2
      linarith [mul_pos hs₀_pos hη]
    have hcnt_aStar_pos : 0 < sourceCount δ aStar s₀ ω := by
      by_contra h0
      have hzero : ∀ s ∈ Finset.range s₀, δ s ω ≠ aStar := fun s hs hEq ↦ by
        have hle : 1 ≤ sourceCount δ aStar s₀ ω := by
          rw [sourceCount_def]
          calc 1 = (if δ s ω = aStar then 1 else 0) := by simp [hEq]
            _ ≤ ∑ i ∈ Finset.range s₀, if δ i ω = aStar then 1 else 0 :=
                Finset.single_le_sum (f := fun i ↦ if δ i ω = aStar then 1 else 0)
                  (fun _ _ ↦ Nat.zero_le _) hs
        omega
      have hsum0 : ∑ s ∈ Finset.range s₀,
          (if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero s hs)
      linarith
    have hmean_le := exploitSource_eq_imp_ge hs₀_mem.2.2.2 aStar
    rw [sourceEmpiricalMean_le_iff] at hmean_le
    rcases hmean_le with hcnt0 | ⟨_, hcnt_k_pos, hdiv_le⟩
    · exact absurd hcnt0 hcnt_aStar_pos.ne'
    have hsum_s₀_nn : 0 ≤ ∑ s ∈ Finset.range s₀,
        if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
      have hdiv_pos := lt_of_lt_of_le (div_pos hopt_s₀ (Nat.cast_pos.mpr hcnt_aStar_pos)) hdiv_le
      exact ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hcnt_k_pos)).mp hdiv_pos).le
    have hsplit : ∑ s ∈ Finset.range t, (if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) =
        (∑ s ∈ Finset.range s₀, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0) +
          (if δ s₀ ω = k then roundDiff pred X₁ X₂ s₀ k ω else 0) +
          ∑ s ∈ Finset.Ico (s₀ + 1) t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
      rw [← Finset.sum_range_succ, Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hs₀_lt)]
    have hterm_s₀ : -1 ≤ if δ s₀ ω = k then roundDiff pred X₁ X₂ s₀ k ω else 0 := by
      split_ifs; exacts [hge_neg1 s₀, by norm_num]
    have htail₁ : -(∑ s ∈ Finset.Ico (s₀ + 1) t,
          if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0) ≤
        ∑ s ∈ Finset.Ico (s₀ + 1) t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_notE : s ∉ E := fun hm ↦
        (Finset.le_max' E s hm).not_gt (by have := (Finset.mem_Ico.mp hs).1; omega)
      by_cases hdk : δ s ω = k
      · have hex : exploitSource δ pred X₁ X₂ s ω ≠ k := fun h ↦ hs_notE
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2,
            by have := (Finset.mem_Ico.mp hs).1; omega, hdk, h⟩)
        simpa only [hdk, hex, ne_eq, not_false_eq_true, and_self, ↓reduceIte] using hge_neg1 s
      · simp [hdk]
    have htail₂ : ∑ s ∈ Finset.Ico (s₀ + 1) t,
          (if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0) ≤
        ∑ s ∈ Finset.range t,
          if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
        (fun _ _ _ ↦ by split_ifs <;> norm_num)
    rw [hsplit]; linarith [Nat.cast_nonneg (α := ℝ) T₀]
  · have hsum_le := Finset.sum_le_sum fun s (hs : s ∈ Finset.range t) ↦ show
        -(if s < T₀ then (1 : ℝ) else 0) -
          (if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0) ≤
        if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 by
      by_cases hlt : s < T₀
      · simp only [hlt, ↓reduceIte]; split_ifs <;> linarith [hge_neg1 s]
      · simp only [hlt, ↓reduceIte, neg_zero, zero_sub]
        by_cases hdk : δ s ω = k
        · have hex : exploitSource δ pred X₁ X₂ s ω ≠ k := fun h ↦ hE
            ⟨s, Finset.mem_filter.mpr ⟨hs, by omega, hdk, h⟩⟩
          simpa only [hdk, hex, ne_eq, not_false_eq_true, and_self, ↓reduceIte] using hge_neg1 s
        · simp [hdk]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hsum_le
    have hcard_le : ∑ s ∈ Finset.range t, (if s < T₀ then (1 : ℝ) else 0) ≤ (T₀ : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (Finset.range t).filter (· < T₀) ⊆ Finset.range T₀ := fun s hs ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range T₀)
    linarith

end DeterministicBound

section PowerOne

variable {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω} [m𝒳 : MeasurableSpace 𝒳] {K : ℕ}

/-- **Power-one property of active sequential nonparametric two-sample testing**: under the
vanishing greedy selection policy `IsVanishingGreedyPolicy` and ONS betting `onsBetPred`, if the
witnessed source `aStar` satisfies
`limsup_{t → ∞} (R^{(a*)}_t / t - D^{(a*)}_𝒢 * (N_{a*,t} / t)) < 0` almost surely, then the
stopping time `asn2tStoppingTime` is finite almost surely (both in `ℝ≥0∞` and `P.real`). -/
theorem power_one_control {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) {C : ℝ} (hC : 0 ≤ C)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {aStar : Fin K} {gStar : 𝒳 → ℝ} (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar)
    (hCond : ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℕ ↦
          indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) -
            discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)))
        atTop < 0)
    {α : ℝ} (hα : 0 < α) :
    P {ω | asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤} = 1 ∧
    P.real {ω | asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤} =
      1 := by
  have hD_le : |discrepancy P₁ P₂ 𝒢 aStar| ≤ 1 := by
    rw [← hgStar.2]; exact abs_pairMean_le_one hP₁ hP₂ h𝒢 hgStar.1 aStar
  have hSLLN_a := ae_tendsto_witness_martingaleDiff_avg_zero hSrc hP₁ hP₂ h𝒢 hgStar
  have hSLLN_ne := ae_all_iff.mpr fun k : Fin K ↦
    ae_tendsto_nonExploit_selection_avg_zero hSrc hpred hC hPol k
  have hae_stop : ∀ᵐ ω ∂P,
      asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤ := by
    filter_upwards [hCond, hSLLN_a, hSLLN_ne] with ω hcond hMa hNE
    let u : ℕ → ℝ := fun t ↦
      indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) -
        discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ))
    have hu_up : ∀ t, u t ≤ 3 := fun t ↦ by
      dsimp only [u]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
        have hcnt_le : (sourceCount δ aStar t ω : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast sourceCount_le δ aStar t ω
        have hreg_up : indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) ≤ 2 :=
          (div_le_iff₀ ht_pos).mpr (by
            linarith [indivRegret_le_two_mul_sourceCount h𝒢 δ hpred X₁ X₂ aStar t ω])
        have hfrac_le : (sourceCount δ aStar t ω : ℝ) / (t : ℝ) ≤ 1 :=
          (div_le_one ht_pos).mpr hcnt_le
        have hfrac_nn : 0 ≤ (sourceCount δ aStar t ω : ℝ) / (t : ℝ) := by positivity
        nlinarith [(abs_le.mp hD_le).1]
    let δ₀ : ℝ := -(Filter.limsup u atTop) / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
    have hu_ev : ∀ᶠ t : ℕ in atTop, u t < -δ₀ :=
      eventually_lt_of_limsup_lt (by dsimp only [δ₀]; linarith) (isBoundedUnder_of ⟨3, hu_up⟩)
    have haStar_ev : ∀ᶠ t : ℕ in atTop,
        δ₀ / 2 ≤ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
          if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0 := by
      filter_upwards [hu_ev, hMa.eventually (lt_mem_nhds (by linarith : -(δ₀ / 2) < 0)),
        eventually_ge_atTop 1] with t hut hMt ht1
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_ident :
          (∑ s ∈ Finset.range t,
            if δ s ω = aStar then
              gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) - discrepancy P₁ P₂ 𝒢 aStar
            else 0) =
          (∑ s ∈ Finset.range t,
            if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0) -
          discrepancy P₁ P₂ 𝒢 aStar * (sourceCount δ aStar t ω : ℝ) := by
        rw [sourceCount_def, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
      have hdiff : (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
            (if δ s ω = aStar then
              gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) - discrepancy P₁ P₂ 𝒢 aStar
            else 0) - u t =
          (t : ℝ)⁻¹ * ((∑ s ∈ Finset.range t,
            if δ s ω = aStar then gStar (X₁ s aStar ω) - gStar (X₂ s aStar ω) else 0) -
            indivRegret 𝒢 δ pred X₁ X₂ aStar t ω) := by
        dsimp only [u]; rw [hsum_ident]; field_simp [ht_pos.ne']; ring
      linarith [mul_le_mul_of_nonneg_left
        (sum_sub_indivRegret_le_roundDiff h𝒢 δ hpred X₁ X₂ aStar t ω hgStar.1)
        (inv_nonneg.mpr ht_pos.le)]
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp haStar_ev
    let err : ℕ → ℝ := fun t ↦
      ∑ k ∈ (Finset.univ : Finset (Fin K)).erase aStar,
        (((T₀ : ℝ) + 1) * (t : ℝ)⁻¹ +
          (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
            if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0)
    have herr_zero : Tendsto err atTop (𝓝 0) :=
      tendsto_finset_sum_zero _ fun k _ ↦ by
        have h1 : Tendsto (fun t : ℕ ↦ ((T₀ : ℝ) + 1) * (t : ℝ)⁻¹) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, mul_zero] using
            ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((T₀ : ℝ) + 1))
        simpa only [add_zero] using h1.add (hNE k)
    let c : ℝ := δ₀ / 4
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hsel_ev : ∀ᶠ t : ℕ in atTop,
        c ≤ (∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω) / (t : ℝ) := by
      filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 1,
        herr_zero.eventually (gt_mem_nhds hc_pos)] with t htT₀ ht1 herr
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdecomp : ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω =
          (∑ s ∈ Finset.range t, if δ s ω = aStar then roundDiff pred X₁ X₂ s aStar ω else 0) +
          ∑ k ∈ (Finset.univ : Finset (Fin K)).erase aStar,
            ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
        calc ∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω
            = ∑ s ∈ Finset.range t, ∑ k : Fin K,
                if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 :=
              Finset.sum_congr rfl fun s _ ↦ selectedDiff_eq_sum_ite δ pred X₁ X₂ s ω
          _ = ∑ k : Fin K, ∑ s ∈ Finset.range t,
                if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := Finset.sum_comm
          _ = _ := (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ aStar)).symm
      have hsub_ge : -err t ≤ (t : ℝ)⁻¹ * ∑ k ∈ (Finset.univ : Finset (Fin K)).erase aStar,
            ∑ s ∈ Finset.range t, if δ s ω = k then roundDiff pred X₁ X₂ s k ω else 0 := by
        rw [Finset.mul_sum, show -err t =
          ∑ k ∈ (Finset.univ : Finset (Fin K)).erase aStar,
            (-((T₀ : ℝ) + 1) * (t : ℝ)⁻¹ -
              (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
                if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0) by
          dsimp only [err]; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        linarith [mul_le_mul_of_nonneg_left
          (sum_roundDiff_subopt_ge (half_pos hδ₀_pos)
            (fun s ↦ abs_roundDiff_le_one h𝒢 hpred X₁ X₂ s k ω) hT₀ t)
          (inv_nonneg.mpr ht_pos.le)]
      rw [div_eq_inv_mul, hdecomp, mul_add]
      have haStar_ge := hT₀ t htT₀
      dsimp only [c] at herr ⊢; linarith
    obtain ⟨t, ht2, hsel, hlog, hbig⟩ := (eventually_ge_atTop 2 |>.and (hsel_ev.and
      ((tendsto_log_div_natCast_zero.eventually
        (ge_mem_nhds (by positivity : (0 : ℝ) < c ^ 2 / 192))).and
      (tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (16 / c ^ 2 * Real.log (1 / α))))))).exists
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : c ^ 2 ≤ ((∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω) / (t : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) hsel
    have hexp_ge : Real.log (1 / α) ≤ (t : ℝ) / 8 * c ^ 2 - 12 * Real.log (t : ℝ) := by
      have hlog_le : 12 * Real.log (t : ℝ) ≤ (t : ℝ) * (c ^ 2 / 16) := by
        linarith [(div_le_iff₀ ht_pos).mp hlog]
      have hmul := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ c ^ 2 / 16)
      have hcancel : c ^ 2 / 16 * (16 / c ^ 2 * Real.log (1 / α)) = Real.log (1 / α) := by
        field_simp [hc_pos.ne']
      linarith
    have hW_ge : 1 / α ≤ wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂ t ω :=
      calc 1 / α = Real.exp (Real.log (1 / α)) := (Real.exp_log (one_div_pos.mpr hα)).symm
        _ ≤ Real.exp ((t : ℝ) / 8 * c ^ 2 - 12 * Real.log (t : ℝ)) := Real.exp_le_exp.mpr hexp_ge
        _ ≤ Real.exp ((t : ℝ) / 8 *
              ((∑ s ∈ Finset.range t, selectedDiff δ pred X₁ X₂ s ω) / (t : ℝ)) ^ 2 -
              12 * Real.log (t : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [ht_pos])
        _ ≤ wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂ t ω :=
            onsWealth_growth_lower_bound h𝒢 δ hpred X₁ X₂ ht2 ω
    exact (asn2tStoppingTime_lt_top_iff_exists _ α ω).mpr ⟨t, by omega, hW_ge⟩
  let S : Set Ω :=
    {ω | asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤}
  have hcompl : P Sᶜ = 0 := ae_iff.mp hae_stop
  have hP1 : P S = 1 := le_antisymm prob_le_one <| by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
      _ = P S := by rw [hcompl, add_zero]
  exact ⟨hP1, by rw [Measure.real, hP1, ENNReal.toReal_one]⟩

/-- Power-one corollary under sublinear regret on `aStar`, asymptotically full selection of
`aStar`, and strictly positive discrepancy `0 < discrepancy P₁ P₂ 𝒢 aStar`. -/
theorem power_one_control_of_tendsto_zero {P : Measure Ω} [IsProbabilityMeasure P] [NeZero K]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {δ : ℕ → Ω → Fin K}
    {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢) {pred : ℕ → Fin K → Ω → 𝒳 → ℝ}
    (hpred : IsPredStrategy ℱ 𝒢 pred) {C : ℝ} (hC : 0 ≤ C)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C)
    {aStar : Fin K} {gStar : 𝒳 → ℝ} (hgStar : IsWitnessFunc P₁ P₂ 𝒢 aStar gStar)
    (hD : 0 < discrepancy P₁ P₂ 𝒢 aStar)
    (hReg : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ)) atTop (𝓝 0))
    (hFreq : ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ (sourceCount δ aStar t ω : ℝ) / (t : ℝ)) atTop (𝓝 1))
    {α : ℝ} (hα : 0 < α) :
    P {ω | asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤} = 1 ∧
    P.real {ω | asn2tStoppingTime (wealthProcess δ pred (onsBetPred δ pred X₁ X₂) X₁ X₂) α ω < ⊤} =
      1 := by
  refine power_one_control hSrc hP₁ hP₂ h𝒢 hpred hC hPol hgStar ?_ hα
  filter_upwards [hReg, hFreq] with ω hreg hfreq
  have hlim : Tendsto
      (fun t : ℕ ↦ indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) -
        discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)))
      atTop (𝓝 (-discrepancy P₁ P₂ 𝒢 aStar)) := by
    simpa only [mul_one, zero_sub] using hreg.sub (hfreq.const_mul (discrepancy P₁ P₂ 𝒢 aStar))
  rw [hlim.limsup_eq]; linarith

end PowerOne

end Papers.arxiv_2512_22403
