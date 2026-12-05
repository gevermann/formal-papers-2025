module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, Aninda Kumar Nanda,
   Subhashree Patra, "Use of copula functions in error assessment due to deviation from
   dependence assumption", arXiv:2503.21286v1, https://arxiv.org/abs/2503.21286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21286.CopulaFamiliesB
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Copula Families B2: Multivariate Marshall–Olkin and Ali–Mikhail–Haq Copulas

This module extends Sections 3.7 and 3.8 of `arXiv:2503.21286` (compiled `main.tex` lines
455–496) to general dimension `d ≥ 1` on canonical `MultivariateCopula d` and
`DependentComponentModel d` carriers under standard Lean axioms:

- **Section 3.7 (Multivariate Marshall–Olkin `C_8`)**: direct wiring of
  `marshallOlkinFun_div_prod_antitoneOn` to parallel RHR/ST and survival-series HR/ST/MRL
  stochastic orderings (`theorem_3_7_marshallOlkinFun_parallel`,
  `theorem_3_7_marshallOlkinFun_survival_series`), together with the `d = 3` non-copula erratum
  `marshallOlkinFun_three_not_copula` showing `hyperrectVol < 0` on `[16/25, 1]^3`.
- **Section 3.8 (Multivariate Ali–Mikhail–Haq `C_9`)**: genuine `d`-variate AMH copula
  `amhMultivariate` for all `d ≥ 1` and `α ∈ [0, 1)` constructed via a geometric frailty mixture
  measure on `ℕ × (Fin d → ℝ)`, closed-form series expansion of its survival copula
  `survival_amhMultivariate_eq_tsum`, multivariate series survival ratio monotonicity
  `seriesSurvivalCopulaRatio_amhMultivariate_monotoneOn` via double-sum TP₂ symmetrization,
  bundled multivariate stochastic ordering theorems (`theorem_3_8_amhMultivariate_pos`,
  `theorem_3_8_amhFun_*`), and non-copula errata at `α = 1` (`amhFun_one_not_copula`) and for
  negative parameters in dimension `d = 3` (`amhFun_three_neg_half_not_copula`,
  `amhFun_three_neg_one_not_copula`).

## Source correspondence

- Section 3.7 (`main.tex` lines 455–472, Table 1 lines 613–614):
  `theorem_3_7_marshallOlkinFun_parallel`, `theorem_3_7_marshallOlkinFun_survival_series`,
  `marshallOlkinFun_three_not_copula`.
- Section 3.8 (`main.tex` lines 473–496, Table 1 lines 615–619):
  `amhMultivariate`, `survival_amhMultivariate_eq_tsum`,
  `seriesSurvivalCopulaRatio_amhMultivariate_monotoneOn`, `theorem_3_8_amhMultivariate_pos`,
  `theorem_3_8_amhFun_parallel_pos`, `theorem_3_8_amhFun_parallel_neg`,
  `theorem_3_8_amhFun_survival_series_pos`, `theorem_3_8_amhFun_survival_series_neg`,
  `amhFun_one_not_copula`, `amhFun_three_neg_half_not_copula`,
  `amhFun_three_neg_one_not_copula`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

/-! ### 0. Shared Multivariate Ratio-Wiring Helpers -/

section SharedWiring

private lemma pos_of_prod_pos {d : ℕ} {f : Fin d → ℝ} (hnn : ∀ i, 0 ≤ f i)
    (hp : 0 < ∏ i : Fin d, f i) (i : Fin d) : 0 < f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)] at hp
  exact pos_of_mul_pos_left hp (Finset.prod_nonneg fun j _ ↦ hnn j)

private lemma parallelCopulaRatio_antitoneOn_of_fun {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) (F : (Fin d → unitInterval) → ℝ)
    (hcop : ∀ u, M.copula u = F u)
    (hanti : AntitoneOn (fun u : Fin d → unitInterval ↦ F u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)}) :
    AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  let us : Fin d → unitInterval := fun i ↦ cdfUnit (M.marginal i) s
  let ut : Fin d → unitInterval := fun i ↦ cdfUnit (M.marginal i) t
  have hus : ∀ i, 0 < (us i : ℝ) := fun i ↦ by
    simpa only [us, coe_cdfUnit] using pos_of_prod_pos (fun j ↦ cdf_nonneg _ s) hs.2 i
  have hut : ∀ i, 0 < (ut i : ℝ) := fun i ↦ by
    simpa only [ut, coe_cdfUnit] using pos_of_prod_pos (fun j ↦ cdf_nonneg _ t) ht.2 i
  have hust : us ≤ ut := fun i ↦ Subtype.coe_le_coe.mp (by
    simpa only [us, ut, coe_cdfUnit] using monotone_cdf (M.marginal i) hst)
  have hres := hanti hus hut hust
  dsimp only at hres
  simpa only [DependentComponentModel.parallelCopulaRatio_apply, hcop, us, ut, coe_cdfUnit]
    using hres

private lemma parallelCopulaRatio_monotoneOn_of_fun {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) (F : (Fin d → unitInterval) → ℝ)
    (hcop : ∀ u, M.copula u = F u)
    (hmono : MonotoneOn (fun u : Fin d → unitInterval ↦ F u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)}) :
    MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  let us : Fin d → unitInterval := fun i ↦ cdfUnit (M.marginal i) s
  let ut : Fin d → unitInterval := fun i ↦ cdfUnit (M.marginal i) t
  have hus : ∀ i, 0 < (us i : ℝ) := fun i ↦ by
    simpa only [us, coe_cdfUnit] using pos_of_prod_pos (fun j ↦ cdf_nonneg _ s) hs.2 i
  have hut : ∀ i, 0 < (ut i : ℝ) := fun i ↦ by
    simpa only [ut, coe_cdfUnit] using pos_of_prod_pos (fun j ↦ cdf_nonneg _ t) ht.2 i
  have hust : us ≤ ut := fun i ↦ Subtype.coe_le_coe.mp (by
    simpa only [us, ut, coe_cdfUnit] using monotone_cdf (M.marginal i) hst)
  have hres := hmono hus hut hust
  dsimp only at hres
  simpa only [DependentComponentModel.parallelCopulaRatio_apply, hcop, us, ut, coe_cdfUnit]
    using hres

private lemma seriesSurvivalCopulaRatio_monotoneOn_of_fun {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) (F : (Fin d → unitInterval) → ℝ)
    (hsurv : ∀ u, M.copula.survival u = F u)
    (hanti : AntitoneOn (fun u : Fin d → unitInterval ↦ F u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)}) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  let us : Fin d → unitInterval := fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) s)
  let ut : Fin d → unitInterval := fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)
  have hus : ∀ i, 0 < (us i : ℝ) := fun i ↦ by
    simpa only [us, M.coe_symm_cdfUnit] using
      pos_of_prod_pos (fun j ↦ survivalFun_nonneg _ s) hs.2 i
  have hut : ∀ i, 0 < (ut i : ℝ) := fun i ↦ by
    simpa only [ut, M.coe_symm_cdfUnit] using
      pos_of_prod_pos (fun j ↦ survivalFun_nonneg _ t) ht.2 i
  have huts : ut ≤ us := fun i ↦ Subtype.coe_le_coe.mp (by
    simpa only [us, ut, M.coe_symm_cdfUnit] using antitone_survivalFun (M.marginal i) hst)
  have hres := hanti hut hus huts
  dsimp only at hres
  simpa only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hsurv, us, ut,
    M.coe_symm_cdfUnit] using hres

private lemma seriesSurvivalCopulaRatio_antitoneOn_of_fun {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) (F : (Fin d → unitInterval) → ℝ)
    (hsurv : ∀ u, M.copula.survival u = F u)
    (hmono : MonotoneOn (fun u : Fin d → unitInterval ↦ F u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)}) :
    AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  simp only [Set.mem_ofPred_eq] at hs ht
  let us : Fin d → unitInterval := fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) s)
  let ut : Fin d → unitInterval := fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)
  have hus : ∀ i, 0 < (us i : ℝ) := fun i ↦ by
    simpa only [us, M.coe_symm_cdfUnit] using
      pos_of_prod_pos (fun j ↦ survivalFun_nonneg _ s) hs.2 i
  have hut : ∀ i, 0 < (ut i : ℝ) := fun i ↦ by
    simpa only [ut, M.coe_symm_cdfUnit] using
      pos_of_prod_pos (fun j ↦ survivalFun_nonneg _ t) ht.2 i
  have huts : ut ≤ us := fun i ↦ Subtype.coe_le_coe.mp (by
    simpa only [us, ut, M.coe_symm_cdfUnit] using antitone_survivalFun (M.marginal i) hst)
  have hres := hmono hut hus huts
  dsimp only at hres
  simpa only [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hsurv, us, ut,
    M.coe_symm_cdfUnit] using hres

end SharedWiring

/-! ### 1. Section 3.7: Multivariate Marshall–Olkin Wiring and `d = 3` Non-Copula Erratum -/

section MultivariateMarshallOlkin

/-- Multivariate parallel system ordering for `marshallOlkinFun` (`α_i ≥ 0`):
`M.parallelCopulaRatio` is antitone, `T_P^D ≤_rhr T_P^I`, and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_7_marshallOlkinFun_parallel {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : Fin d → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hcop : ∀ u, M.copula u = marshallOlkinFun d α u) :
    AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  have hanti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} :=
    parallelCopulaRatio_antitoneOn_of_fun M (marshallOlkinFun d α) hcop
      (marshallOlkinFun_div_prod_antitoneOn α hα)
  exact ⟨hanti, theorem_2_2_parallel_rhr_decr M hanti⟩

/-- Multivariate series system ordering when the survival copula matches `marshallOlkinFun`
(`α_i ≥ 0`): `M.seriesSurvivalCopulaRatio` is monotone, `T_S^I ≤_hr T_S^D`, and `≤_st`/`≤_mrl`
hold under the usual initial-survival and integrability hypotheses. -/
theorem theorem_3_7_marshallOlkinFun_survival_series {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : Fin d → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hsurv : ∀ u, M.copula.survival u = marshallOlkinFun d α u) :
    MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  have hmono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} :=
    seriesSurvivalCopulaRatio_monotoneOn_of_fun M (marshallOlkinFun d α) hsurv
      (marshallOlkinFun_div_prod_antitoneOn α hα)
  exact ⟨hmono, theorem_2_3_series_hr_incr M hmono⟩

/-- In dimension `d = 3`, the literal symmetric Marshall–Olkin expression `marshallOlkinFun 3`
with `α_i = 1 / 2` fails the `3`-increasing property on `[16/25, 1]^3` (`hyperrectVol = -59/3125`)
and is therefore not a copula. -/
theorem marshallOlkinFun_three_not_copula :
    ¬ IsMultivariateCopula 3 (marshallOlkinFun 3 (fun _ ↦ 1 / 2)) := by
  intro hcop
  let q : unitInterval := ⟨16 / 25, by norm_num, by norm_num⟩
  let a : Fin 3 → unitInterval := fun _ ↦ q
  have ha1 : a ≤ 1 := fun i ↦ unitInterval.le_one (a i)
  have hvol_nn := (isMultivariateCopula_iff.mp hcop).2.2 ha1
  have hq_rpow : (q : ℝ) ^ (-(1 / 2 : ℝ)) = 5 / 4 := by
    have hqval : (q : ℝ) = 16 / 25 := rfl
    rw [hqval, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have h16 : (16 / 25 : ℝ) = (4 / 5) ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
    norm_num
  have hterm_ne : ∀ S : Finset (Fin 3), S ≠ Finset.univ →
      (-1 : ℝ) ^ S.card * marshallOlkinFun 3 (fun _ ↦ 1 / 2) (boxVertex a 1 S) =
        (-1 : ℝ) ^ S.card * MultivariateCopula.indep 3 (boxVertex a 1 S) := by
    intro S hS
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ∉ S := by
      by_contra h
      push Not at h
      exact hS (Finset.eq_univ_iff_forall.mpr h)
    have hinf : (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin 3 ↦ (boxVertex a 1 S i : ℝ) ^ (-(1 / 2 : ℝ))) = 1 := by
      refine le_antisymm ?_ ?_
      · refine (Finset.inf'_le (fun i : Fin 3 ↦ (boxVertex a 1 S i : ℝ) ^ (-(1 / 2 : ℝ)))
          (Finset.mem_univ j)).trans_eq ?_
        simp [boxVertex_apply, hj]
      · rw [Finset.le_inf'_iff]
        intro i _
        by_cases hi : i ∈ S
        · simp only [boxVertex_apply, hi, ↓reduceIte, a]
          rw [hq_rpow]; norm_num
        · simp [boxVertex_apply, hi]
    rw [marshallOlkinFun_apply, MultivariateCopula.indep_apply, hinf, mul_one]
  have huniv_term :
      (-1 : ℝ) ^ (Finset.univ : Finset (Fin 3)).card *
          marshallOlkinFun 3 (fun _ ↦ 1 / 2) (boxVertex a 1 Finset.univ) =
        -((16 / 25 : ℝ) ^ 3 * (5 / 4)) := by
    have hinf : (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin 3 ↦ (boxVertex a 1 Finset.univ i : ℝ) ^ (-(1 / 2 : ℝ))) = 5 / 4 := by
      have hconst : (fun i : Fin 3 ↦ (boxVertex a 1 Finset.univ i : ℝ) ^ (-(1 / 2 : ℝ))) =
          fun _ ↦ 5 / 4 := by
        ext i; simp only [boxVertex_apply, Finset.mem_univ, ↓reduceIte, a]; exact hq_rpow
      simp only [hconst, Finset.inf'_const]
    have hprod : ∏ i : Fin 3, (boxVertex a 1 Finset.univ i : ℝ) = (16 / 25 : ℝ) ^ 3 := by
      have hconst : ∀ i : Fin 3, (boxVertex a 1 Finset.univ i : ℝ) = 16 / 25 := fun i ↦ by
        simp [boxVertex_apply, a, q]
      simp_rw [hconst, Finset.prod_const, Finset.card_fin]
    rw [marshallOlkinFun_apply, hinf, hprod, Finset.card_fin]
    norm_num
  have huniv_indep :
      (-1 : ℝ) ^ (Finset.univ : Finset (Fin 3)).card *
          MultivariateCopula.indep 3 (boxVertex a 1 Finset.univ) =
        -((16 / 25 : ℝ) ^ 3) := by
    have hprod : ∏ i : Fin 3, (boxVertex a 1 Finset.univ i : ℝ) = (16 / 25 : ℝ) ^ 3 := by
      have hconst : ∀ i : Fin 3, (boxVertex a 1 Finset.univ i : ℝ) = 16 / 25 := fun i ↦ by
        simp [boxVertex_apply, a, q]
      simp_rw [hconst, Finset.prod_const, Finset.card_fin]
    rw [MultivariateCopula.indep_apply, hprod, Finset.card_fin]
    norm_num
  have hsum_split (F : (Fin 3 → unitInterval) → ℝ) :
      hyperrectVol F a 1 =
        (-1 : ℝ) ^ (Finset.univ : Finset (Fin 3)).card * F (boxVertex a 1 Finset.univ) +
          ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin 3)),
            (-1 : ℝ) ^ S.card * F (boxVertex a 1 S) := by
    rw [hyperrectVol_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin 3)))]
  have hrest :
      ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin 3)),
          (-1 : ℝ) ^ S.card * marshallOlkinFun 3 (fun _ ↦ 1 / 2) (boxVertex a 1 S) =
        ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin 3)),
          (-1 : ℝ) ^ S.card * MultivariateCopula.indep 3 (boxVertex a 1 S) :=
    Finset.sum_congr rfl fun S hS ↦ hterm_ne S (Finset.ne_of_mem_erase hS)
  have hindep_vol : hyperrectVol (MultivariateCopula.indep 3) a 1 = (9 / 25 : ℝ) ^ 3 := by
    rw [MultivariateCopula.hyperrectVol_indep]
    have hconst : ∀ i : Fin 3, (((1 : Fin 3 → unitInterval) i : ℝ) - (a i : ℝ)) = 9 / 25 :=
      fun i ↦ by simp [a, q]; norm_num
    simp_rw [hconst, Finset.prod_const, Finset.card_fin]
  have hval : hyperrectVol (marshallOlkinFun 3 (fun _ ↦ 1 / 2)) a 1 = -59 / 3125 := by
    rw [hsum_split (marshallOlkinFun 3 (fun _ ↦ 1 / 2)), hrest, huniv_term]
    have heq : ∑ S ∈ Finset.univ.erase (Finset.univ : Finset (Fin 3)),
        (-1 : ℝ) ^ S.card * MultivariateCopula.indep 3 (boxVertex a 1 S) =
        hyperrectVol (MultivariateCopula.indep 3) a 1 -
          (-1 : ℝ) ^ (Finset.univ : Finset (Fin 3)).card *
            MultivariateCopula.indep 3 (boxVertex a 1 Finset.univ) := by
      rw [hsum_split (MultivariateCopula.indep 3)]; ring
    rw [heq, hindep_vol, huniv_indep]
    norm_num
  linarith

end MultivariateMarshallOlkin

/-! ### 2. Section 3.8: Multivariate AMH Copula (`d ≥ 1`, `α ∈ [0, 1)`) and Ordering Theorems -/

section MultivariateAMH

private def amhFrailtyMeasure (d : ℕ) (α : ℝ) : Measure (ℕ × (Fin d → ℝ)) :=
  Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal ((1 - α) * α ^ k)) •
      (Measure.dirac k).prod (Measure.pi fun _ : Fin d ↦ unitUniformMeasure)

private def amhFrailtyVar {d : ℕ} (α : ℝ) (i : Fin d) (p : ℕ × (Fin d → ℝ)) : ℝ :=
  if p.2 i ∈ Set.Icc (0 : ℝ) 1 then
    (1 - α) * (p.2 i) ^ (1 / ((p.1 : ℝ) + 1)) /
      (1 - α * (p.2 i) ^ (1 / ((p.1 : ℝ) + 1)))
  else 0

private lemma measurable_amhFrailtyVar {d : ℕ} (α : ℝ) (i : Fin d) :
    Measurable (amhFrailtyVar (d := d) α i) := by
  have hcoord : Measurable (fun p : ℕ × (Fin d → ℝ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hexp : Measurable (fun p : ℕ × (Fin d → ℝ) ↦ 1 / ((p.1 : ℝ) + 1)) :=
    ((measurable_from_nat.comp measurable_fst).add measurable_const).const_div 1
  have hrpow : Measurable (fun p : ℕ × (Fin d → ℝ) ↦ (p.2 i) ^ (1 / ((p.1 : ℝ) + 1))) :=
    hcoord.pow hexp
  refine Measurable.ite (measurableSet_Icc.preimage hcoord) ?_ measurable_const
  exact (measurable_const.mul hrpow).div (measurable_const.sub (measurable_const.mul hrpow))

private lemma isProbabilityMeasure_amhFrailtyMeasure (d : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (amhFrailtyMeasure d α) where
  measure_univ := by
    have _ : ∀ k : ℕ, IsProbabilityMeasure
        ((Measure.dirac k).prod (Measure.pi fun _ : Fin d ↦ unitUniformMeasure)) :=
      fun _ ↦ inferInstance
    rw [amhFrailtyMeasure, Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ,
        ((ENNReal.ofReal ((1 - α) * α ^ k)) •
          ((Measure.dirac k).prod (Measure.pi fun _ : Fin d ↦ unitUniformMeasure)))
          Set.univ = ENNReal.ofReal ((1 - α) * α ^ k) := fun k ↦ by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    simp_rw [hterm]
    have hsum : HasSum (fun k : ℕ ↦ (1 - α) * α ^ k) 1 := by
      have hg := (hasSum_geometric_of_lt_one hα.1 hα.2).mul_left (1 - α)
      rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hα.2.ne')] at hg
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k)) hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]

private lemma amhFrailtyVar_mem_Icc {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {i : Fin d} {k : ℕ} {y : Fin d → ℝ} (hy : y i ∈ Set.Icc (0 : ℝ) 1) :
    amhFrailtyVar α i (k, y) ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [amhFrailtyVar, hy, ↓reduceIte]
  set z : ℝ := (y i) ^ (1 / ((k : ℝ) + 1))
  have hz0 : 0 ≤ z := Real.rpow_nonneg hy.1 _
  have hz1 : z ≤ 1 := Real.rpow_le_one hy.1 hy.2 (by positivity)
  have hden : 0 < 1 - α * z := by
    have : α * z ≤ α := mul_le_of_le_one_right hα.1 hz1
    linarith [hα.2]
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) hz0) hden.le,
    (div_le_one hden).mpr (by nlinarith [hα.2, hz1])⟩

private lemma amhFrailtyVar_le_iff {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {i : Fin d} {k : ℕ} {y : Fin d → ℝ} (hy : y i ∈ Set.Icc (0 : ℝ) 1)
    (u : unitInterval) :
    amhFrailtyVar α i (k, y) ≤ (u : ℝ) ↔
      y i ≤ ((u : ℝ) / (1 - α + α * (u : ℝ))) ^ (k + 1) := by
  simp only [amhFrailtyVar, hy, ↓reduceIte]
  set z : ℝ := (y i) ^ (1 / ((k : ℝ) + 1))
  have hz0 : 0 ≤ z := Real.rpow_nonneg hy.1 _
  have hz1 : z ≤ 1 := Real.rpow_le_one hy.1 hy.2 (by positivity)
  have hden1 : 0 < 1 - α * z := by
    have : α * z ≤ α := mul_le_of_le_one_right hα.1 hz1
    linarith [hα.2]
  have hden2 : 0 < 1 - α + α * (u : ℝ) := by
    have : 0 ≤ α * (u : ℝ) := mul_nonneg hα.1 (unitInterval.nonneg _)
    linarith [hα.2]
  have hpow_z : z ^ (k + 1) = y i := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1, Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  have hq0 : 0 ≤ (u : ℝ) / (1 - α + α * (u : ℝ)) :=
    div_nonneg (unitInterval.nonneg _) hden2.le
  calc (1 - α) * z / (1 - α * z) ≤ (u : ℝ)
      ↔ (1 - α) * z ≤ (u : ℝ) * (1 - α * z) := div_le_iff₀ hden1
    _ ↔ z * (1 - α + α * (u : ℝ)) ≤ (u : ℝ) := by constructor <;> intro h <;> linarith
    _ ↔ z ≤ (u : ℝ) / (1 - α + α * (u : ℝ)) := (le_div_iff₀ hden2).symm
    _ ↔ z ^ (k + 1) ≤ ((u : ℝ) / (1 - α + α * (u : ℝ))) ^ (k + 1) :=
        (pow_le_pow_iff_left₀ hz0 hq0 (Nat.succ_ne_zero k)).symm
    _ ↔ y i ≤ ((u : ℝ) / (1 - α + α * (u : ℝ))) ^ (k + 1) := by rw [hpow_z]

private lemma lt_amhFrailtyVar_iff {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {i : Fin d} {k : ℕ} {y : Fin d → ℝ} (hy : y i ∈ Set.Icc (0 : ℝ) 1)
    (u : unitInterval) :
    1 - (u : ℝ) < amhFrailtyVar α i (k, y) ↔
      ((1 - (u : ℝ)) / (1 - α * (u : ℝ))) ^ (k + 1) < y i := by
  simp only [amhFrailtyVar, hy, ↓reduceIte]
  set z : ℝ := (y i) ^ (1 / ((k : ℝ) + 1))
  have hz0 : 0 ≤ z := Real.rpow_nonneg hy.1 _
  have hz1 : z ≤ 1 := Real.rpow_le_one hy.1 hy.2 (by positivity)
  have hden1 : 0 < 1 - α * z := by
    have : α * z ≤ α := mul_le_of_le_one_right hα.1 hz1
    linarith [hα.2]
  have hden2 : 0 < 1 - α * (u : ℝ) := by
    have : α * (u : ℝ) ≤ α := mul_le_of_le_one_right hα.1 (unitInterval.le_one _)
    linarith [hα.2]
  have hpow_z : z ^ (k + 1) = y i := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1, Nat.cast_add, Nat.cast_one,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  have hr0 : 0 ≤ (1 - (u : ℝ)) / (1 - α * (u : ℝ)) :=
    div_nonneg (unitInterval.one_sub_nonneg _) hden2.le
  calc 1 - (u : ℝ) < (1 - α) * z / (1 - α * z)
      ↔ (1 - (u : ℝ)) * (1 - α * z) < (1 - α) * z := lt_div_iff₀ hden1
    _ ↔ 1 - (u : ℝ) < (1 - α * (u : ℝ)) * z := by constructor <;> intro h <;> linarith
    _ ↔ (1 - (u : ℝ)) / (1 - α * (u : ℝ)) < z := (div_lt_iff₀' hden2).symm
    _ ↔ ((1 - (u : ℝ)) / (1 - α * (u : ℝ))) ^ (k + 1) < z ^ (k + 1) :=
        (pow_lt_pow_iff_left₀ hr0 hz0 (Nat.succ_ne_zero k)).symm
    _ ↔ ((1 - (u : ℝ)) / (1 - α * (u : ℝ))) ^ (k + 1) < y i := by rw [hpow_z]

private lemma pi_unitUniformMeasure_ae_mem_Icc (d : ℕ) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin d ↦ unitUniformMeasure),
      ∀ i : Fin d, y i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {y : Fin d → ℝ | y i ∉ Set.Icc (0 : ℝ) 1} =
      (fun y : Fin d → ℝ ↦ y i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc.compl,
    (measurePreserving_eval (fun _ : Fin d ↦ unitUniformMeasure) i).map_eq]
  exact ae_iff.mp ae_mem_Icc_unitUniformMeasure

private lemma unitUniformMeasure_Iic_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitUniformMeasure (Set.Iic x) = ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    measureReal_Iic_unitUniformMeasure_of_mem_Icc hx]

private lemma unitUniformMeasure_Ioi_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitUniformMeasure (Set.Ioi x) = ENNReal.ofReal (1 - x) := by
  have _ : IsProbabilityMeasure unitUniformMeasure := instIsProbabilityMeasureUnitUniformMeasure
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    unitUniformMeasure_Iic_of_mem_Icc hx, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hx.1]

private lemma amhFrailtyMeasure_real_sublevel {d : ℕ} {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (u : Fin d → unitInterval) :
    (amhFrailtyMeasure d α).real {p : ℕ × (Fin d → ℝ) | ∀ i : Fin d, amhFrailtyVar α i p ≤ u i} =
      amhFun d α u := by
  let S : Set (ℕ × (Fin d → ℝ)) := {p | ∀ i : Fin d, amhFrailtyVar α i p ≤ (u i : ℝ)}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin d, {p | amhFrailtyVar α i p ≤ (u i : ℝ)} := by ext; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_amhFrailtyVar α i) measurable_const
  let π : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ unitUniformMeasure
  let q : Fin d → ℝ := fun i ↦ (u i : ℝ) / (1 - α + α * (u i : ℝ))
  have hq_mem : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hden : 0 < 1 - α + α * (u i : ℝ) := by
      have : 0 ≤ α * (u i : ℝ) := mul_nonneg hα.1 (unitInterval.nonneg _)
      linarith [hα.2]
    refine ⟨div_nonneg (unitInterval.nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
    have : 0 ≤ (1 - α) * (1 - (u i : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hα.2.le) (unitInterval.one_sub_nonneg _)
    linarith
  have hterm : ∀ k : ℕ, ((Measure.dirac k).prod π) S =
      ENNReal.ofReal ((∏ i : Fin d, q i) ^ (k + 1)) := fun k ↦ by
    rw [Measure.prod_apply hS_meas, lintegral_dirac' _ (.of_discrete)]
    have hae : (Prod.mk k ⁻¹' S : Set (Fin d → ℝ)) =ᵐ[π]
        Set.pi Set.univ fun i : Fin d ↦ Set.Iic ((q i) ^ (k + 1)) := by
      filter_upwards [pi_unitUniformMeasure_ae_mem_Icc d] with y hy
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        Set.mem_Iic, true_implies]
      exact forall_congr' fun i ↦ amhFrailtyVar_le_iff hα (hy i) (u i)
    rw [measure_congr hae, Measure.pi_pi]
    have hfac : ∀ i : Fin d, unitUniformMeasure (Set.Iic ((q i) ^ (k + 1))) =
        ENNReal.ofReal ((q i) ^ (k + 1)) := fun i ↦
      unitUniformMeasure_Iic_of_mem_Icc
        ⟨pow_nonneg (hq_mem i).1 _, pow_le_one₀ (hq_mem i).1 (hq_mem i).2⟩
    simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ pow_nonneg (hq_mem i).1 _)]
    congr 1
    exact Finset.prod_pow Finset.univ (k + 1) q
  let P : ℝ := ∏ i : Fin d, q i
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ (hq_mem i).1
  have hP1 : P ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (hq_mem i).1) (fun i _ ↦ (hq_mem i).2)
  have hsum_eq :
      (amhFrailtyMeasure d α) S =
        ∑' k : ℕ, ENNReal.ofReal ((1 - α) * α ^ k * P ^ (k + 1)) := by
    rw [amhFrailtyMeasure, Measure.sum_apply _ hS_meas]
    refine tsum_congr fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, hterm k,
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k))]
  have haP0 : 0 ≤ α * P := mul_nonneg hα.1 hP0
  have haP1 : α * P < 1 := by
    have : α * P ≤ α := mul_le_of_le_one_right hα.1 hP1
    linarith [hα.2]
  have hhasSum : HasSum (fun k : ℕ ↦ (1 - α) * α ^ k * P ^ (k + 1))
      ((1 - α) * P / (1 - α * P)) := by
    have heq : (fun k : ℕ ↦ (1 - α) * α ^ k * P ^ (k + 1)) =
        fun k : ℕ ↦ ((1 - α) * P) * (α * P) ^ k := by
      ext k; rw [pow_succ, mul_pow]; ring
    rw [heq, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one haP0 haP1).mul_left ((1 - α) * P)
  have hnn : ∀ k : ℕ, 0 ≤ (1 - α) * α ^ k * P ^ (k + 1) := fun k ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k)) (pow_nonneg hP0 _)
  rw [measureReal_def, hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hnn hhasSum.summable,
    hhasSum.tsum_eq, ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) hP0)
      (sub_pos.mpr haP1).le)]
  have hD_pos : 0 < ∏ i : Fin d, (1 - α + α * (u i : ℝ)) := Finset.prod_pos fun i _ ↦ by
    have : 0 ≤ α * (u i : ℝ) := mul_nonneg hα.1 (unitInterval.nonneg _)
    linarith [hα.2]
  have hP_eq : P = (∏ i : Fin d, (u i : ℝ)) / ∏ i : Fin d, (1 - α + α * (u i : ℝ)) := by
    simp only [P, q, Finset.prod_div_distrib]
  rw [hP_eq, amhFun_apply]
  field_simp [hD_pos.ne']

/-- Genuine multivariate **Ali–Mikhail–Haq `d`-copula** for any dimension `d : ℕ`
and parameter `α ∈ [0, 1)`, constructed via the geometric frailty mixture representation. -/
def amhMultivariate (d : ℕ) (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    MultivariateCopula d where
  toFun u := amhFun d α u
  grounded' := by
    rintro u ⟨i, hi⟩
    have hprod : ∏ j : Fin d, (u j : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [amhFun_apply, hprod, mul_zero, zero_div]
  uniform_margin' i t := by
    rw [amhFun_apply]
    have hp1 : ∏ j : Fin d, (Function.update (1 : Fin d → unitInterval) i t j : ℝ) =
        (t : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (Function.update (1 : Fin d → unitInterval) i t j : ℝ) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; rfl
      rw [hrest, mul_one]
    have hp2 : ∏ j : Fin d,
        (1 - α + α * (Function.update (1 : Fin d → unitInterval) i t j : ℝ)) =
        1 - α + α * (t : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (1 - α + α * (Function.update (1 : Fin d → unitInterval) i t j : ℝ)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp
      rw [hrest, mul_one]
    rw [hp1, hp2, show (1 - α + α * (t : ℝ)) - α * (t : ℝ) = 1 - α by ring]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hα.2.ne')
  hyperrectVol_nonneg' a b hab := by
    let _ : IsProbabilityMeasure (amhFrailtyMeasure d α) :=
      isProbabilityMeasure_amhFrailtyMeasure d hα
    have hfun : (fun u : Fin d → unitInterval ↦ (amhFrailtyMeasure d α).real
        {p : ℕ × (Fin d → ℝ) | ∀ i : Fin d, amhFrailtyVar α i p ≤ (u i : ℝ)}) =
        amhFun d α := funext (amhFrailtyMeasure_real_sublevel hα)
    have hvol := hyperrectVol_measureReal_sublevel (amhFrailtyMeasure d α)
      (amhFrailtyVar (d := d) α) (measurable_amhFrailtyVar α) hab
    rw [← hfun, hvol]
    exact measureReal_nonneg

/-- Definitional unfolding of `amhMultivariate`. -/
theorem amhMultivariate_def (d : ℕ) (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (u : Fin d → unitInterval) :
    amhMultivariate d α hα u = amhFun d α u := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- Pointwise evaluation of `amhMultivariate`. -/
@[simp, grind =]
theorem amhMultivariate_apply (d : ℕ) (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (u : Fin d → unitInterval) :
    amhMultivariate d α hα u = amhFun d α u := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- Closed-form geometric-frailty series expansion of the multivariate AMH survival copula
`(amhMultivariate d α hα).survival u` for any `d : ℕ` and `α ∈ [0, 1)`. -/
theorem survival_amhMultivariate_eq_tsum {d : ℕ} (α : ℝ)
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (u : Fin d → unitInterval) :
    (amhMultivariate d α hα).survival u =
      ∑' k : ℕ, (1 - α) * α ^ k *
        ∏ i : Fin d, (1 - ((1 - (u i : ℝ)) / (1 - α * (u i : ℝ))) ^ (k + 1)) := by
  let _ : IsProbabilityMeasure (amhFrailtyMeasure d α) :=
    isProbabilityMeasure_amhFrailtyMeasure d hα
  have hfun : (fun w : Fin d → unitInterval ↦ (amhFrailtyMeasure d α).real
      {p : ℕ × (Fin d → ℝ) | ∀ i : Fin d, amhFrailtyVar α i p ≤ (w i : ℝ)}) =
      amhMultivariate d α hα := by
    ext w
    rw [amhMultivariate_apply, amhFrailtyMeasure_real_sublevel hα]
  have hab : (fun i : Fin d ↦ unitInterval.symm (u i)) ≤ 1 :=
    fun i ↦ unitInterval.le_one (unitInterval.symm (u i))
  have hvol := hyperrectVol_measureReal_sublevel (amhFrailtyMeasure d α)
    (amhFrailtyVar (d := d) α) (measurable_amhFrailtyVar α) hab
  rw [MultivariateCopula.survival_apply, ← hfun, hvol]
  let S : Set (ℕ × (Fin d → ℝ)) :=
    {p | ∀ i : Fin d, ((unitInterval.symm (u i) : unitInterval) : ℝ) < amhFrailtyVar α i p ∧
      amhFrailtyVar α i p ≤ 1}
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ i : Fin d,
        ({p | ((unitInterval.symm (u i) : unitInterval) : ℝ) < amhFrailtyVar α i p} ∩
          {p | amhFrailtyVar α i p ≤ 1}) := by
      ext p; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (measurable_amhFrailtyVar α i)).inter
        (measurableSet_le (measurable_amhFrailtyVar α i) measurable_const)
  let π : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ unitUniformMeasure
  let r : Fin d → ℝ := fun i ↦ (1 - (u i : ℝ)) / (1 - α * (u i : ℝ))
  have hr_mem : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have hden : 0 < 1 - α * (u i : ℝ) := by
      have : α * (u i : ℝ) ≤ α := mul_le_of_le_one_right hα.1 (unitInterval.le_one _)
      linarith [hα.2]
    refine ⟨div_nonneg (unitInterval.one_sub_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
    have : 0 ≤ (1 - α) * (u i : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hα.2.le) (unitInterval.nonneg _)
    linarith
  have hterm : ∀ k : ℕ, ((Measure.dirac k).prod π) S =
      ENNReal.ofReal (∏ i : Fin d, (1 - (r i) ^ (k + 1))) := fun k ↦ by
    rw [Measure.prod_apply hS_meas, lintegral_dirac' _ (.of_discrete)]
    have hae : (Prod.mk k ⁻¹' S : Set (Fin d → ℝ)) =ᵐ[π]
        Set.pi Set.univ fun i : Fin d ↦ Set.Ioi ((r i) ^ (k + 1)) := by
      filter_upwards [pi_unitUniformMeasure_ae_mem_Icc d] with y hy
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        Set.mem_Ioi, true_implies, unitInterval.coe_symm_eq]
      exact forall_congr' fun i ↦ by
        have hle1 : amhFrailtyVar α i (k, y) ≤ 1 := (amhFrailtyVar_mem_Icc hα (hy i)).2
        rw [and_iff_left hle1]
        exact lt_amhFrailtyVar_iff hα (hy i) (u i)
    rw [measure_congr hae, Measure.pi_pi]
    have hfac : ∀ i : Fin d, unitUniformMeasure (Set.Ioi ((r i) ^ (k + 1))) =
        ENNReal.ofReal (1 - (r i) ^ (k + 1)) := fun i ↦
      unitUniformMeasure_Ioi_of_mem_Icc
        ⟨pow_nonneg (hr_mem i).1 _, pow_le_one₀ (hr_mem i).1 (hr_mem i).2⟩
    simp_rw [hfac, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
      sub_nonneg.mpr (pow_le_one₀ (hr_mem i).1 (hr_mem i).2))]
  have hsum_eq : (amhFrailtyMeasure d α) S =
      ∑' k : ℕ, ENNReal.ofReal ((1 - α) * α ^ k * ∏ i : Fin d, (1 - (r i) ^ (k + 1))) := by
    rw [amhFrailtyMeasure, Measure.sum_apply _ hS_meas]
    refine tsum_congr fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, hterm k,
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k))]
  have hnn : ∀ k : ℕ, 0 ≤ (1 - α) * α ^ k * ∏ i : Fin d, (1 - (r i) ^ (k + 1)) := fun k ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k))
      (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (hr_mem i).1 (hr_mem i).2))
  have hle : ∀ k : ℕ, (1 - α) * α ^ k * ∏ i : Fin d, (1 - (r i) ^ (k + 1)) ≤
      (1 - α) * α ^ k := fun k ↦
    mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k))
      (Finset.prod_le_one₀
        (fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (hr_mem i).1 (hr_mem i).2))
        (fun i _ ↦ sub_le_self 1 (pow_nonneg (hr_mem i).1 _)))
  have hsum_geom : Summable (fun k : ℕ ↦ (1 - α) * α ^ k) :=
    (summable_geometric_of_lt_one hα.1 hα.2).mul_left (1 - α)
  have hsummable : Summable (fun k : ℕ ↦
      (1 - α) * α ^ k * ∏ i : Fin d, (1 - (r i) ^ (k + 1))) :=
    Summable.of_nonneg_of_le hnn hle hsum_geom
  change (amhFrailtyMeasure d α).real S = _
  rw [measureReal_def, hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hnn hsummable,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

private lemma one_sub_pow_tp2 {K M : ℕ} (hKM : K ≤ M) {b a : ℝ}
    (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    (1 - a ^ K) * (1 - b ^ M) ≤ (1 - b ^ K) * (1 - a ^ M) := by
  let S (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ Finset.range n, x ^ i
  have hgeom (n : ℕ) (x : ℝ) : 1 - x ^ n = (1 - x) * S n x := by
    simpa [S] using (mul_neg_geom_sum x n).symm
  have hsplit (x : ℝ) : S M x = S K x + ∑ j ∈ Finset.Ico K M, x ^ j := by
    dsimp [S]
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive _ (Nat.zero_le K) hKM]
  have hdiff : (1 - b ^ K) * (1 - a ^ M) - (1 - a ^ K) * (1 - b ^ M) =
      (1 - a) * (1 - b) * (S K b * ∑ j ∈ Finset.Ico K M, a ^ j -
        S K a * ∑ j ∈ Finset.Ico K M, b ^ j) := by
    rw [hgeom K b, hgeom M a, hgeom K a, hgeom M b, hsplit a, hsplit b]
    ring
  have hsum_eq : S K b * ∑ j ∈ Finset.Ico K M, a ^ j - S K a * ∑ j ∈ Finset.Ico K M, b ^ j =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ico K M, (b ^ i * a ^ j - a ^ i * b ^ j) := by
    dsimp [S]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hterm_nn : 0 ≤ ∑ i ∈ Finset.range K, ∑ j ∈ Finset.Ico K M,
      (b ^ i * a ^ j - a ^ i * b ^ j) := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hij : i ≤ j := (Finset.mem_range.mp hi).le.trans (Finset.mem_Ico.mp hj).1
    have hpow : j = i + (j - i) := (Nat.add_sub_cancel' hij).symm
    have hfact : b ^ i * a ^ j - a ^ i * b ^ j =
        (a * b) ^ i * (a ^ (j - i) - b ^ (j - i)) := by
      conv_lhs => rw [hpow, pow_add, pow_add]
      rw [mul_pow]; ring
    rw [hfact]
    exact mul_nonneg (pow_nonneg (mul_nonneg (hb0.trans hba) hb0) i)
      (sub_nonneg.mpr (pow_le_pow_left₀ hb0 hba _))
  have houter_nn : 0 ≤ (1 - a) * (1 - b) :=
    mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr (hba.trans ha1))
  rw [← sub_nonneg, hdiff, hsum_eq]
  exact mul_nonneg houter_nn hterm_nn

private lemma amh_marginal_tsum_eq {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    (∑' m : ℕ, (1 - α) * α ^ m * (1 - ((1 - w) / (1 - α * w)) ^ (m + 1))) = w := by
  let a : ℝ := (1 - w) / (1 - α * w)
  have hden : 0 < 1 - α * w := by
    have : α * w ≤ α := mul_le_of_le_one_right hα.1 hw.2
    linarith [hα.2]
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hw.2) hden.le
  have ha1 : a ≤ 1 := (div_le_one hden).mpr (by nlinarith [hα.2, hw.1])
  have haα0 : 0 ≤ α * a := mul_nonneg hα.1 ha0
  have haα1 : α * a < 1 := by
    have : α * a ≤ α := mul_le_of_le_one_right hα.1 ha1
    linarith [hα.2]
  have hsum1 : HasSum (fun m : ℕ ↦ (1 - α) * α ^ m) 1 := by
    have h := (hasSum_geometric_of_lt_one hα.1 hα.2).mul_left (1 - α)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hα.2.ne')] at h
  have hsum2 : HasSum (fun m : ℕ ↦ (1 - α) * α ^ m * a ^ (m + 1)) (1 - w) := by
    have heq : (fun m : ℕ ↦ (1 - α) * α ^ m * a ^ (m + 1)) =
        fun m : ℕ ↦ ((1 - α) * a) * (α * a) ^ m := by
      ext m; rw [pow_succ, mul_pow]; ring
    have h := (hasSum_geometric_of_lt_one haα0 haα1).mul_left ((1 - α) * a)
    have h1a : 1 - α * a = (1 - α) / (1 - α * w) := by
      dsimp only [a]
      field_simp [hden.ne']; ring
    have hval : (1 - α) * a * (1 - α * a)⁻¹ = 1 - w := by
      rw [h1a]
      dsimp only [a]
      field_simp [hden.ne', (sub_pos.mpr hα.2).ne']
    rw [heq]
    rwa [hval] at h
  have hsub := hsum1.sub hsum2
  have heq_sub : (fun m : ℕ ↦ (1 - α) * α ^ m - (1 - α) * α ^ m * a ^ (m + 1)) =
      fun m : ℕ ↦ (1 - α) * α ^ m * (1 - a ^ (m + 1)) := by
    ext m; ring
  rw [heq_sub] at hsub
  simpa using hsub.tsum_eq

private lemma amhMultivariate_survival_div_coord_anti {d : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (u : Fin d → unitInterval) (j : Fin d)
    (hu : ∀ i, 0 < (u i : ℝ)) {x y : unitInterval} (hx : 0 < (x : ℝ)) (hxy : x ≤ y) :
    (amhMultivariate d α hα).survival (Function.update u j y) /
        ∏ i : Fin d, (Function.update u j y i : ℝ) ≤
      (amhMultivariate d α hα).survival (Function.update u j x) /
        ∏ i : Fin d, (Function.update u j x i : ℝ) := by
  have hy : 0 < (y : ℝ) := hx.trans_le hxy
  have hpx : ∏ i : Fin d, (Function.update u j x i : ℝ) =
      (x : ℝ) * ∏ i ∈ Finset.univ.erase j, (u i : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hpy : ∏ i : Fin d, (Function.update u j y i : ℝ) =
      (y : ℝ) * ∏ i ∈ Finset.univ.erase j, (u i : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hP_pos : 0 < ∏ i ∈ Finset.univ.erase j, (u i : ℝ) := Finset.prod_pos fun i _ ↦ hu i
  let r (w : unitInterval) : ℝ := (1 - (w : ℝ)) / (1 - α * (w : ℝ))
  have hr_mem (w : unitInterval) : r w ∈ Set.Icc (0 : ℝ) 1 := by
    have hden : 0 < 1 - α * (w : ℝ) := by
      have : α * (w : ℝ) ≤ α := mul_le_of_le_one_right hα.1 (unitInterval.le_one _)
      linarith [hα.2]
    refine ⟨div_nonneg (unitInterval.one_sub_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
    have : 0 ≤ (1 - α) * (w : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hα.2.le) (unitInterval.nonneg _)
    linarith
  have hry_le_rx : r y ≤ r x := by
    have hdx : 0 < 1 - α * (x : ℝ) := by
      have : α * (x : ℝ) ≤ α := mul_le_of_le_one_right hα.1 (unitInterval.le_one _)
      linarith [hα.2]
    have hdy : 0 < 1 - α * (y : ℝ) := by
      have : α * (y : ℝ) ≤ α := mul_le_of_le_one_right hα.1 (unitInterval.le_one _)
      linarith [hα.2]
    dsimp only [r]
    rw [div_le_div_iff₀ hdy hdx]
    have hdiff : (1 - (x : ℝ)) * (1 - α * (y : ℝ)) - (1 - (y : ℝ)) * (1 - α * (x : ℝ)) =
        (1 - α) * ((y : ℝ) - x) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hα.2.le) (sub_nonneg.mpr (show (x : ℝ) ≤ y from hxy))]
  let p (k : ℕ) : ℝ := (1 - α) * α ^ k
  have hp_nn (k : ℕ) : 0 ≤ p k := mul_nonneg (sub_nonneg.mpr hα.2.le) (pow_nonneg hα.1 k)
  have hp_sum : Summable p := (summable_geometric_of_lt_one hα.1 hα.2).mul_left (1 - α)
  let g (k : ℕ) : ℝ := ∏ i ∈ Finset.univ.erase j, (1 - (r (u i)) ^ (k + 1))
  have hg_mem (k : ℕ) : g k ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (hr_mem _).1 (hr_mem _).2),
      Finset.prod_le_one₀
        (fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (hr_mem _).1 (hr_mem _).2))
        (fun i _ ↦ sub_le_self 1 (pow_nonneg (hr_mem _).1 _))⟩
  have hg_mono {k m : ℕ} (hkm : k ≤ m) : g k ≤ g m :=
    Finset.prod_le_prod₀
      (fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ (hr_mem _).1 (hr_mem _).2))
      (fun i _ ↦ sub_le_sub_left
        (pow_le_pow_of_le_one (hr_mem _).1 (hr_mem _).2 (Nat.add_le_add_right hkm 1)) 1)
  have hsurv_split (w : unitInterval) :
      (amhMultivariate d α hα).survival (Function.update u j w) =
        ∑' k : ℕ, p k * g k * (1 - (r w) ^ (k + 1)) := by
    rw [survival_amhMultivariate_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have hrest : ∏ i ∈ Finset.univ.erase j,
        (1 - ((1 - (Function.update u j w i : ℝ)) /
          (1 - α * (Function.update u j w i : ℝ))) ^ (k + 1)) = g k :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    dsimp only [p, r]; ring
  rw [hpx, hpy, hsurv_split y, hsurv_split x, ← div_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ hP_pos.le
  rw [div_le_div_iff₀ hy hx]
  let fx (m : ℕ) : ℝ := p m * (1 - (r x) ^ (m + 1))
  let fy (m : ℕ) : ℝ := p m * (1 - (r y) ^ (m + 1))
  let ay (k : ℕ) : ℝ := p k * g k * (1 - (r y) ^ (k + 1))
  let ax (k : ℕ) : ℝ := p k * g k * (1 - (r x) ^ (k + 1))
  have hfx_nn (m : ℕ) : 0 ≤ fx m :=
    mul_nonneg (hp_nn m) (sub_nonneg.mpr (pow_le_one₀ (hr_mem x).1 (hr_mem x).2))
  have hfy_nn (m : ℕ) : 0 ≤ fy m :=
    mul_nonneg (hp_nn m) (sub_nonneg.mpr (pow_le_one₀ (hr_mem y).1 (hr_mem y).2))
  have hay_nn (k : ℕ) : 0 ≤ ay k :=
    mul_nonneg (mul_nonneg (hp_nn k) (hg_mem k).1)
      (sub_nonneg.mpr (pow_le_one₀ (hr_mem y).1 (hr_mem y).2))
  have hax_nn (k : ℕ) : 0 ≤ ax k :=
    mul_nonneg (mul_nonneg (hp_nn k) (hg_mem k).1)
      (sub_nonneg.mpr (pow_le_one₀ (hr_mem x).1 (hr_mem x).2))
  have hfx_sum : Summable fx := Summable.of_nonneg_of_le hfx_nn
    (fun m ↦ mul_le_of_le_one_right (hp_nn m) (sub_le_self 1 (pow_nonneg (hr_mem x).1 _)))
    hp_sum
  have hfy_sum : Summable fy := Summable.of_nonneg_of_le hfy_nn
    (fun m ↦ mul_le_of_le_one_right (hp_nn m) (sub_le_self 1 (pow_nonneg (hr_mem y).1 _)))
    hp_sum
  have hay_sum : Summable ay := Summable.of_nonneg_of_le hay_nn
    (fun k ↦ mul_le_of_le_one_right (mul_nonneg (hp_nn k) (hg_mem k).1)
      (sub_le_self 1 (pow_nonneg (hr_mem y).1 _)) |>.trans
      (mul_le_of_le_one_right (hp_nn k) (hg_mem k).2))
    hp_sum
  have hax_sum : Summable ax := Summable.of_nonneg_of_le hax_nn
    (fun k ↦ mul_le_of_le_one_right (mul_nonneg (hp_nn k) (hg_mem k).1)
      (sub_le_self 1 (pow_nonneg (hr_mem x).1 _)) |>.trans
      (mul_le_of_le_one_right (hp_nn k) (hg_mem k).2))
    hp_sum
  have hx_eq : (x : ℝ) = ∑' m : ℕ, fx m := (amh_marginal_tsum_eq hα x.2).symm
  have hy_eq : (y : ℝ) = ∑' m : ℕ, fy m := (amh_marginal_tsum_eq hα y.2).symm
  rw [hx_eq, hy_eq]
  have hprod_sum1 : Summable (fun q : ℕ × ℕ ↦ ay q.1 * fx q.2) :=
    hay_sum.mul_of_nonneg hfx_sum hay_nn hfx_nn
  have hprod_sum2 : Summable (fun q : ℕ × ℕ ↦ ax q.1 * fy q.2) :=
    hax_sum.mul_of_nonneg hfy_sum hax_nn hfy_nn
  have hlhs_eq : (∑' k : ℕ, ay k) * (∑' m : ℕ, fx m) = ∑' q : ℕ × ℕ, ay q.1 * fx q.2 :=
    hay_sum.tsum_mul_tsum hfx_sum hprod_sum1
  have hrhs_eq : (∑' k : ℕ, ax k) * (∑' m : ℕ, fy m) = ∑' q : ℕ × ℕ, ax q.1 * fy q.2 :=
    hax_sum.tsum_mul_tsum hfy_sum hprod_sum2
  let F (q : ℕ × ℕ) : ℝ := ax q.1 * fy q.2 - ay q.1 * fx q.2
  have hF_sum : Summable F := hprod_sum2.sub hprod_sum1
  have hF_swap_sum : Summable (fun q : ℕ × ℕ ↦ F q.swap) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_sum
  have hF_swap_eq : (∑' q : ℕ × ℕ, F q.swap) = ∑' q : ℕ × ℕ, F q :=
    (Equiv.prodComm ℕ ℕ).tsum_eq F
  have hsymm_nn : ∀ q : ℕ × ℕ, 0 ≤ F q + F q.swap := fun ⟨k, m⟩ ↦ by
    have hpair_nn : ∀ a b : ℕ, a ≤ b → 0 ≤ F (a, b) + F (b, a) := fun a b hab ↦ by
      have hid : F (a, b) + F (b, a) = p a * p b * (g b - g a) *
          ((1 - (r y) ^ (a + 1)) * (1 - (r x) ^ (b + 1)) -
            (1 - (r x) ^ (a + 1)) * (1 - (r y) ^ (b + 1))) := by
        dsimp only [F, ax, ay, fx, fy]; ring
      rw [hid]
      have htp2 := one_sub_pow_tp2 (Nat.add_le_add_right hab 1)
        (hr_mem y).1 hry_le_rx (hr_mem x).2
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hp_nn a) (hp_nn b)) (sub_nonneg.mpr (hg_mono hab)))
        (sub_nonneg.mpr htp2)
    rcases le_total k m with hkm | hmk
    · exact hpair_nn k m hkm
    · rw [Prod.swap_prod_mk, add_comm]
      exact hpair_nn m k hmk
  have h2sum_nn : 0 ≤ 2 * ∑' q : ℕ × ℕ, F q := by
    have h2 : 2 * ∑' q : ℕ × ℕ, F q = ∑' q : ℕ × ℕ, (F q + F q.swap) := by
      rw [two_mul]
      conv_lhs =>
        arg 2
        rw [← hF_swap_eq]
      exact (hF_sum.tsum_add hF_swap_sum).symm
    rw [h2]
    exact tsum_nonneg hsymm_nn
  have hsum_nn : 0 ≤ ∑' q : ℕ × ℕ, F q := by linarith
  rw [← sub_nonneg, hrhs_eq, hlhs_eq, ← hprod_sum2.tsum_sub hprod_sum1]
  exact hsum_nn

private def amhPrefixVec {d : ℕ} (u v : Fin d → unitInterval) (n : ℕ) : Fin d → unitInterval :=
  fun i ↦ if i.val < n then v i else u i

private lemma amhMultivariate_survival_div_prod_antitoneOn {d : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    AntitoneOn
      (fun u : Fin d → unitInterval ↦ (amhMultivariate d α hα).survival u / ∏ i : Fin d, (u i : ℝ))
      {u : Fin d → unitInterval | ∀ i, 0 < (u i : ℝ)} := by
  intro u hu v hv huv
  let f (w : Fin d → unitInterval) : ℝ :=
    (amhMultivariate d α hα).survival w / ∏ i : Fin d, (w i : ℝ)
  change f v ≤ f u
  have hstep : ∀ n ≤ d, f (amhPrefixVec u v n) ≤ f u := fun n ↦ by
    induction n with
    | zero =>
      intro _
      have h0 : amhPrefixVec u v 0 = u := by ext i; simp [amhPrefixVec]
      rw [h0]
    | succ k ih =>
      intro hk
      have hk_lt : k < d := hk
      let w := amhPrefixVec u v k
      let k' : Fin d := ⟨k, hk_lt⟩
      have hw_pos : ∀ i : Fin d, 0 < (w i : ℝ) := fun i ↦ by
        dsimp only [w, amhPrefixVec]
        split_ifs
        · exact hv i
        · exact hu i
      have hpre : amhPrefixVec u v (k + 1) = Function.update w k' (v k') := by
        ext i
        rcases eq_or_ne i k' with rfl | hne
        · simp [amhPrefixVec, w, k']
        · have hv_ne : i.val ≠ k := fun h ↦ hne (Fin.ext h)
          simp [amhPrefixVec, w, k', hne, show i.val < k + 1 ↔ i.val < k by omega]
      have hself : w = Function.update w k' (u k') := by
        ext i
        rcases eq_or_ne i k' with rfl | hne <;> simp [amhPrefixVec, w, k', *]
      have hcoord := amhMultivariate_survival_div_coord_anti hα w k' hw_pos (hu k') (huv k')
      have hle_w : f (amhPrefixVec u v (k + 1)) ≤ f w := by
        dsimp only [f]
        rw [hpre]
        conv_rhs => rw [hself]
        exact hcoord
      exact hle_w.trans (ih (Nat.le_of_succ_le hk))
  have hd : amhPrefixVec u v d = v := by ext i; simp [amhPrefixVec, i.isLt]
  simpa only [hd] using hstep d le_rfl

/-- For any dimension `d ≥ 1`, `α ∈ [0, 1)`, and `M.copula = amhMultivariate d α hα`,
`M.seriesSurvivalCopulaRatio` is monotone on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem seriesSurvivalCopulaRatio_amhMultivariate_monotoneOn {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcop : M.copula = amhMultivariate d α hα) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} :=
  seriesSurvivalCopulaRatio_monotoneOn_of_fun M (amhMultivariate d α hα).survival
    (fun u ↦ by rw [hcop]) (amhMultivariate_survival_div_prod_antitoneOn hα)

/-- Bundled multivariate AMH (`α ∈ [0, 1)`) parallel and series ratio monotonicities and
stochastic orderings for `amhMultivariate d α hα` in arbitrary dimension `d ≥ 1`. -/
theorem theorem_3_8_amhMultivariate_pos {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (hcop : M.copula = amhMultivariate d α hα) :
    (AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw) ∧
    (MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw)) := by
  have hpar_anti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} :=
    parallelCopulaRatio_antitoneOn_of_fun M (amhFun d α)
      (fun u ↦ by rw [hcop, amhMultivariate_apply])
      (amhFun_div_prod_antitoneOn d ⟨hα.1, hα.2.le⟩)
  have hser_mono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} :=
    seriesSurvivalCopulaRatio_amhMultivariate_monotoneOn M hα hcop
  exact ⟨⟨hpar_anti, theorem_2_2_parallel_rhr_decr M hpar_anti⟩,
    ⟨hser_mono, theorem_2_3_series_hr_incr M hser_mono⟩⟩

/-- Direct multivariate parallel system ordering for `amhFun d α` (`α ∈ [0, 1]`):
`M.parallelCopulaRatio` is antitone, `T_P^D ≤_rhr T_P^I`, and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_8_amhFun_parallel_pos {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hcop : ∀ u, M.copula u = amhFun d α u) :
    AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  have hanti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} :=
    parallelCopulaRatio_antitoneOn_of_fun M (amhFun d α) hcop
      (amhFun_div_prod_antitoneOn d hα)
  exact ⟨hanti, theorem_2_2_parallel_rhr_decr M hanti⟩

/-- Direct multivariate parallel system ordering for `amhFun d α` (`α ∈ [-1, 0]`):
`M.parallelCopulaRatio` is monotone, `T_P^I ≤_rhr T_P^D`, and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_8_amhFun_parallel_neg {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    (hcop : ∀ u, M.copula u = amhFun d α u) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} :=
    parallelCopulaRatio_monotoneOn_of_fun M (amhFun d α) hcop
      (amhFun_div_prod_monotoneOn d hα)
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

/-- Direct multivariate series system ordering when the survival copula matches `amhFun d α`
(`α ∈ [0, 1]`): `M.seriesSurvivalCopulaRatio` is monotone, `T_S^I ≤_hr T_S^D`, and `≤_st`/`≤_mrl`
hold under the usual initial-survival and integrability hypotheses. -/
theorem theorem_3_8_amhFun_survival_series_pos {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hsurv : ∀ u, M.copula.survival u = amhFun d α u) :
    MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  have hmono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} :=
    seriesSurvivalCopulaRatio_monotoneOn_of_fun M (amhFun d α) hsurv
      (amhFun_div_prod_antitoneOn d hα)
  exact ⟨hmono, theorem_2_3_series_hr_incr M hmono⟩

/-- Direct multivariate series system ordering when the survival copula matches `amhFun d α`
(`α ∈ [-1, 0]`): `M.seriesSurvivalCopulaRatio` is antitone, `T_S^D ≤_hr T_S^I`, and `≤_st`/`≤_mrl`
hold under the usual initial-survival and integrability hypotheses. -/
theorem theorem_3_8_amhFun_survival_series_neg {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 0)
    (hsurv : ∀ u, M.copula.survival u = amhFun d α u) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} :=
    seriesSurvivalCopulaRatio_antitoneOn_of_fun M (amhFun d α) hsurv
      (amhFun_div_prod_monotoneOn d hα)
  exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

end MultivariateAMH

/-! ### 3. Section 3.8 Boundary and Odd-Dimension Non-Copula Errata -/

section AMHErrata

/-- At the boundary `α = 1`, `amhFun d 1 1 = 0 ≠ 1`, so `amhFun d 1` violates the
uniform-marginal copula axiom for every dimension `d ≥ 1`. -/
theorem amhFun_one_not_copula (d : ℕ) [NeZero d] :
    ¬ IsMultivariateCopula d (amhFun d 1) := by
  intro hcop
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hmarg := (isMultivariateCopula_iff.mp hcop).2.1 i₀ 1
  have hupd : Function.update (1 : Fin d → unitInterval) i₀ 1 = 1 := by
    ext j; by_cases hj : j = i₀ <;> simp [hj]
  rw [hupd] at hmarg
  simp [amhFun_apply] at hmarg

private lemma hyperrectVol_three_of_card_eq {f : (Fin 3 → unitInterval) → ℝ}
    {a b : Fin 3 → unitInterval} {φ : ℕ → ℝ}
    (hcard : ∀ S : Finset (Fin 3), f (boxVertex a b S) = φ S.card) :
    hyperrectVol f a b = φ 0 - 3 * φ 1 + 3 * φ 2 - φ 3 := by
  have hpow : (Finset.univ : Finset (Finset (Fin 3))) =
      (Finset.univ : Finset (Fin 3)).powerset := by
    ext S; simp
  rw [hyperrectVol_def, hpow]
  simp_rw [hcard]
  rw [Finset.sum_powerset]
  have hterm : ∀ j : ℕ,
      ∑ t ∈ (Finset.univ : Finset (Fin 3)).powersetCard j, (-1 : ℝ) ^ t.card * φ t.card =
        ((3 : ℕ).choose j : ℝ) * ((-1 : ℝ) ^ j * φ j) := fun j ↦ by
    simpa [nsmul_eq_mul, Finset.card_fin] using
      Finset.sum_powersetCard j (Finset.univ : Finset (Fin 3)) (fun k ↦ (-1 : ℝ) ^ k * φ k)
  simp_rw [hterm, Finset.card_fin]
  norm_num [Finset.sum_range_succ]
  ring

private lemma amhFun_three_boxVertex_eq (α : ℝ) (q : unitInterval) (S : Finset (Fin 3)) :
    amhFun 3 α (boxVertex (fun _ : Fin 3 ↦ q) 1 S) =
      (1 - α) * (q : ℝ) ^ S.card /
        ((1 - α + α * (q : ℝ)) ^ S.card - α * (q : ℝ) ^ S.card) := by
  let a : Fin 3 → unitInterval := fun _ ↦ q
  have hp1 : ∏ i : Fin 3, (boxVertex a 1 S i : ℝ) = (q : ℝ) ^ S.card := by
    have hite : ∏ i : Fin 3, (boxVertex a 1 S i : ℝ) =
        ∏ i : Fin 3, if i ∈ S then (q : ℝ) else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi, a]
    rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const, Finset.prod_const_one, mul_one]
  have hp2 : ∏ i : Fin 3, (1 - α + α * (boxVertex a 1 S i : ℝ)) =
      (1 - α + α * (q : ℝ)) ^ S.card := by
    have hite : ∏ i : Fin 3, (1 - α + α * (boxVertex a 1 S i : ℝ)) =
        ∏ i : Fin 3, if i ∈ S then (1 - α + α * (q : ℝ)) else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by
        by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi, a]
    rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [amhFun_apply, hp1, hp2]

/-- In dimension `d = 3`, `amhFun 3 (-(1 / 2))` fails the `3`-increasing property on
`[3/4, 1]^3` (`hyperrectVol = -1 / 1364`) and is therefore not a copula. -/
theorem amhFun_three_neg_half_not_copula :
    ¬ IsMultivariateCopula 3 (amhFun 3 (-(1 / 2))) := by
  intro hcop
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let a : Fin 3 → unitInterval := fun _ ↦ q
  have ha1 : a ≤ 1 := fun i ↦ unitInterval.le_one (a i)
  have hvol_nn := (isMultivariateCopula_iff.mp hcop).2.2 ha1
  have hvol_eq := hyperrectVol_three_of_card_eq
    (f := amhFun 3 (-(1 / 2))) (a := a) (b := 1)
    (φ := fun k ↦ (1 - (-(1 / 2 : ℝ))) * (3 / 4 : ℝ) ^ k /
      ((1 - (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) * (3 / 4 : ℝ)) ^ k -
        (-(1 / 2 : ℝ)) * (3 / 4 : ℝ) ^ k))
    fun S ↦ amhFun_three_boxVertex_eq (-(1 / 2)) q S
  norm_num at hvol_eq
  linarith

/-- In dimension `d = 3`, `amhFun 3 (-1)` fails the `3`-increasing property on
`[3/4, 1]^3` (`hyperrectVol = -11 / 646`) and is therefore not a copula. -/
theorem amhFun_three_neg_one_not_copula :
    ¬ IsMultivariateCopula 3 (amhFun 3 (-1)) := by
  intro hcop
  let q : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let a : Fin 3 → unitInterval := fun _ ↦ q
  have ha1 : a ≤ 1 := fun i ↦ unitInterval.le_one (a i)
  have hvol_nn := (isMultivariateCopula_iff.mp hcop).2.2 ha1
  have hvol_eq := hyperrectVol_three_of_card_eq
    (f := amhFun 3 (-1)) (a := a) (b := 1)
    (φ := fun k ↦ (1 - (-1 : ℝ)) * (3 / 4 : ℝ) ^ k /
      ((1 - (-1 : ℝ) + (-1 : ℝ) * (3 / 4 : ℝ)) ^ k -
        (-1 : ℝ) * (3 / 4 : ℝ) ^ k))
    fun S ↦ amhFun_three_boxVertex_eq (-1) q S
  norm_num at hvol_eq
  linarith

end AMHErrata

end Papers.arxiv_2503_21286
