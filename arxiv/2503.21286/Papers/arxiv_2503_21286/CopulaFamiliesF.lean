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

public import Papers.arxiv_2503_21286.CopulaFamiliesE
public import PaperLib.Probability.Copula.Archimedean.GumbelBarnett

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gumbel–Barnett Copula Family (Section 3.5, `C_6`)

Formalizes Section 3.5 (and the Gumbel–Barnett row of Table 1) of `arXiv:2503.21286v1`:

- `d`-variate Gumbel–Barnett expression `gumbelBarnettFun`, agreement with
  `Copula.gumbelBarnett` in dimension `d = 2` (`gumbelBarnettFun_two_eq_gumbelBarnett`), and
  zero-boundary extension `gumbelBarnettExt` covering `0 ≤ θ ≤ 1`;
- Exact dimension-parity analysis of Theorem 3.6 and Remark 3.5.1 (`gumbelBarnett_prod_log_eq`,
  `theorem_3_6_gumbelBarnettFun_ratio_even`, `theorem_3_6_biv_parallel_repaired`,
  `remark_3_5_1_gumbelBarnett_survival_series_repaired`,
  `remark_3_5_1_gumbelBarnettExt_survival_series_repaired`,
  `theorem_3_6_biv_series_from_distCopula`);
- Concrete `expMeasure 1` counterexamples to the reversed signs
  (`not_antitoneOn_gumbelBarnett_biv_parallel`, `not_hazardRateLe_indep_gumbelBarnett_survival`)
  and the `d = 3` non-copula theorem (`gumbelBarnettFun_three_not_copula`);
- Example 3.5.1 Gumbel-I bivariate exponential survival representation (`example_3_5_1_gumbelI` for
  all `0 ≤ λ₁₂ ≤ λ₁ λ₂`).

## Main declarations

- `Papers.«arxiv-2503.21286».gumbelBarnettFun`,
  `Papers.«arxiv-2503.21286».gumbelBarnettExt`,
  `Papers.«arxiv-2503.21286».theorem_3_6_gumbelBarnettFun_ratio_even`,
  `Papers.«arxiv-2503.21286».theorem_3_6_biv_parallel_repaired`,
  `Papers.«arxiv-2503.21286».not_antitoneOn_gumbelBarnett_biv_parallel`,
  `Papers.«arxiv-2503.21286».remark_3_5_1_gumbelBarnett_survival_series_repaired`,
  `Papers.«arxiv-2503.21286».remark_3_5_1_gumbelBarnettExt_survival_series_repaired`,
  `Papers.«arxiv-2503.21286».not_hazardRateLe_indep_gumbelBarnett_survival`,
  `Papers.«arxiv-2503.21286».theorem_3_6_biv_series_from_distCopula`,
  `Papers.«arxiv-2503.21286».gumbelBarnettFun_three_not_copula`,
  `Papers.«arxiv-2503.21286».gumbelIBivSurvival`,
  `Papers.«arxiv-2503.21286».example_3_5_1_gumbelI`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

section GumbelBarnett

private lemma cdf_expMeasure_of_nonneg {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    cdf (expMeasure r) t = 1 - Real.exp (-r * t) := by
  rw [cdf_expMeasure_eq hr, ite_eq_left_iff.mpr (fun h ↦ (h ht).elim), neg_mul]

/-- Multivariate Gumbel–Barnett function (`C_6` in Section 3.5):
`C_6(u) = (∏_{i=1}^d u_i) exp(-α ∏_{i=1}^d ln u_i)` for `u ∈ (0, 1]^d` and `0` when some
`u_i = 0`. -/
def gumbelBarnettFun (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i : Fin d, u i = 0 then 0
  else (∏ i : Fin d, (u i : ℝ)) * Real.exp (-α * ∏ i : Fin d, Real.log (u i : ℝ))

/-- Definitional unfolding of `gumbelBarnettFun`. -/
theorem gumbelBarnettFun_def (d : ℕ) (α : ℝ) :
    gumbelBarnettFun d α = fun u : Fin d → unitInterval ↦
      if ∃ i : Fin d, u i = 0 then 0
      else (∏ i : Fin d, (u i : ℝ)) * Real.exp (-α * ∏ i : Fin d, Real.log (u i : ℝ)) := (rfl)

/-- Pointwise evaluation of `gumbelBarnettFun` on strictly positive coordinates. -/
@[simp]
theorem gumbelBarnettFun_apply_of_pos {d : ℕ} (α : ℝ) {u : Fin d → unitInterval}
    (hu : ∀ i : Fin d, 0 < (u i : ℝ)) :
    gumbelBarnettFun d α u =
      (∏ i : Fin d, (u i : ℝ)) * Real.exp (-α * ∏ i : Fin d, Real.log (u i : ℝ)) := by
  have hnot : ¬ ∃ i : Fin d, u i = 0 := by
    rintro ⟨i, hi⟩
    have := hu i
    simp [hi] at this
  exact ite_eq_right (fun h ↦ (hnot h).elim)

/-- In dimension `d = 2`, `gumbelBarnettFun 2 θ` agrees with the canonical bivariate
Gumbel–Barnett copula `Copula.gumbelBarnett θ hθ₀ hθ₁` for all `θ ∈ (0, 1]`. -/
theorem gumbelBarnettFun_two_eq_gumbelBarnett {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (u v : unitInterval) :
    gumbelBarnettFun 2 θ ![u, v] = Copula.gumbelBarnett θ hθ₀ hθ₁ u v := by
  by_cases hu : (u : ℝ) = 0
  · have hu0 : u = 0 := Subtype.ext hu
    rw [gumbelBarnettFun, ite_eq_left ⟨0, by simp [hu0]⟩, hu0, Copula.zero_left]
  · by_cases hv : (v : ℝ) = 0
    · have hv0 : v = 0 := Subtype.ext hv
      rw [gumbelBarnettFun, ite_eq_left ⟨1, by simp [hv0]⟩, hv0, Copula.zero_right]
    · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
      have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv)
      have hall : ∀ i : Fin 2, 0 < ((![u, v] i : unitInterval) : ℝ) := by
        intro i; fin_cases i
        · exact hu_pos
        · exact hv_pos
      rw [gumbelBarnettFun_apply_of_pos θ hall,
        Copula.gumbelBarnett_apply_of_pos hθ₀ hθ₁ hu_pos hv_pos,
        Fin.prod_univ_two, Fin.prod_univ_two]
      change ((u : ℝ) * (v : ℝ)) * Real.exp (-θ * (Real.log (u : ℝ) * Real.log (v : ℝ))) =
        (u : ℝ) * (v : ℝ) * Real.exp (-θ * Real.log (u : ℝ) * Real.log (v : ℝ))
      congr 2; ring

/-- Parity identity for the log-product in `gumbelBarnettFun`:
`∏_{i=1}^d ln u_i = (-1)^d ∏_{i=1}^d (-ln u_i)`. -/
theorem gumbelBarnett_prod_log_eq (d : ℕ) (u : Fin d → unitInterval) :
    (∏ i : Fin d, Real.log (u i : ℝ)) =
      (-1 : ℝ) ^ d * ∏ i : Fin d, (-Real.log (u i : ℝ)) := by
  have h : ∀ i : Fin d, Real.log (u i : ℝ) = (-1 : ℝ) * (-Real.log (u i : ℝ)) := fun i ↦ by ring
  conv_lhs => arg 2; ext i; rw [h i]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hga)

/-- For even `d` (`Even d`) and `α ≥ 0`, since `(-1)^d = 1`, the Gumbel–Barnett ratio
`C_6(u(t)) / ∏ u_i(t) = exp(-α ∏ (-ln u_i(t)))` is nondecreasing (`MonotoneOn`) on
`{t ≥ 0 | 0 < ∏ u_i(t)}` and the survival ratio `C_6(û(t)) / ∏ û_i(t)` is nonincreasing
(`AntitoneOn`) on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem theorem_3_6_gumbelBarnettFun_ratio_even {d : ℕ} [NeZero d] (hd : Even d) {α : ℝ}
    (hα : 0 ≤ α) (M : DependentComponentModel d) :
    MonotoneOn
        (fun t ↦ gumbelBarnettFun d α (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t)
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      AntitoneOn
        (fun t ↦ gumbelBarnettFun d α (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
          ∏ i : Fin d, survivalFun (M.marginal i) t)
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  have hpow1 : (-1 : ℝ) ^ d = 1 := hd.neg_one_pow
  refine ⟨?_, ?_⟩
  · intro s hs t ht hst
    dsimp only
    have hpos : ∀ r : ℝ, 0 < ∏ i : Fin d, cdf (M.marginal i) r →
        ∀ i : Fin d, 0 < cdf (M.marginal i) r := by
      intro r hr i
      by_contra hle
      have hi0 : cdf (M.marginal i) r = 0 :=
        le_antisymm (not_lt.mp hle) (cdf_nonneg _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0] at hr
      exact lt_irrefl 0 hr
    have hs_pos := hpos s hs.2
    have ht_pos := hpos t ht.2
    have hprod_le :
        ∏ i : Fin d, (-Real.log (cdf (M.marginal i) t)) ≤
          ∏ i : Fin d, (-Real.log (cdf (M.marginal i) s)) :=
      prod_le_prod_nonneg Finset.univ
        (fun i _ ↦ neg_nonneg.mpr (Real.log_nonpos (ht_pos i).le (cdf_le_one _ _)))
        (fun i _ ↦ neg_le_neg (Real.log_le_log (hs_pos i) (monotone_cdf _ hst)))
    have hratio : ∀ r : ℝ, 0 < ∏ i : Fin d, cdf (M.marginal i) r →
        gumbelBarnettFun d α (fun i ↦ cdfUnit (M.marginal i) r) /
          ∏ i : Fin d, cdf (M.marginal i) r =
        Real.exp (-α * ∏ i : Fin d, (-Real.log (cdf (M.marginal i) r))) := by
      intro r hr
      rw [gumbelBarnettFun_apply_of_pos α
          (fun i ↦ (coe_cdfUnit (M.marginal i) r).symm ▸ hpos r hr i),
        gumbelBarnett_prod_log_eq, hpow1, one_mul]
      simp_rw [coe_cdfUnit]
      exact mul_div_cancel_left₀ _ hr.ne'
    rw [hratio s hs.2, hratio t ht.2]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · intro s hs t ht hst
    dsimp only
    have hpos : ∀ r : ℝ, 0 < ∏ i : Fin d, survivalFun (M.marginal i) r →
        ∀ i : Fin d, 0 < survivalFun (M.marginal i) r := by
      intro r hr i
      by_contra hle
      have hi0 : survivalFun (M.marginal i) r = 0 :=
        le_antisymm (not_lt.mp hle) (survivalFun_nonneg _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0] at hr
      exact lt_irrefl 0 hr
    have hs_pos := hpos s hs.2
    have ht_pos := hpos t ht.2
    have hprod_le :
        ∏ i : Fin d, (-Real.log (survivalFun (M.marginal i) s)) ≤
          ∏ i : Fin d, (-Real.log (survivalFun (M.marginal i) t)) :=
      prod_le_prod_nonneg Finset.univ
        (fun i _ ↦ neg_nonneg.mpr (Real.log_nonpos (hs_pos i).le (survivalFun_le_one _ _)))
        (fun i _ ↦ neg_le_neg (Real.log_le_log (ht_pos i) (antitone_survivalFun _ hst)))
    have hratio : ∀ r : ℝ, 0 < ∏ i : Fin d, survivalFun (M.marginal i) r →
        gumbelBarnettFun d α (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) r)) /
          ∏ i : Fin d, survivalFun (M.marginal i) r =
        Real.exp (-α * ∏ i : Fin d, (-Real.log (survivalFun (M.marginal i) r))) := by
      intro r hr
      rw [gumbelBarnettFun_apply_of_pos α
          (fun i ↦ (M.coe_symm_cdfUnit i r).symm ▸ hpos r hr i),
        gumbelBarnett_prod_log_eq, hpow1, one_mul]
      simp_rw [M.coe_symm_cdfUnit]
      exact mul_div_cancel_left₀ _ hr.ne'
    rw [hratio t ht.2, hratio s hs.2]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- For `M` with bivariate Gumbel–Barnett copula `Copula.gumbelBarnett θ hθ₀ hθ₁` (`0 < θ ≤ 1`),
`M.parallelCopulaRatio` is nondecreasing (`MonotoneOn`), yielding `T_P^I ≤_rhr T_P^D` and
`T_P^I ≤_st T_P^D`. -/
theorem theorem_3_6_biv_parallel_repaired
    (M : DependentComponentModel 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm
      (Copula.gumbelBarnett θ hθ₀ hθ₁)) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
    have hraw := (theorem_3_6_gumbelBarnettFun_ratio_even (by decide : Even 2) hθ₀.le M).1
    refine hraw.congr fun t _ ↦ ?_
    rw [M.parallelCopulaRatio_apply, hcop, MultivariateCopula.equivBivariate_symm_apply,
      ← gumbelBarnettFun_two_eq_gumbelBarnett hθ₀ hθ₁]
    exact congrArg (fun u ↦ gumbelBarnettFun 2 θ u / _) (by ext i; fin_cases i <;> rfl)
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

/-- Concrete counterexample on i.i.d. unit exponential marginals (`expMeasure 1`) with
`Copula.gumbelBarnett 1` showing that `M.parallelCopulaRatio` is not antitone. -/
theorem not_antitoneOn_gumbelBarnett_biv_parallel
    (M : DependentComponentModel 2)
    (hmarg : ∀ i : Fin 2, M.marginal i = expMeasure 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm
      (Copula.gumbelBarnett 1 zero_lt_one le_rfl)) :
    ¬ AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  intro hanti
  have hc1 : cdf (expMeasure 1) 1 = 1 - Real.exp (-1) := by
    simpa using cdf_expMeasure_of_nonneg zero_lt_one zero_le_one
  have hc2 : cdf (expMeasure 1) 2 = 1 - Real.exp (-2) := by
    simpa using cdf_expMeasure_of_nonneg zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
  have hu1_pos : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hu1_lt_u2 : 1 - Real.exp (-1) < 1 - Real.exp (-2) :=
    sub_lt_sub_left (Real.exp_lt_exp.mpr (by norm_num)) 1
  have hu2_lt_one : 1 - Real.exp (-2) < 1 :=
    sub_lt_self 1 (Real.exp_pos _)
  have hs_mem : (1 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
    refine ⟨zero_le_one, ?_⟩
    rw [Fin.prod_univ_two, hmarg 0, hmarg 1, hc1]
    exact mul_pos hu1_pos hu1_pos
  have ht_mem : (2 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
    refine ⟨by norm_num, ?_⟩
    rw [Fin.prod_univ_two, hmarg 0, hmarg 1, hc2]
    exact mul_pos (hu1_pos.trans hu1_lt_u2) (hu1_pos.trans hu1_lt_u2)
  have hle := hanti hs_mem ht_mem (by norm_num : (1 : ℝ) ≤ 2)
  have heval : ∀ r : ℝ, 0 < cdf (expMeasure 1) r →
      M.parallelCopulaRatio r = Real.exp (-((-Real.log (cdf (expMeasure 1) r)) ^ 2)) := by
    intro r hr
    rw [M.parallelCopulaRatio_apply, hcop,
      MultivariateCopula.equivBivariate_symm_apply,
      Copula.gumbelBarnett_apply_of_pos zero_lt_one le_rfl
        ((coe_cdfUnit _ r).symm ▸ (hmarg 0).symm ▸ hr)
        ((coe_cdfUnit _ r).symm ▸ (hmarg 1).symm ▸ hr),
      Fin.prod_univ_two]
    simp_rw [coe_cdfUnit, hmarg]
    rw [mul_div_cancel_left₀ _ (mul_pos hr hr).ne']
    congr 1; ring
  rw [heval 2 (hc2 ▸ hu1_pos.trans hu1_lt_u2), heval 1 (hc1 ▸ hu1_pos),
    hc1, hc2, Real.exp_le_exp] at hle
  have hl1 : 0 < -Real.log (1 - Real.exp (-1)) :=
    neg_pos.mpr (Real.log_neg hu1_pos (hu1_lt_u2.trans hu2_lt_one))
  have hl2 : 0 < -Real.log (1 - Real.exp (-2)) :=
    neg_pos.mpr (Real.log_neg (hu1_pos.trans hu1_lt_u2) hu2_lt_one)
  have hlog_lt : -Real.log (1 - Real.exp (-2)) < -Real.log (1 - Real.exp (-1)) :=
    neg_lt_neg (Real.log_lt_log hu1_pos hu1_lt_u2)
  nlinarith

/-- When `M.copula.survival` is the bivariate Gumbel–Barnett copula
`Copula.gumbelBarnett θ hθ₀ hθ₁` (`0 < θ ≤ 1`), `M.seriesSurvivalCopulaRatio` is nonincreasing
(`AntitoneOn`), yielding `T_S^D ≤_hr T_S^I`, `T_S^D ≤_st T_S^I`, and `T_S^D ≤_mrl T_S^I`. -/
theorem remark_3_5_1_gumbelBarnett_survival_series_repaired
    (M : DependentComponentModel 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hsurv : M.copula.survival = MultivariateCopula.equivBivariate.symm
      (Copula.gumbelBarnett θ hθ₀ hθ₁)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
    have hraw := (theorem_3_6_gumbelBarnettFun_ratio_even (by decide : Even 2) hθ₀.le M).2
    refine hraw.congr fun t _ ↦ ?_
    rw [M.seriesSurvivalCopulaRatio_apply, hsurv, MultivariateCopula.equivBivariate_symm_apply,
      ← gumbelBarnettFun_two_eq_gumbelBarnett hθ₀ hθ₁]
    exact congrArg (fun u ↦ gumbelBarnettFun 2 θ u / _) (by ext i; fin_cases i <;> rfl)
  exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

/-- Concrete counterexample on unit exponential marginals (`expMeasure 1`) with survival copula
`Copula.gumbelBarnett 1` disproving `T_S^I ≤_hr T_S^D`. -/
theorem not_hazardRateLe_indep_gumbelBarnett_survival
    (M : DependentComponentModel 2)
    (hmarg : ∀ i : Fin 2, M.marginal i = expMeasure 1)
    (hsurv : M.copula.survival = MultivariateCopula.equivBivariate.symm
      (Copula.gumbelBarnett 1 zero_lt_one le_rfl)) :
    ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw := by
  intro hhr
  have hs_eval : ∀ r : ℝ, 0 ≤ r → survivalFun M.seriesLaw r = Real.exp (-2 * r - r ^ 2) := by
    intro r hr
    have hu : ∀ i : Fin 2, survivalFun (M.marginal i) r = Real.exp (-r) := fun i ↦ by
      rw [hmarg i]; simpa using survivalFun_expMeasure_of_nonneg zero_lt_one hr
    rw [M.survivalFun_seriesLaw, hsurv, MultivariateCopula.equivBivariate_symm_apply,
      Copula.gumbelBarnett_apply_of_pos zero_lt_one le_rfl
        ((M.coe_symm_cdfUnit 0 r).symm ▸ (hu 0).symm ▸ Real.exp_pos _)
        ((M.coe_symm_cdfUnit 1 r).symm ▸ (hu 1).symm ▸ Real.exp_pos _)]
    simp_rw [M.coe_symm_cdfUnit, hu, Real.log_exp]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hi_eval : ∀ r : ℝ, 0 ≤ r → survivalFun M.seriesIndepLaw r = Real.exp (-2 * r) := by
    intro r hr
    rw [M.survivalFun_seriesIndepLaw, Fin.prod_univ_two, hmarg 0, hmarg 1]
    have h1 : survivalFun (expMeasure 1) r = Real.exp (-r) := by
      simpa using survivalFun_expMeasure_of_nonneg zero_lt_one hr
    rw [h1, ← Real.exp_add]
    congr 1; ring
  have h12 := (hazardRateLe_iff (μ := M.seriesIndepLaw) (ν := M.seriesLaw)).mp hhr
    (s := 1) (t := 2) (by norm_num) (by norm_num)
  rw [hs_eval 1 zero_le_one, hs_eval 2 (by norm_num),
    hi_eval 1 zero_le_one, hi_eval 2 (by norm_num),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h12
  linarith

private lemma gumbelBarnett_convexOn_cdf {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (v : unitInterval) (hv1 : (v : ℝ) < 1) :
    ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ (Copula.gumbelBarnett θ hθ₀ hθ₁).cdf x v) := by
  by_cases hv0 : (v : ℝ) = 0
  · have hvz : v = 0 := Subtype.ext hv0
    have hcongr : Set.EqOn (fun x ↦ (Copula.gumbelBarnett θ hθ₀ hθ₁).cdf x v)
        (fun _ ↦ (0 : ℝ)) (Set.Icc 0 1) := by
      intro x hx; dsimp only
      rw [(Copula.gumbelBarnett θ hθ₀ hθ₁).cdf_of_mem_Icc hx v.2, hvz, Copula.zero_right]
    exact (convexOn_const (0 : ℝ) (convex_Icc 0 1)).congr hcongr.symm
  · have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 (Ne.symm hv0)
    let p : ℝ := 1 - θ * Real.log (v : ℝ)
    have hp_ge1 : 1 ≤ p := by
      dsimp only [p]
      have : θ * Real.log (v : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθ₀.le (Real.log_nonpos hv_pos.le hv1.le)
      linarith
    have hcongr : Set.EqOn (fun x ↦ (v : ℝ) * x ^ p)
        (fun x ↦ (Copula.gumbelBarnett θ hθ₀ hθ₁).cdf x v) (Set.Icc 0 1) := by
      intro x hx; dsimp only
      rw [(Copula.gumbelBarnett θ hθ₀ hθ₁).cdf_of_mem_Icc hx v.2]
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have hz : (⟨0, hx⟩ : unitInterval) = 0 := Subtype.ext rfl
        rw [hz, Copula.zero_left, Real.zero_rpow (zero_lt_one.trans_le hp_ge1).ne', mul_zero]
      · rw [Copula.gumbelBarnett_apply_of_pos hθ₀ hθ₁ hx_pos hv_pos,
          Real.rpow_def_of_pos hx_pos]
        dsimp only [p]
        calc (v : ℝ) * Real.exp (Real.log x * (1 - θ * Real.log (v : ℝ)))
            = (v : ℝ) *
                (Real.exp (Real.log x) * Real.exp (-θ * Real.log x * Real.log (v : ℝ))) := by
              rw [← Real.exp_add]; congr 2; ring
          _ = x * (v : ℝ) * Real.exp (-θ * Real.log x * Real.log (v : ℝ)) := by
              rw [Real.exp_log hx_pos]; ring
    exact ((convexOn_rpow hp_ge1).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)).smul
      hv_pos.le |>.congr hcongr

/-- When `M.copula` itself is `Copula.gumbelBarnett θ hθ₀ hθ₁` (`0 < θ ≤ 1`), the survival-copula
ratio `Ĉ_6(û(t)) / ∏ û_i(t)` is nonincreasing (`AntitoneOn`), yielding `T_S^D ≤_hr T_S^I`
(and `T_S^D ≤_st T_S^I`, `T_S^D ≤_mrl T_S^I`). -/
theorem theorem_3_6_biv_series_from_distCopula
    (M : DependentComponentModel 2) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm
      (Copula.gumbelBarnett θ hθ₀ hθ₁)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} :=
    seriesSurvivalRatio_antitoneOn_of_convexOn_cdf M (Copula.gumbelBarnett θ hθ₀ hθ₁)
      (Copula.swap_gumbelBarnett hθ₀ hθ₁) hcop (gumbelBarnett_convexOn_cdf hθ₀ hθ₁)
  exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

/-- For `d = 3` and any `α > 0`, the multivariate Gumbel–Barnett formula `gumbelBarnettFun 3 α`
is not a valid `3`-copula (exceeding the Fréchet–Hoeffding upper bound near `(0, 0, 0)`). -/
theorem gumbelBarnettFun_three_not_copula {α : ℝ} (hα : 0 < α) :
    ¬ IsMultivariateCopula 3 (gumbelBarnettFun 3 α) := by
  intro hcop
  let C' := MultivariateCopula.ofIsMultivariateCopula (gumbelBarnettFun 3 α) hcop
  let y : ℝ := 2 / α + 1
  have hy_pos : 0 < y := by positivity
  let c : ℝ := Real.exp (-y)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let u : Fin 3 → unitInterval := fun _ ↦ ⟨c, hc_pos.le, hc_le⟩
  have hle : C' u ≤ (u 0 : ℝ) := by
    have hup := C'.le_frechetUpper u
    rw [MultivariateCopula.frechetUpper_apply] at hup
    exact hup.trans (Finset.inf'_le (fun i ↦ (u i : ℝ)) (Finset.mem_univ (0 : Fin 3)))
  rw [MultivariateCopula.ofIsMultivariateCopula_apply,
    gumbelBarnettFun_apply_of_pos α (fun _ ↦ hc_pos)] at hle
  simp only [u, Finset.prod_const, Finset.card_fin] at hle
  dsimp only [c] at hle
  rw [Real.log_exp] at hle
  have hval : (Real.exp (-y)) ^ 3 * Real.exp (-α * (-y) ^ 3) =
      Real.exp (-3 * y + α * y ^ 3) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hval] at hle
  have hlt : -y < -3 * y + α * y ^ 3 := by
    have h1 : 2 < α * y ^ 2 := by
      dsimp only [y]
      have hsq : α * (2 / α + 1) ^ 2 = 4 / α + 4 + α := by field_simp [hα.ne']; ring
      rw [hsq]
      linarith [div_pos (by norm_num : (0 : ℝ) < 4) hα]
    have h2 : 2 * y < (α * y ^ 2) * y := mul_lt_mul_of_pos_right h1 hy_pos
    linarith [show (α * y ^ 2) * y = α * y ^ 3 by ring]
  exact not_lt.mpr (Real.exp_le_exp.mp hle) hlt

/-- Bivariate Gumbel–Barnett copula extended to the independence boundary `θ = 0`:
`Copula.indep` when `θ = 0` and `Copula.gumbelBarnett θ` when `0 < θ ≤ 1`. -/
@[expose]
def gumbelBarnettExt (θ : ℝ) (_hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : Copula :=
  if h : 0 < θ then Copula.gumbelBarnett θ h hθ₁ else Copula.indep

/-- Definitional unfolding of `gumbelBarnettExt`. -/
theorem gumbelBarnettExt_def (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    gumbelBarnettExt θ hθ₀ hθ₁ =
      if h : 0 < θ then Copula.gumbelBarnett θ h hθ₁ else Copula.indep := rfl

/-- At `θ = 0`, `gumbelBarnettExt` reduces to the bivariate independence copula `Copula.indep`. -/
@[simp]
theorem gumbelBarnettExt_zero (h0 : (0 : ℝ) ≤ 0) (h1 : (0 : ℝ) ≤ 1) :
    gumbelBarnettExt 0 h0 h1 = Copula.indep := by
  rw [gumbelBarnettExt_def]; split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- For `0 < θ ≤ 1`, `gumbelBarnettExt` agrees with `Copula.gumbelBarnett`. -/
theorem gumbelBarnettExt_eq_of_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    gumbelBarnettExt θ hθ₀.le hθ₁ = Copula.gumbelBarnett θ hθ₀ hθ₁ := by
  rw [gumbelBarnettExt_def]; split_ifs; rfl

/-- Pointwise evaluation of `gumbelBarnettExt` on strictly positive coordinates `(0, 1]^2`. -/
theorem gumbelBarnettExt_apply_of_pos {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {u v : unitInterval} (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) :
    gumbelBarnettExt θ hθ₀ hθ₁ u v =
      (u : ℝ) * (v : ℝ) * Real.exp (-θ * Real.log (u : ℝ) * Real.log (v : ℝ)) := by
  by_cases hpos : 0 < θ
  · rw [gumbelBarnettExt_eq_of_pos hpos hθ₁, Copula.gumbelBarnett_apply_of_pos hpos hθ₁ hu hv]
  · have hθz : θ = 0 := le_antisymm (not_lt.mp hpos) hθ₀
    subst hθz
    rw [gumbelBarnettExt_zero, Copula.indep_apply]
    simp

/-- Symmetry of `gumbelBarnettExt`: `(gumbelBarnettExt θ hθ₀ hθ₁).swap = gumbelBarnettExt θ`. -/
@[simp]
theorem swap_gumbelBarnettExt {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (gumbelBarnettExt θ hθ₀ hθ₁).swap = gumbelBarnettExt θ hθ₀ hθ₁ := by
  by_cases hpos : 0 < θ
  · rw [gumbelBarnettExt_eq_of_pos hpos hθ₁, Copula.swap_gumbelBarnett]
  · have hθz : θ = 0 := le_antisymm (not_lt.mp hpos) hθ₀
    subst hθz
    rw [gumbelBarnettExt_zero, Copula.swap_indep]

/-- Extended Remark 3.5.1 covering the full `0 ≤ θ ≤ 1` boundary (including independence `θ = 0`):
when `M.copula.survival` is `gumbelBarnettExt θ hθ₀ hθ₁`, `M.seriesSurvivalCopulaRatio` is
nonincreasing (`AntitoneOn`), yielding `T_S^D ≤_hr T_S^I`, `T_S^D ≤_st T_S^I`, and
`T_S^D ≤_mrl T_S^I`. -/
theorem remark_3_5_1_gumbelBarnettExt_survival_series_repaired
    (M : DependentComponentModel 2) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hsurv : M.copula.survival = MultivariateCopula.equivBivariate.symm
      (gumbelBarnettExt θ hθ₀ hθ₁)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) := by
  by_cases hpos : 0 < θ
  · rw [gumbelBarnettExt_eq_of_pos hpos hθ₁] at hsurv
    exact remark_3_5_1_gumbelBarnett_survival_series_repaired M hpos hθ₁ hsurv
  · have hθz : θ = 0 := le_antisymm (not_lt.mp hpos) hθ₀
    subst hθz
    rw [gumbelBarnettExt_zero] at hsurv
    have hanti : AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
      intro s hs t ht _
      have hratio : ∀ r, 0 < ∏ i : Fin 2, survivalFun (M.marginal i) r →
          M.seriesSurvivalCopulaRatio r = 1 := fun r hr ↦ by
        rw [M.seriesSurvivalCopulaRatio_apply, hsurv, MultivariateCopula.equivBivariate_symm_apply,
          Copula.indep_apply, Fin.prod_univ_two]
        simp_rw [M.coe_symm_cdfUnit]
        rw [div_self (by simpa [Fin.prod_univ_two] using hr.ne')]
      rw [hratio t ht.2, hratio s hs.2]
    exact ⟨hanti, theorem_2_3_series_hr_decr M hanti⟩

/-- Joint survival function of the Gumbel-I bivariate exponential distribution:
`S(x_1, x_2) = exp(-λ_1 x_1 - λ_2 x_2 - λ_{12} x_1 x_2)`. -/
def gumbelIBivSurvival (lam1 lam2 lam12 x1 x2 : ℝ) : ℝ :=
  Real.exp (-lam1 * x1 - lam2 * x2 - lam12 * x1 * x2)

/-- Definitional unfolding of `gumbelIBivSurvival`. -/
theorem gumbelIBivSurvival_def (lam1 lam2 lam12 x1 x2 : ℝ) :
    gumbelIBivSurvival lam1 lam2 lam12 x1 x2 =
      Real.exp (-lam1 * x1 - lam2 * x2 - lam12 * x1 * x2) := (rfl)

/-- Pointwise evaluation of `gumbelIBivSurvival`. -/
@[simp]
theorem gumbelIBivSurvival_apply (lam1 lam2 lam12 x1 x2 : ℝ) :
    gumbelIBivSurvival lam1 lam2 lam12 x1 x2 =
      Real.exp (-lam1 * x1 - lam2 * x2 - lam12 * x1 * x2) := (rfl)

/-- For `λ_1, λ_2 > 0`, `0 ≤ λ_{12} ≤ λ_1 λ_2`, and `x_1, x_2 ≥ 0`, the Gumbel-I bivariate
survival function equals `gumbelBarnettExt (λ_{12} / (λ_1 λ_2))` evaluated at the exponential
marginal survivals `û_i(x_i) = exp(-λ_i x_i)`. -/
theorem example_3_5_1_gumbelI {lam1 lam2 lam12 x1 x2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (h12_nonneg : 0 ≤ lam12)
    (h12_le : lam12 ≤ lam1 * lam2) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    gumbelIBivSurvival lam1 lam2 lam12 x1 x2 =
      gumbelBarnettExt (lam12 / (lam1 * lam2))
        (div_nonneg h12_nonneg (mul_pos hlam1 hlam2).le)
        ((div_le_one (mul_pos hlam1 hlam2)).mpr h12_le)
        ⟨survivalFun (expMeasure lam1) x1, survivalFun_nonneg _ _, survivalFun_le_one _ _⟩
        ⟨survivalFun (expMeasure lam2) x2, survivalFun_nonneg _ _, survivalFun_le_one _ _⟩ := by
  have hu1 : survivalFun (expMeasure lam1) x1 = Real.exp (-lam1 * x1) :=
    survivalFun_expMeasure_of_nonneg hlam1 hx1
  have hu2 : survivalFun (expMeasure lam2) x2 = Real.exp (-lam2 * x2) :=
    survivalFun_expMeasure_of_nonneg hlam2 hx2
  let u1 : unitInterval :=
    ⟨survivalFun (expMeasure lam1) x1, survivalFun_nonneg _ _, survivalFun_le_one _ _⟩
  let u2 : unitInterval :=
    ⟨survivalFun (expMeasure lam2) x2, survivalFun_nonneg _ _, survivalFun_le_one _ _⟩
  have hu1_pos : 0 < (u1 : ℝ) := by dsimp [u1]; rw [hu1]; exact Real.exp_pos _
  have hu2_pos : 0 < (u2 : ℝ) := by dsimp [u2]; rw [hu2]; exact Real.exp_pos _
  change gumbelIBivSurvival lam1 lam2 lam12 x1 x2 = gumbelBarnettExt _ _ _ u1 u2
  rw [gumbelBarnettExt_apply_of_pos _ _ hu1_pos hu2_pos]
  dsimp only [u1, u2]
  simp only [hu1, hu2, Real.log_exp, gumbelIBivSurvival_apply]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp [hlam1.ne', hlam2.ne']
  ring

end GumbelBarnett

end Papers.arxiv_2503_21286

end
