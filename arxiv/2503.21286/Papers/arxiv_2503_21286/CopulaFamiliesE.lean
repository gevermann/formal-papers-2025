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

public import Papers.arxiv_2503_21286.Foundations
public import PaperLib.Probability.Copula.Archimedean.StrictLaplace
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gumbel–Hougaard Copula Family and Bivariate Survival-Ratio Convexity Bridges (Section 3.4)

Formalizes Section 3.4 (and the Gumbel–Hougaard row of Table 1) of `arXiv:2503.21286v1`, together
with reusable bivariate survival-copula ratio convexity and concavity bridges:

- **Bivariate survival-ratio convexity/concavity criteria**:
  `seriesSurvivalRatio_antitoneOn_of_convexOn_cdf` and
  `seriesSurvivalRatio_monotoneOn_of_concaveOn_cdf`.
- **Section 3.4 (Gumbel–Hougaard, `C_5`)**: `d`-variate Gumbel–Hougaard function
  `gumbelHougaardFun`, Theorem 3.5 (`theorem_3_5_gumbelHougaardFun_ratio`) via `ℓ^α` coordinatewise
  subadditivity, bivariate strict Archimedean copula `gumbelHougaardCopula` (`α ≥ 1`),
  Remark 3.4.1 (`remark_3_4_1_gumbelHougaard_parallel`, `remark_3_4_1_gumbelHougaard_series`,
  `table1_gumbelHougaard_biv_series`), and Example 3.4.1 Gumbel-III bivariate exponential
  survival representation (`example_3_4_1_gumbelIII`).

## Main declarations

- `Papers.«arxiv-2503.21286».seriesSurvivalRatio_antitoneOn_of_convexOn_cdf`,
  `Papers.«arxiv-2503.21286».seriesSurvivalRatio_monotoneOn_of_concaveOn_cdf`.
- `Papers.«arxiv-2503.21286».gumbelHougaardFun`,
  `Papers.«arxiv-2503.21286».theorem_3_5_gumbelHougaardFun_ratio`,
  `Papers.«arxiv-2503.21286».gumbelHougaardCopula`,
  `Papers.«arxiv-2503.21286».remark_3_4_1_gumbelHougaard_parallel`,
  `Papers.«arxiv-2503.21286».remark_3_4_1_gumbelHougaard_series`,
  `Papers.«arxiv-2503.21286».table1_gumbelHougaard_biv_series`,
  `Papers.«arxiv-2503.21286».gumbelIIIBivSurvival`,
  `Papers.«arxiv-2503.21286».example_3_4_1_gumbelIII`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_21286

/-! ### 0. Bivariate Survival-Ratio Convexity and Concavity Bridges -/

private lemma secant_slope_mono_of_convexOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 1) f) :
    MonotoneOn (fun u ↦ (f 1 - f u) / (1 - u)) (Set.Ico 0 1) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have hvu : 0 < v - u := sub_pos.mpr hlt
    let a : ℝ := (1 - v) / (1 - u)
    let b : ℝ := (v - u) / (1 - u)
    have ha : 0 ≤ a := div_nonneg hv1.le hu1.le
    have hb : 0 ≤ b := div_nonneg hvu.le hu1.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      field_simp [hu1.ne']
      ring
    have hv_eq : a * u + b * 1 = v := by
      dsimp [a, b]
      field_simp [hu1.ne']
      ring
    have hconv := hf.2 ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    rw [smul_eq_mul, smul_eq_mul, hv_eq, smul_eq_mul, smul_eq_mul] at hconv
    dsimp only
    rw [div_le_div_iff₀ hu1 hv1]
    have hmul : f v * (1 - u) ≤ (a * f u + b * f 1) * (1 - u) :=
      mul_le_mul_of_nonneg_right hconv hu1.le
    have hid : (a * f u + b * f 1) * (1 - u) = (1 - v) * f u + (v - u) * f 1 := by
      dsimp [a, b]
      field_simp [hu1.ne']
    linarith

private lemma equivBivariate_symm_survival (C : Copula) :
    (MultivariateCopula.equivBivariate.symm C).survival =
      MultivariateCopula.equivBivariate.symm C.survival := by
  apply MultivariateCopula.equivBivariate.injective
  rw [MultivariateCopula.equivBivariate_survival, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

private lemma seriesSurvivalRatio_antitone_of_coord
    (M : DependentComponentModel 2) (C : Copula) (hsym : C.swap = C)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm C) (σ : ℝ)
    (hcoord : ∀ v : unitInterval, (v : ℝ) < 1 →
      AntitoneOn (fun x ↦ σ * ((1 - x - (v : ℝ) + C.cdf x v) / ((1 - x) * (1 - (v : ℝ)))))
        (Set.Ico 0 1)) :
    AntitoneOn (fun t ↦ σ * M.seriesSurvivalCopulaRatio t)
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  have hratio_eq : ∀ t : ℝ,
      σ * M.seriesSurvivalCopulaRatio t =
        σ * ((1 - cdf (M.marginal 0) t - cdf (M.marginal 1) t +
            C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) t)) /
          ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t))) := by
    intro t
    rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply, Fin.prod_univ_two, hcop,
      equivBivariate_symm_survival, MultivariateCopula.equivBivariate_symm_apply,
      proposition_2_1_bivariate, coe_cdfUnit, coe_cdfUnit, survivalFun_def, survivalFun_def]
  intro s hs t ht hst
  dsimp only
  rw [hratio_eq s, hratio_eq t]
  change 0 ≤ s ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) s at hs
  change 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t at ht
  rw [Fin.prod_univ_two] at hs ht
  have ht0_pos : 0 < survivalFun (M.marginal 0) t := by
    by_contra hle
    have h0 : survivalFun (M.marginal 0) t = 0 :=
      le_antisymm (not_lt.mp hle) (survivalFun_nonneg _ _)
    rw [h0, zero_mul] at ht; exact lt_irrefl 0 ht.2
  have ht1_pos : 0 < survivalFun (M.marginal 1) t := by
    by_contra hle
    have h0 : survivalFun (M.marginal 1) t = 0 :=
      le_antisymm (not_lt.mp hle) (survivalFun_nonneg _ _)
    rw [h0, mul_zero] at ht; exact lt_irrefl 0 ht.2
  have hs0_pos : 0 < survivalFun (M.marginal 0) s :=
    ht0_pos.trans_le (antitone_survivalFun _ hst)
  have hs1_pos : 0 < survivalFun (M.marginal 1) s :=
    ht1_pos.trans_le (antitone_survivalFun _ hst)
  have hu₀s : cdf (M.marginal 0) s ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, by rw [survivalFun_def] at hs0_pos; linarith⟩
  have hu₀t : cdf (M.marginal 0) t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, by rw [survivalFun_def] at ht0_pos; linarith⟩
  have hu₁s : cdf (M.marginal 1) s ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, by rw [survivalFun_def] at hs1_pos; linarith⟩
  have hu₁t : cdf (M.marginal 1) t ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, by rw [survivalFun_def] at ht1_pos; linarith⟩
  have hmk : ∀ (i : Fin 2) (r : ℝ) (hr : cdf (M.marginal i) r ∈ Set.Icc (0 : ℝ) 1),
      (⟨cdf (M.marginal i) r, hr⟩ : unitInterval) = cdfUnit (M.marginal i) r :=
    fun i r _ ↦ Subtype.ext (coe_cdfUnit (M.marginal i) r).symm
  have hstep1 := hcoord (cdfUnit (M.marginal 1) s)
    ((coe_cdfUnit (M.marginal 1) s).symm ▸ hu₁s.2) hu₀s hu₀t (monotone_cdf _ hst)
  dsimp only at hstep1
  rw [C.cdf_of_mem_Icc ⟨hu₀s.1, hu₀s.2.le⟩ (cdfUnit (M.marginal 1) s).2,
    C.cdf_of_mem_Icc ⟨hu₀t.1, hu₀t.2.le⟩ (cdfUnit (M.marginal 1) s).2] at hstep1
  have hstep1' :
      σ * ((1 - cdf (M.marginal 0) t - cdf (M.marginal 1) s +
          C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) s)) /
        ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) s))) ≤
      σ * ((1 - cdf (M.marginal 0) s - cdf (M.marginal 1) s +
          C (cdfUnit (M.marginal 0) s) (cdfUnit (M.marginal 1) s)) /
        ((1 - cdf (M.marginal 0) s) * (1 - cdf (M.marginal 1) s))) := by
    have ha : (⟨cdf (M.marginal 0) t, ⟨hu₀t.1, hu₀t.2.le⟩⟩ : unitInterval) =
        cdfUnit (M.marginal 0) t := Subtype.ext (coe_cdfUnit (M.marginal 0) t).symm
    have hb : (⟨cdf (M.marginal 0) s, ⟨hu₀s.1, hu₀s.2.le⟩⟩ : unitInterval) =
        cdfUnit (M.marginal 0) s := Subtype.ext (coe_cdfUnit (M.marginal 0) s).symm
    rw [← ha, ← hb, ← coe_cdfUnit (M.marginal 1) s]
    exact hstep1
  have hstep2 := hcoord (cdfUnit (M.marginal 0) t)
    ((coe_cdfUnit (M.marginal 0) t).symm ▸ hu₀t.2) hu₁s hu₁t (monotone_cdf _ hst)
  dsimp only at hstep2
  rw [C.cdf_of_mem_Icc ⟨hu₁s.1, hu₁s.2.le⟩ (cdfUnit (M.marginal 0) t).2,
    C.cdf_of_mem_Icc ⟨hu₁t.1, hu₁t.2.le⟩ (cdfUnit (M.marginal 0) t).2] at hstep2
  have hstep2a :
      σ * ((1 - cdf (M.marginal 1) t - cdf (M.marginal 0) t +
          C (cdfUnit (M.marginal 1) t) (cdfUnit (M.marginal 0) t)) /
        ((1 - cdf (M.marginal 1) t) * (1 - cdf (M.marginal 0) t))) ≤
      σ * ((1 - cdf (M.marginal 1) s - cdf (M.marginal 0) t +
          C (cdfUnit (M.marginal 1) s) (cdfUnit (M.marginal 0) t)) /
        ((1 - cdf (M.marginal 1) s) * (1 - cdf (M.marginal 0) t))) := by
    have ha : (⟨cdf (M.marginal 1) t, ⟨hu₁t.1, hu₁t.2.le⟩⟩ : unitInterval) =
        cdfUnit (M.marginal 1) t := Subtype.ext (coe_cdfUnit (M.marginal 1) t).symm
    have hb : (⟨cdf (M.marginal 1) s, ⟨hu₁s.1, hu₁s.2.le⟩⟩ : unitInterval) =
        cdfUnit (M.marginal 1) s := Subtype.ext (coe_cdfUnit (M.marginal 1) s).symm
    rw [← ha, ← hb, ← coe_cdfUnit (M.marginal 0) t]
    exact hstep2
  have hswap_s : C (cdfUnit (M.marginal 1) s) (cdfUnit (M.marginal 0) t) =
      C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) s) := by
    conv_lhs => rw [← hsym]
    exact C.swap_apply _ _
  have hswap_t : C (cdfUnit (M.marginal 1) t) (cdfUnit (M.marginal 0) t) =
      C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) t) := by
    conv_lhs => rw [← hsym]
    exact C.swap_apply _ _
  have hstep2' :
      σ * ((1 - cdf (M.marginal 0) t - cdf (M.marginal 1) t +
          C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) t)) /
        ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t))) ≤
      σ * ((1 - cdf (M.marginal 0) t - cdf (M.marginal 1) s +
          C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) s)) /
        ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) s))) := by
    calc σ * ((1 - cdf (M.marginal 0) t - cdf (M.marginal 1) t +
            C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) t)) /
          ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) t)))
        = σ * ((1 - cdf (M.marginal 1) t - cdf (M.marginal 0) t +
            C (cdfUnit (M.marginal 1) t) (cdfUnit (M.marginal 0) t)) /
          ((1 - cdf (M.marginal 1) t) * (1 - cdf (M.marginal 0) t))) := by
          rw [hswap_t]; ring
      _ ≤ σ * ((1 - cdf (M.marginal 1) s - cdf (M.marginal 0) t +
            C (cdfUnit (M.marginal 1) s) (cdfUnit (M.marginal 0) t)) /
          ((1 - cdf (M.marginal 1) s) * (1 - cdf (M.marginal 0) t))) := hstep2a
      _ = σ * ((1 - cdf (M.marginal 0) t - cdf (M.marginal 1) s +
            C (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) s)) /
          ((1 - cdf (M.marginal 0) t) * (1 - cdf (M.marginal 1) s))) := by
          rw [hswap_s]; ring
  exact hstep2'.trans hstep1'

/-- If a symmetric bivariate copula `C` has convex horizontal sections `x ↦ C.cdf x v` on `[0, 1]`
for all `v < 1`, then `M.seriesSurvivalCopulaRatio` is nonincreasing (`AntitoneOn`). -/
theorem seriesSurvivalRatio_antitoneOn_of_convexOn_cdf
    (M : DependentComponentModel 2) (C : Copula) (hsym : C.swap = C)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm C)
    (hconv : ∀ v : unitInterval, (v : ℝ) < 1 →
      ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ C.cdf x v)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  have h1 : ∀ v : unitInterval, C.cdf 1 v = v := fun v ↦ by
    rw [← Icc.coe_one, C.cdf_coe, C.one_left]
  have hres := seriesSurvivalRatio_antitone_of_coord M C hsym hcop 1 fun v hv1 x hx y hy hxy ↦ by
    have hv_pos : 0 < 1 - (v : ℝ) := sub_pos.mpr hv1
    have hslope := secant_slope_mono_of_convexOn (hconv v hv1) hx hy hxy
    dsimp only at hslope ⊢
    rw [h1 v] at hslope
    have hid : ∀ z : ℝ, 1 - z ≠ 0 →
        1 * ((1 - z - (v : ℝ) + C.cdf z v) / ((1 - z) * (1 - (v : ℝ)))) =
          1 / (1 - (v : ℝ)) - (1 / (1 - (v : ℝ))) * (((v : ℝ) - C.cdf z v) / (1 - z)) :=
      fun z hz ↦ by field_simp [hz, hv_pos.ne']; ring
    rw [hid x (sub_ne_zero.mpr hx.2.ne'), hid y (sub_ne_zero.mpr hy.2.ne')]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hslope
      (div_nonneg zero_le_one hv_pos.le)) (1 / (1 - (v : ℝ)))
  intro s hs t ht hst
  simpa using hres hs ht hst

/-- If a symmetric bivariate copula `C` has concave horizontal sections `x ↦ C.cdf x v` on `[0, 1]`
for all `v < 1`, then `M.seriesSurvivalCopulaRatio` is nondecreasing (`MonotoneOn`). -/
theorem seriesSurvivalRatio_monotoneOn_of_concaveOn_cdf
    (M : DependentComponentModel 2) (C : Copula) (hsym : C.swap = C)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm C)
    (hconc : ∀ v : unitInterval, (v : ℝ) < 1 →
      ConcaveOn ℝ (Set.Icc 0 1) (fun x ↦ C.cdf x v)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  have h1 : ∀ v : unitInterval, C.cdf 1 v = v := fun v ↦ by
    rw [← Icc.coe_one, C.cdf_coe, C.one_left]
  have hres := seriesSurvivalRatio_antitone_of_coord M C hsym hcop (-1) fun v hv1 x hx y hy hxy ↦ by
    have hv_pos : 0 < 1 - (v : ℝ) := sub_pos.mpr hv1
    have hslope := secant_slope_mono_of_convexOn (hconc v hv1).neg hx hy hxy
    dsimp only [Pi.neg_apply] at hslope ⊢
    rw [h1 v] at hslope
    have hanti : ((v : ℝ) - C.cdf y v) / (1 - y) ≤ ((v : ℝ) - C.cdf x v) / (1 - x) := by
      have hneg : -(((v : ℝ) - C.cdf x v) / (1 - x)) ≤ -(((v : ℝ) - C.cdf y v) / (1 - y)) := by
        convert hslope using 1 <;> ring
      linarith
    have hid : ∀ z : ℝ, 1 - z ≠ 0 →
        (-1) * ((1 - z - (v : ℝ) + C.cdf z v) / ((1 - z) * (1 - (v : ℝ)))) =
          -(1 / (1 - (v : ℝ))) + (1 / (1 - (v : ℝ))) * (((v : ℝ) - C.cdf z v) / (1 - z)) :=
      fun z hz ↦ by field_simp [hz, hv_pos.ne']; ring
    rw [hid x (sub_ne_zero.mpr hx.2.ne'), hid y (sub_ne_zero.mpr hy.2.ne')]
    linarith [mul_le_mul_of_nonneg_left hanti (div_nonneg zero_le_one hv_pos.le)]
  intro s hs t ht hst
  have h := hres hs ht hst
  dsimp only at h
  linarith

/-! ### 1. Section 3.4: Gumbel–Hougaard Copula (`C_5`) -/

section GumbelHougaard

/-- Multivariate Gumbel–Hougaard copula function (`C_5` in Section 3.4):
`C_5(u) = exp(-(∑_{i=1}^d (-ln u_i)^α)^{1/α})` for `u ∈ (0, 1]^d` and `0` when some `u_i = 0`. -/
def gumbelHougaardFun (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) : ℝ :=
  if ∃ i : Fin d, u i = 0 then 0
  else Real.exp (-((∑ i : Fin d, (-Real.log (u i : ℝ)) ^ α) ^ (1 / α)))

/-- Definitional unfolding of `gumbelHougaardFun`. -/
theorem gumbelHougaardFun_def (d : ℕ) (α : ℝ) (u : Fin d → unitInterval) :
    gumbelHougaardFun d α u =
      if ∃ i : Fin d, u i = 0 then 0
      else Real.exp (-((∑ i : Fin d, (-Real.log (u i : ℝ)) ^ α) ^ (1 / α))) := (rfl)

/-- Pointwise evaluation of `gumbelHougaardFun` on strictly positive coordinates `(0, 1]^d`. -/
@[simp]
theorem gumbelHougaardFun_apply_of_pos {d : ℕ} (α : ℝ) {u : Fin d → unitInterval}
    (hu : ∀ i : Fin d, 0 < (u i : ℝ)) :
    gumbelHougaardFun d α u =
      Real.exp (-((∑ i : Fin d, (-Real.log (u i : ℝ)) ^ α) ^ (1 / α))) := by
  have hne : ¬ ∃ i : Fin d, u i = 0 := by
    rintro ⟨i, hi⟩
    have h0 : (u i : ℝ) = 0 := congrArg Subtype.val hi
    exact (hu i).ne' h0
  rw [gumbelHougaardFun_def, ite_eq_right (fun h ↦ (hne h).elim)]

/-- Groundedness of `gumbelHougaardFun`: if any coordinate vanishes,
`gumbelHougaardFun d α u = 0`. -/
theorem gumbelHougaardFun_eq_zero_of_apply_eq_zero {d : ℕ} (α : ℝ) {u : Fin d → unitInterval}
    {i : Fin d} (hi : u i = 0) :
    gumbelHougaardFun d α u = 0 := by
  rw [gumbelHougaardFun_def, ite_eq_left ⟨i, hi⟩]

private lemma gumbelHougaard_1d_monotoneOn {α c : ℝ} (hα : 1 ≤ α) (hc : 0 ≤ c) :
    MonotoneOn (fun y : ℝ ↦ y - (y ^ α + c) ^ (1 / α)) (Set.Ici 0) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · intro x hx y hy hxy
    dsimp only at hx hy ⊢
    rw [add_zero, add_zero, ← Real.rpow_mul hx, ← Real.rpow_mul hy,
      mul_one_div_cancel hα_pos.ne', Real.rpow_one, Real.rpow_one, sub_self, sub_self]
  · have hpos_base : ∀ y : ℝ, 0 ≤ y → 0 < y ^ α + c := fun y hy ↦
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy α) hc_pos
    have hdiff_on : DifferentiableOn ℝ (fun y : ℝ ↦ y - (y ^ α + c) ^ (1 / α)) (Set.Ici 0) := by
      intro y hy
      have h1 : DifferentiableAt ℝ (fun z : ℝ ↦ z ^ α + c) y :=
        ((Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ α))).differentiableAt).add_const c
      have h2 : DifferentiableAt ℝ (fun z : ℝ ↦ (z ^ α + c) ^ (1 / α)) y :=
        DifferentiableAt.comp (g := fun u : ℝ ↦ u ^ (1 / α)) y
          (Real.hasDerivAt_rpow_const (p := 1 / α)
            (Or.inl (hpos_base y hy).ne')).differentiableAt h1
      exact ((differentiableAt_id).sub h2).differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hdiff_on.continuousOn
      (hdiff_on.mono interior_subset) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    have hy_pos : 0 < y := hy
    have hbase_pos : 0 < y ^ α + c := hpos_base y hy_pos.le
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ α + c) (α * y ^ (α - 1)) y := by
      simpa using (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).add_const c
    have h2 : HasDerivAt (fun z : ℝ ↦ (z ^ α + c) ^ (1 / α))
        ((1 / α) * (y ^ α + c) ^ (1 / α - 1) * (α * y ^ (α - 1))) y := by
      have hr := Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hbase_pos.ne')
      exact hr.comp y h1
    have hd : HasDerivAt (fun z : ℝ ↦ z - (z ^ α + c) ^ (1 / α))
        (1 - (1 / α) * (y ^ α + c) ^ (1 / α - 1) * (α * y ^ (α - 1))) y :=
      (hasDerivAt_id y).sub h2
    rw [hd.deriv]
    have hsimp : (1 / α) * (y ^ α + c) ^ (1 / α - 1) * (α * y ^ (α - 1)) =
        (y ^ α / (y ^ α + c)) ^ ((α - 1) / α) := by
      have hmul_cancel : (1 / α) * (y ^ α + c) ^ (1 / α - 1) * (α * y ^ (α - 1)) =
          y ^ (α - 1) * (y ^ α + c) ^ (1 / α - 1) := by
        field_simp [hα_pos.ne']
      have hden_eq : (y ^ α + c) ^ (1 / α - 1) = ((y ^ α + c) ^ ((α - 1) / α))⁻¹ := by
        rw [← Real.rpow_neg hbase_pos.le]
        congr 1
        field_simp [hα_pos.ne']
        ring
      rw [hmul_cancel, hden_eq, ← div_eq_mul_inv,
        Real.div_rpow (Real.rpow_nonneg hy_pos.le α) hbase_pos.le,
        ← Real.rpow_mul hy_pos.le, mul_div_cancel₀ _ hα_pos.ne']
    rw [hsimp, sub_nonneg]
    have hfrac_le : y ^ α / (y ^ α + c) ≤ 1 := by
      rw [div_le_one hbase_pos]
      linarith
    exact Real.rpow_le_one (div_nonneg (Real.rpow_nonneg hy_pos.le α) hbase_pos.le)
      hfrac_le (div_nonneg (sub_nonneg.mpr hα) hα_pos.le)

/-- Coordinatewise monotonicity of `x ↦ (∑ i, x i) - (∑ i, (x i)^α)^(1/α)` on `x_i ≥ 0` for
`α ≥ 1` (Section 3.4, Proof of Theorem 3.5). -/
theorem gumbelHougaard_phi_antitone {d : ℕ} {α : ℝ} (hα : 1 ≤ α) {x y : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i ≤ y i) :
    (∑ i : Fin d, x i) - (∑ i : Fin d, x i ^ α) ^ (1 / α) ≤
      (∑ i : Fin d, y i) - (∑ i : Fin d, y i ^ α) ^ (1 / α) := by
  classical
  have hsub : ∀ S : Finset (Fin d),
      let z : Fin d → ℝ := fun i ↦ if i ∈ S then y i else x i
      (∑ i : Fin d, x i) - (∑ i : Fin d, x i ^ α) ^ (1 / α) ≤
        (∑ i : Fin d, z i) - (∑ i : Fin d, z i ^ α) ^ (1 / α) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k T hkT ih =>
      intro z
      let w : Fin d → ℝ := fun i ↦ if i ∈ T then y i else x i
      have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
        dsimp [w]; split_ifs <;> [exact hy i; exact hx i]
      have hz_eq : z = Function.update w k (y k) := by
        ext i
        dsimp [z, w, Function.update]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      have hsum_w : ∑ i : Fin d, w i = w k + ∑ i ∈ Finset.univ.erase k, w i :=
        (Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)).symm
      have hsum_z : ∑ i : Fin d, z i = y k + ∑ i ∈ Finset.univ.erase k, w i := by
        rw [hz_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hpow_w : ∑ i : Fin d, w i ^ α = w k ^ α + ∑ i ∈ Finset.univ.erase k, w i ^ α :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ w i ^ α) (Finset.mem_univ k)).symm
      have hpow_z : ∑ i : Fin d, z i ^ α = y k ^ α + ∑ i ∈ Finset.univ.erase k, w i ^ α := by
        rw [hz_eq, ← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update w k (y k) i ^ α)
          (Finset.mem_univ k), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hwk_eq : w k = x k := ite_eq_right (fun h ↦ (hkT h).elim)
      let c : ℝ := ∑ i ∈ Finset.univ.erase k, w i ^ α
      have hc : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hw_nn i) α
      have h1d := gumbelHougaard_1d_monotoneOn hα hc (hw_nn k) (hy k) (hwk_eq ▸ hxy k)
      dsimp only at h1d
      have hstep :
          (∑ i : Fin d, w i) - (∑ i : Fin d, w i ^ α) ^ (1 / α) ≤
            (∑ i : Fin d, z i) - (∑ i : Fin d, z i ^ α) ^ (1 / α) := by
        rw [hsum_w, hsum_z, hpow_w, hpow_z]
        change (w k + ∑ i ∈ Finset.univ.erase k, w i) - (w k ^ α + c) ^ (1 / α) ≤
          (y k + ∑ i ∈ Finset.univ.erase k, w i) - (y k ^ α + c) ^ (1 / α)
        linarith
      exact ih.trans hstep
  have huniv := hsub Finset.univ
  simpa using huniv

/-- Subadditivity of the `ℓ^α` norm (`(∑ x_i^α)^{1/α} ≤ ∑ x_i`) for `x_i ≥ 0` and `α ≥ 1`. -/
theorem gumbelHougaard_lp_subadditive {d : ℕ} {α : ℝ} (hα : 1 ≤ α) {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin d, x i ^ α) ^ (1 / α) ≤ ∑ i : Fin d, x i := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have h0 := gumbelHougaard_phi_antitone hα (fun _ ↦ le_rfl) hx hx
  simp only [Finset.sum_const_zero, Real.zero_rpow hα_pos.ne',
    Real.zero_rpow (one_div_ne_zero hα_pos.ne'), sub_self] at h0
  linarith

/-- **Theorem 3.5** (`\label{t1}` in Section 3.4 of `arXiv:2503.21286`): for any `d`-component
model (`d ≥ 1`) and `α ≥ 1`, `C_5(u(t)) / ∏ u_i(t)` is nonincreasing on `{t ≥ 0 | 0 < ∏ u_i(t)}`
and `C_5(û(t)) / ∏ û_i(t)` is nondecreasing on `{t ≥ 0 | 0 < ∏ û_i(t)}`. -/
theorem theorem_3_5_gumbelHougaardFun_ratio {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : 1 ≤ α) :
    AntitoneOn
        (fun t ↦ gumbelHougaardFun d α (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t)
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      MonotoneOn
        (fun t ↦ gumbelHougaardFun d α
          (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
          ∏ i : Fin d, survivalFun (M.marginal i) t)
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t} := by
  constructor
  · intro s hs t ht hst
    change 0 ≤ s ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) s at hs
    change 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t at ht
    dsimp only
    have hpos_of : ∀ r : ℝ, 0 < ∏ i : Fin d, cdf (M.marginal i) r →
        ∀ i : Fin d, 0 < cdf (M.marginal i) r := by
      intro r hr i
      by_contra hle
      have h0 : cdf (M.marginal i) r = 0 := le_antisymm (not_lt.mp hle) (cdf_nonneg _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at hr
      exact lt_irrefl 0 hr
    have hcs : ∀ i, 0 < cdf (M.marginal i) s := hpos_of s hs.2
    have hct : ∀ i, 0 < cdf (M.marginal i) t := hpos_of t ht.2
    have hratio : ∀ r : ℝ, (∀ i, 0 < cdf (M.marginal i) r) →
        gumbelHougaardFun d α (fun i ↦ cdfUnit (M.marginal i) r) /
          ∏ i : Fin d, cdf (M.marginal i) r =
        Real.exp ((∑ i : Fin d, (-Real.log (cdf (M.marginal i) r))) -
          (∑ i : Fin d, (-Real.log (cdf (M.marginal i) r)) ^ α) ^ (1 / α)) := by
      intro r hr
      rw [gumbelHougaardFun_apply_of_pos α (fun i ↦ by rw [coe_cdfUnit]; exact hr i)]
      have hprod : ∏ i : Fin d, cdf (M.marginal i) r =
          Real.exp (∑ i : Fin d, Real.log (cdf (M.marginal i) r)) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hr i)).symm
      simp only [coe_cdfUnit]
      rw [hprod, ← Real.exp_sub]
      congr 1
      rw [Finset.sum_neg_distrib]
      ring
    rw [hratio s hcs, hratio t hct, Real.exp_le_exp]
    exact gumbelHougaard_phi_antitone hα
      (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hct i).le (cdf_le_one _ _)))
      (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hcs i).le (cdf_le_one _ _)))
      (fun i ↦ neg_le_neg (Real.log_le_log (hcs i) (monotone_cdf _ hst)))
  · intro s hs t ht hst
    change 0 ≤ s ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) s at hs
    change 0 ≤ t ∧ 0 < ∏ i : Fin d, survivalFun (M.marginal i) t at ht
    dsimp only
    have hpos_of : ∀ r : ℝ, 0 < ∏ i : Fin d, survivalFun (M.marginal i) r →
        ∀ i : Fin d, 0 < survivalFun (M.marginal i) r := by
      intro r hr i
      by_contra hle
      have h0 : survivalFun (M.marginal i) r = 0 :=
        le_antisymm (not_lt.mp hle) (survivalFun_nonneg _ _)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at hr
      exact lt_irrefl 0 hr
    have hss : ∀ i, 0 < survivalFun (M.marginal i) s := hpos_of s hs.2
    have hst' : ∀ i, 0 < survivalFun (M.marginal i) t := hpos_of t ht.2
    have hratio : ∀ r : ℝ, (∀ i, 0 < survivalFun (M.marginal i) r) →
        gumbelHougaardFun d α (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) r)) /
          ∏ i : Fin d, survivalFun (M.marginal i) r =
        Real.exp ((∑ i : Fin d, (-Real.log (survivalFun (M.marginal i) r))) -
          (∑ i : Fin d, (-Real.log (survivalFun (M.marginal i) r)) ^ α) ^ (1 / α)) := by
      intro r hr
      rw [gumbelHougaardFun_apply_of_pos α
        (fun i ↦ by rw [M.coe_symm_cdfUnit]; exact hr i)]
      have hprod : ∏ i : Fin d, survivalFun (M.marginal i) r =
          Real.exp (∑ i : Fin d, Real.log (survivalFun (M.marginal i) r)) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hr i)).symm
      simp only [M.coe_symm_cdfUnit]
      rw [hprod, ← Real.exp_sub]
      congr 1
      rw [Finset.sum_neg_distrib]
      ring
    rw [hratio s hss, hratio t hst', Real.exp_le_exp]
    exact gumbelHougaard_phi_antitone hα
      (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hss i).le (survivalFun_le_one _ _)))
      (fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hst' i).le (survivalFun_le_one _ _)))
      (fun i ↦ neg_le_neg (Real.log_le_log (hst' i) (antitone_survivalFun _ hst)))

/-- Strict Laplace-type generator `ψ_{GH,α}(s) = exp(-s^{1/α})` (`α ≥ 1`) for the Gumbel–Hougaard
copula family. -/
def gumbelHougaardGen (α s : ℝ) : ℝ :=
  Real.exp (-(s ^ (1 / α)))

/-- Definitional unfolding of `gumbelHougaardGen`. -/
theorem gumbelHougaardGen_def (α : ℝ) :
    gumbelHougaardGen α = fun s ↦ Real.exp (-(s ^ (1 / α))) := (rfl)

/-- Pointwise evaluation of `gumbelHougaardGen`. -/
@[simp]
theorem gumbelHougaardGen_apply (α s : ℝ) :
    gumbelHougaardGen α s = Real.exp (-(s ^ (1 / α))) := (rfl)

/-- For every `α ≥ 1`, `gumbelHougaardGen α` is a strict Laplace-type generator on `[0, ∞)`. -/
theorem isStrictLaplaceGenerator_gumbelHougaardGen {α : ℝ} (hα : 1 ≤ α) :
    IsStrictLaplaceGenerator (gumbelHougaardGen α) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hp_pos : 0 < 1 / α := one_div_pos.mpr hα_pos
  have hp_le : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα
  rw [isStrictLaplaceGenerator_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [gumbelHougaardGen_apply, Real.zero_rpow (inv_ne_zero hα_pos.ne')]
  · have hinner : Tendsto (fun s : ℝ ↦ -(s ^ (1 / α))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hp_pos)
    rw [gumbelHougaardGen_def]
    exact Real.tendsto_exp_atBot.comp hinner
  · rw [gumbelHougaardGen_def]
    exact Real.continuous_exp.continuousOn.comp
      ((Real.continuous_rpow_const hp_pos.le).neg.continuousOn) (Set.mapsTo_univ _ _)
  · intro s₁ hs₁ s₂ hs₂ hlt
    simp only [gumbelHougaardGen_apply, Real.exp_lt_exp, neg_lt_neg_iff]
    exact Real.rpow_lt_rpow hs₁ hlt hp_pos
  · have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun s : ℝ ↦ s ^ (1 / α)) :=
      Real.concaveOn_rpow hp_pos.le hp_le
    have hneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun s : ℝ ↦ -(s ^ (1 / α))) := hconc.neg
    have hexp : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [gumbelHougaardGen_apply, smul_eq_mul]
    calc Real.exp (-((a * x + b * y) ^ (1 / α)))
        ≤ Real.exp (a * -(x ^ (1 / α)) + b * -(y ^ (1 / α))) :=
          Real.exp_le_exp.mpr (by simpa [smul_eq_mul] using hneg.2 hx hy ha hb hab)
      _ ≤ a * Real.exp (-(x ^ (1 / α))) + b * Real.exp (-(y ^ (1 / α))) := by
          simpa [smul_eq_mul] using
            hexp.2 (Set.mem_univ (-(x ^ (1 / α)))) (Set.mem_univ (-(y ^ (1 / α)))) ha hb hab

/-- Closed-form inverse `ψ_{GH,α}^{-1}(u) = (-log u)^α` on `(0, 1]`. -/
@[simp]
theorem strictLaplaceInv_gumbelHougaardGen {α : ℝ} (hα : 1 ≤ α) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    strictLaplaceInv (gumbelHougaardGen α) u = (-Real.log u) ^ α := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2)
  have hs_nn : 0 ≤ (-Real.log u) ^ α := Real.rpow_nonneg hlog_nn α
  have heval : gumbelHougaardGen α ((-Real.log u) ^ α) = u := by
    rw [gumbelHougaardGen_apply, ← Real.rpow_mul hlog_nn,
      mul_one_div_cancel hα_pos.ne', Real.rpow_one, neg_neg, Real.exp_log hu.1]
  conv_lhs => rw [← heval]
  exact strictLaplaceInv_apply_self (isStrictLaplaceGenerator_gumbelHougaardGen hα) hs_nn

/-- Bundled bivariate **Gumbel–Hougaard copula** `C_{5,α}` (`α ≥ 1`) constructed via
`Copula.ofStrictLaplace`. -/
def gumbelHougaardCopula (α : ℝ) (hα : 1 ≤ α) : Copula :=
  Copula.ofStrictLaplace (gumbelHougaardGen α) (isStrictLaplaceGenerator_gumbelHougaardGen hα)

/-- Definitional unfolding of `gumbelHougaardCopula`. -/
theorem gumbelHougaardCopula_def (α : ℝ) (hα : 1 ≤ α) :
    gumbelHougaardCopula α hα =
      Copula.ofStrictLaplace (gumbelHougaardGen α)
        (isStrictLaplaceGenerator_gumbelHougaardGen hα) := (rfl)

/-- Pointwise evaluation of `gumbelHougaardCopula α hα` on `unitInterval × unitInterval`. -/
@[simp]
theorem gumbelHougaardCopula_apply (α : ℝ) (hα : 1 ≤ α) (u v : unitInterval) :
    gumbelHougaardCopula α hα u v =
      if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0
      else Real.exp (-(((-Real.log (u : ℝ)) ^ α + (-Real.log (v : ℝ)) ^ α) ^ (1 / α))) := by
  rw [gumbelHougaardCopula_def, Copula.ofStrictLaplace_apply, strictArchimedeanOp_def]
  split_ifs with h0
  · rfl
  · push Not at h0
    have hu : 0 < (u : ℝ) := lt_of_le_of_ne (unitInterval.nonneg u) (Ne.symm h0.1)
    have hv : 0 < (v : ℝ) := lt_of_le_of_ne (unitInterval.nonneg v) (Ne.symm h0.2)
    rw [strictLaplaceInv_gumbelHougaardGen hα ⟨hu, u.2.2⟩,
      strictLaplaceInv_gumbelHougaardGen hα ⟨hv, v.2.2⟩, gumbelHougaardGen_apply]

/-- Agreement of `gumbelHougaardCopula α hα` with `gumbelHougaardFun 2 α`. -/
theorem gumbelHougaardCopula_eq_gumbelHougaardFun (α : ℝ) (hα : 1 ≤ α) (u v : unitInterval) :
    gumbelHougaardCopula α hα u v = gumbelHougaardFun 2 α ![u, v] := by
  rw [gumbelHougaardCopula_apply, gumbelHougaardFun_def]
  have hex : (∃ i : Fin 2, (![u, v] : Fin 2 → unitInterval) i = 0) ↔
      (u : ℝ) = 0 ∨ (v : ℝ) = 0 := by
    rw [Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff, Icc.coe_zero]
  by_cases h1 : (u : ℝ) = 0 ∨ (v : ℝ) = 0
  · rw [ite_eq_left h1, ite_eq_left (hex.mpr h1)]
  · rw [ite_eq_right (fun h ↦ (h1 h).elim),
      ite_eq_right (fun h ↦ (h1 (hex.mp h)).elim)]
    simp [Fin.sum_univ_two]

/-- **Remark 3.4.1 (parallel branch, general `d`)**: whenever `M.copula` agrees with
`gumbelHougaardFun d α` (`α ≥ 1`), `T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem remark_3_4_1_gumbelHougaard_parallel {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : 1 ≤ α)
    (hcop : ∀ u : Fin d → unitInterval, M.copula u = gumbelHougaardFun d α u) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  refine theorem_2_2_parallel_rhr_decr M ?_
  have hratio : M.parallelCopulaRatio =
      fun t ↦ gumbelHougaardFun d α (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin d, cdf (M.marginal i) t := by
    ext t
    rw [DependentComponentModel.parallelCopulaRatio_apply, hcop]
  rw [hratio]
  exact (theorem_3_5_gumbelHougaardFun_ratio M hα).1

/-- Bivariate specialization of Remark 3.4.1 (parallel branch) for `gumbelHougaardCopula`. -/
theorem remark_3_4_1_gumbelHougaard_biv_parallel
    (M : DependentComponentModel 2) {α : ℝ} (hα : 1 ≤ α)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (gumbelHougaardCopula α hα)) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  refine remark_3_4_1_gumbelHougaard_parallel M hα fun u ↦ ?_
  rw [hcop, MultivariateCopula.equivBivariate_symm_apply,
    gumbelHougaardCopula_eq_gumbelHougaardFun]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- **Remark 3.4.1 (series branch, general `d`)**: whenever `M.copula.survival` agrees with
`gumbelHougaardFun d α` (`α ≥ 1`), `T_S^I ≤_hr T_S^D`, and (under `cdf (M.marginal i) 0 = 0` or
integrability + `0 < survivalFun M.seriesLaw 0`) `T_S^I ≤_st T_S^D` and `T_S^I ≤_mrl T_S^D`. -/
theorem remark_3_4_1_gumbelHougaard_series {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α : ℝ} (hα : 1 ≤ α)
    (hsurv : ∀ u : Fin d → unitInterval, M.copula.survival u = gumbelHougaardFun d α u) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  refine theorem_2_3_series_hr_incr M ?_
  have hratio : M.seriesSurvivalCopulaRatio =
      fun t ↦ gumbelHougaardFun d α (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
        ∏ i : Fin d, survivalFun (M.marginal i) t := by
    ext t
    rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply, hsurv]
  rw [hratio]
  exact (theorem_3_5_gumbelHougaardFun_ratio M hα).2

/-- Bivariate specialization of Remark 3.4.1 (series branch) when `M.copula.survival` is
`gumbelHougaardCopula α hα`. -/
theorem remark_3_4_1_gumbelHougaard_biv_series
    (M : DependentComponentModel 2) {α : ℝ} (hα : 1 ≤ α)
    (hsurv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm (gumbelHougaardCopula α hα)) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  refine remark_3_4_1_gumbelHougaard_series M hα fun u ↦ ?_
  rw [hsurv, MultivariateCopula.equivBivariate_symm_apply,
    gumbelHougaardCopula_eq_gumbelHougaardFun]
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma gumbelHougaardCopula_concaveOn_cdf {α : ℝ} (hα : 1 ≤ α)
    (v : unitInterval) (hv1 : (v : ℝ) < 1) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun x ↦ (gumbelHougaardCopula α hα).cdf x v) := by
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv0
  · have hv_eq : v = 0 := Subtype.ext hv0.symm
    subst hv_eq
    change ConcaveOn ℝ (Set.Icc 0 1) (fun x ↦ (gumbelHougaardCopula α hα).cdf x 0)
    have heq : (fun x : ℝ ↦ (gumbelHougaardCopula α hα).cdf x 0) = fun _ ↦ 0 := by
      ext x
      exact Copula.cdf_of_nonpos_right _ x le_rfl
    rw [heq]
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp
  · have hα_pos : 0 < α := zero_lt_one.trans_le hα
    let c : ℝ := (-Real.log (v : ℝ)) ^ α
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hv0 hv1)) α
    let g : ℝ → ℝ := fun x ↦
      if x ≤ 0 then 0 else Real.exp (-(((max 0 (-Real.log x)) ^ α + c) ^ (1 / α)))
    have hcongr : Set.EqOn g (fun x ↦ (gumbelHougaardCopula α hα).cdf x v) (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      rw [(gumbelHougaardCopula α hα).cdf_of_mem_Icc hx v.2, gumbelHougaardCopula_apply]
      dsimp only [g]
      rcases hx.1.eq_or_lt with rfl | hx_pos
      · simp
      · have hmax : max 0 (-Real.log x) = -Real.log x :=
          max_eq_right (neg_nonneg.mpr (Real.log_nonpos hx.1 hx.2))
        rw [ite_eq_right (fun h ↦ (not_le.mpr hx_pos) h),
          ite_eq_right (by simp [hx_pos.ne', hv0.ne']), hmax]
    suffices hconc_g : ConcaveOn ℝ (Set.Icc 0 1) g from hconc_g.congr hcongr
    have hpos_base : ∀ x : ℝ, 0 < ((max 0 (-Real.log x)) ^ α + c) := fun x ↦
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (le_max_left _ _) α) hc_pos
    have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hx_pos
      · rw [ContinuousWithinAt]
        have hg0 : g 0 = 0 := ite_eq_left le_rfl
        rw [hg0]
        have ht_log : Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝[>] (0 : ℝ)) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        have ht_max : Tendsto (fun z : ℝ ↦ max 0 (-Real.log z)) (𝓝[>] (0 : ℝ)) atTop :=
          tendsto_atTop_mono (fun z ↦ le_max_right 0 (-Real.log z)) ht_log
        have ht_pow : Tendsto (fun z : ℝ ↦ (max 0 (-Real.log z)) ^ α + c)
            (𝓝[>] (0 : ℝ)) atTop :=
          ((tendsto_rpow_atTop hα_pos).comp ht_max).atTop_add tendsto_const_nhds
        have ht_outer : Tendsto (fun z : ℝ ↦
            Real.exp (-(((max 0 (-Real.log z)) ^ α + c) ^ (1 / α))))
            (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            ((tendsto_rpow_atTop (one_div_pos.mpr hα_pos)).comp ht_pow))
        have hsplit : (Set.Icc (0 : ℝ) 1) = {0} ∪ Set.Ioc 0 1 := by
          ext z
          simp [le_iff_eq_or_lt]
        rw [hsplit, nhdsWithin_union, tendsto_sup]
        refine ⟨by simpa [hg0] using tendsto_pure_nhds g 0, ?_⟩
        refine (ht_outer.mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Ioi_self)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        dsimp only [g]
        rw [ite_eq_right (fun h ↦ (not_le.mpr hz.1) h)]
      · have hcont_at : ContinuousAt (fun z : ℝ ↦
            Real.exp (-(((max 0 (-Real.log z)) ^ α + c) ^ (1 / α)))) x := by
          have h1 : ContinuousAt (fun z : ℝ ↦ max 0 (-Real.log z)) x :=
            continuous_const.continuousAt.max (Real.continuousAt_log hx_pos.ne').neg
          have h2 : ContinuousAt (fun z : ℝ ↦ (max 0 (-Real.log z)) ^ α + c) x :=
            (h1.rpow_const (Or.inr hα_pos.le)).add continuousAt_const
          exact Real.continuous_exp.continuousAt.comp
            (h2.rpow_const (Or.inl (hpos_base x).ne')).neg
        have heq_nhds : g =ᶠ[𝓝 x] fun z : ℝ ↦
            Real.exp (-(((max 0 (-Real.log z)) ^ α + c) ^ (1 / α))) := by
          filter_upwards [Ioi_mem_nhds hx_pos] with z hz
          dsimp only [g]
          rw [ite_eq_right (fun h ↦ (not_le.mpr hz) h)]
        exact (hcont_at.congr_of_eventuallyEq heq_nhds).continuousWithinAt
    let g' : ℝ → ℝ := fun x ↦
      Real.exp (-Real.log x - ((-Real.log x) ^ α + c) ^ (1 / α)) *
        (((-Real.log x) ^ α / ((-Real.log x) ^ α + c)) ^ ((α - 1) / α))
    have hderiv_g : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt g (g' x) x := by
      intro x hx
      rw [interior_Icc] at hx
      have hy_pos : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
      have hb_pos : 0 < (-Real.log x) ^ α + c :=
        add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy_pos.le α) hc_pos
      have h1 : HasDerivAt (fun z : ℝ ↦ -Real.log z) (-x⁻¹) x :=
        (Real.hasDerivAt_log hx.1.ne').neg
      have h2 : HasDerivAt (fun z : ℝ ↦ (-Real.log z) ^ α + c)
          (α * (-Real.log x) ^ (α - 1) * (-x⁻¹)) x := by
        simpa using ((Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).comp x h1).add_const c
      have h3 : HasDerivAt (fun z : ℝ ↦ ((-Real.log z) ^ α + c) ^ (1 / α))
          ((1 / α) * ((-Real.log x) ^ α + c) ^ (1 / α - 1) *
            (α * (-Real.log x) ^ (α - 1) * (-x⁻¹))) x := by
        have hr := Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl hb_pos.ne')
        exact hr.comp x h2
      have h4 : HasDerivAt (fun z : ℝ ↦
          Real.exp (-(((-Real.log z) ^ α + c) ^ (1 / α))))
          (Real.exp (-(((-Real.log x) ^ α + c) ^ (1 / α))) *
            (-((1 / α) * ((-Real.log x) ^ α + c) ^ (1 / α - 1) *
              (α * (-Real.log x) ^ (α - 1) * (-x⁻¹))))) x :=
        h3.neg.exp
      have hev : g =ᶠ[𝓝 x] fun z : ℝ ↦ Real.exp (-(((-Real.log z) ^ α + c) ^ (1 / α))) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
        dsimp only [g]
        have hmax : max 0 (-Real.log z) = -Real.log z :=
          max_eq_right (neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2.le))
        rw [ite_eq_right (fun h ↦ (not_le.mpr hz.1) h), hmax]
      refine (h4.congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp only [g']
      have hexp_split :
          Real.exp (-Real.log x - ((-Real.log x) ^ α + c) ^ (1 / α)) =
            Real.exp (-(((-Real.log x) ^ α + c) ^ (1 / α))) * x⁻¹ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hx.1, mul_comm]
      have hmul_c :
          -((1 / α) * ((-Real.log x) ^ α + c) ^ (1 / α - 1) *
              (α * (-Real.log x) ^ (α - 1) * (-x⁻¹))) =
            x⁻¹ * ((-Real.log x) ^ (α - 1) * ((-Real.log x) ^ α + c) ^ (1 / α - 1)) := by
        field_simp [hα_pos.ne']
      rw [hexp_split, hmul_c, mul_assoc]
      congr 2
      have hden_eq : ((-Real.log x) ^ α + c) ^ (1 / α - 1) =
          (((-Real.log x) ^ α + c) ^ ((α - 1) / α))⁻¹ := by
        rw [← Real.rpow_neg hb_pos.le]
        congr 1
        field_simp [hα_pos.ne']
        ring
      rw [hden_eq, ← div_eq_mul_inv,
        Real.div_rpow (Real.rpow_nonneg hy_pos.le α) hb_pos.le,
        ← Real.rpow_mul hy_pos.le, mul_div_cancel₀ _ hα_pos.ne']
    have hanti_g' : AntitoneOn g' (interior (Set.Icc (0 : ℝ) 1)) := by
      intro x₁ hx₁ x₂ hx₂ hle
      rw [interior_Icc] at hx₁ hx₂
      have hy₁ : 0 < -Real.log x₁ := neg_pos.mpr (Real.log_neg hx₁.1 hx₁.2)
      have hy₂ : 0 < -Real.log x₂ := neg_pos.mpr (Real.log_neg hx₂.1 hx₂.2)
      have hy_le : -Real.log x₂ ≤ -Real.log x₁ :=
        neg_le_neg (Real.log_le_log hx₁.1 hle)
      have h1d := gumbelHougaard_1d_monotoneOn hα hc_pos.le hy₂.le hy₁.le hy_le
      dsimp only at h1d
      have hexp_le :
          Real.exp (-Real.log x₂ - ((-Real.log x₂) ^ α + c) ^ (1 / α)) ≤
            Real.exp (-Real.log x₁ - ((-Real.log x₁) ^ α + c) ^ (1 / α)) :=
        Real.exp_le_exp.mpr h1d
      have hpow_le : (-Real.log x₂) ^ α ≤ (-Real.log x₁) ^ α :=
        Real.rpow_le_rpow hy₂.le hy_le hα_pos.le
      have hb₁ : 0 < (-Real.log x₁) ^ α + c :=
        add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy₁.le α) hc_pos
      have hb₂ : 0 < (-Real.log x₂) ^ α + c :=
        add_pos_of_nonneg_of_pos (Real.rpow_nonneg hy₂.le α) hc_pos
      have hfrac_le :
          (-Real.log x₂) ^ α / ((-Real.log x₂) ^ α + c) ≤
            (-Real.log x₁) ^ α / ((-Real.log x₁) ^ α + c) := by
        rw [div_le_div_iff₀ hb₂ hb₁]
        have hmul_c : (-Real.log x₂) ^ α * c ≤ (-Real.log x₁) ^ α * c :=
          mul_le_mul_of_nonneg_right hpow_le hc_pos.le
        linarith [show (-Real.log x₂) ^ α * ((-Real.log x₁) ^ α + c) =
            (-Real.log x₂) ^ α * (-Real.log x₁) ^ α + (-Real.log x₂) ^ α * c by ring,
          show (-Real.log x₁) ^ α * ((-Real.log x₂) ^ α + c) =
            (-Real.log x₂) ^ α * (-Real.log x₁) ^ α + (-Real.log x₁) ^ α * c by ring]
      have hrpow_le :
          (((-Real.log x₂) ^ α / ((-Real.log x₂) ^ α + c)) ^ ((α - 1) / α)) ≤
            (((-Real.log x₁) ^ α / ((-Real.log x₁) ^ α + c)) ^ ((α - 1) / α)) :=
        Real.rpow_le_rpow
          (div_nonneg (Real.rpow_nonneg hy₂.le α) hb₂.le) hfrac_le
          (div_nonneg (sub_nonneg.mpr hα) hα_pos.le)
      exact mul_le_mul hexp_le hrpow_le
        (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hy₂.le α) hb₂.le) _)
        (Real.exp_nonneg _)
    have hconv_neg : ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ -g x) := by
      refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont_g.neg ?_ ?_
      · intro x hx
        exact (hderiv_g x hx).neg.differentiableAt.differentiableWithinAt
      · intro x₁ hx₁ x₂ hx₂ hle
        have hd1 : deriv (fun x ↦ -g x) x₁ = -g' x₁ := (hderiv_g x₁ hx₁).neg.deriv
        have hd2 : deriv (fun x ↦ -g x) x₂ = -g' x₂ := (hderiv_g x₂ hx₂).neg.deriv
        rw [hd1, hd2, neg_le_neg_iff]
        exact hanti_g' hx₁ hx₂ hle
    refine ⟨hconv_neg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hconv_neg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith

/-- **Table 1 (Gumbel–Hougaard series row)** when `M.copula` is `gumbelHougaardCopula α hα`:
the survival-copula ratio `Ĉ_5(û(t)) / ∏ û_i(t)` is also nondecreasing on `{t ≥ 0 | 0 < ∏ û_i(t)}`,
yielding `T_S^I ≤_hr T_S^D` (and `T_S^I ≤_st T_S^D`, `T_S^I ≤_mrl T_S^D`). -/
theorem table1_gumbelHougaard_biv_series
    (M : DependentComponentModel 2) {α : ℝ} (hα : 1 ≤ α)
    (hcop : M.copula = MultivariateCopula.equivBivariate.symm (gumbelHougaardCopula α hα)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) := by
  have hmono : MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} :=
    seriesSurvivalRatio_monotoneOn_of_concaveOn_cdf M (gumbelHougaardCopula α hα)
      (Copula.swap_ofStrictLaplace _ _) hcop (gumbelHougaardCopula_concaveOn_cdf hα)
  exact ⟨hmono, theorem_2_3_series_hr_incr M hmono⟩

/-- Joint survival function of the **Gumbel-III** bivariate exponential distribution
(Example 3.4.1 of `arXiv:2503.21286`):
`S(t_1, t_2) = exp(-((λ_1 t_1)^α + (λ_2 t_2)^α)^{1/α})`. -/
def gumbelIIIBivSurvival (α lam1 lam2 t1 t2 : ℝ) : ℝ :=
  Real.exp (-(((lam1 * t1) ^ α + (lam2 * t2) ^ α) ^ (1 / α)))

/-- Definitional unfolding of `gumbelIIIBivSurvival`. -/
theorem gumbelIIIBivSurvival_def (α lam1 lam2 t1 t2 : ℝ) :
    gumbelIIIBivSurvival α lam1 lam2 t1 t2 =
      Real.exp (-(((lam1 * t1) ^ α + (lam2 * t2) ^ α) ^ (1 / α))) := (rfl)

/-- Pointwise evaluation of `gumbelIIIBivSurvival`. -/
@[simp]
theorem gumbelIIIBivSurvival_apply (α lam1 lam2 t1 t2 : ℝ) :
    gumbelIIIBivSurvival α lam1 lam2 t1 t2 =
      Real.exp (-(((lam1 * t1) ^ α + (lam2 * t2) ^ α) ^ (1 / α))) := (rfl)

/-- **Example 3.4.1** (`\label{ex}` in Section 3.4 of `arXiv:2503.21286`): for `λ_1, λ_2 > 0`,
`t_1, t_2 ≥ 0`, and `α ≥ 1`, the Gumbel-III bivariate survival function equals the Gumbel–Hougaard
survival copula evaluated at the exponential marginal survivals `û_i(t_i) = exp(-λ_i t_i)`. -/
theorem example_3_4_1_gumbelIII {α lam1 lam2 t1 t2 : ℝ} (hα : 1 ≤ α)
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    gumbelIIIBivSurvival α lam1 lam2 t1 t2 =
      gumbelHougaardCopula α hα
        ⟨survivalFun (expMeasure lam1) t1, survivalFun_nonneg _ _, survivalFun_le_one _ _⟩
        ⟨survivalFun (expMeasure lam2) t2, survivalFun_nonneg _ _, survivalFun_le_one _ _⟩ := by
  have hu1 : survivalFun (expMeasure lam1) t1 = Real.exp (-lam1 * t1) :=
    survivalFun_expMeasure_of_nonneg hlam1 ht1
  have hu2 : survivalFun (expMeasure lam2) t2 = Real.exp (-lam2 * t2) :=
    survivalFun_expMeasure_of_nonneg hlam2 ht2
  rw [gumbelHougaardCopula_apply]
  simp only [hu1, hu2, Real.exp_ne_zero, or_self, not_false_eq_true, ite_eq_right,
    Real.log_exp, gumbelIIIBivSurvival_apply]
  congr 3
  ring

end GumbelHougaard

end Papers.arxiv_2503_21286

end
