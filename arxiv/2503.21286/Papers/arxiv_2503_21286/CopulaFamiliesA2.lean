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

import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fischer–Köck Copula Family for Series and Parallel System Error Assessment (Section 3.3)

This module formalizes Section 3.3 of `arXiv:2503.21286` (compiled lines 273–307), proving
stochastic ordering comparisons (`≤_rhr`, `≤_hr`, `≤_mrl`, `≤_st`) and sharp bivariate and
multivariate scopes for the Fischer–Köck copula `C_3(α, r)`:

- **Bivariate and `d`-variate copula constructions**: genuine bivariate `fischerKockCopula`
  (`r ≥ 1`, `α ∈ [-1, 1]`) via mixed-partial nonnegativity, genuine `d`-variate
  `fischerKockTwoCopula` (`r = 2`, `|α| ≤ 1/3`) via multilinear `hyperrectVol_prod` expansion,
  and the general `d`-variate functional `fischerKockFun`.
- **Parallel and repaired series system comparisons (Theorem 3.3)**: `d`-variate parallel ratio
  monotonicity on `fischerKockFun`, bivariate parallel RHR/ST ordering, bivariate repaired series
  HR/MRL/ST ordering (`theorem_3_3_ii_biv_nonneg`, `theorem_3_3_ii_biv_nonpos`), and a `d = 3`
  counterexample witness (`exists_fischerKockTwo_three_seriesSurvival_not_mono`) showing that
  `seriesSurvivalCopulaRatio` fails monotonicity for `d = 3, r = 2, α = 1/3`.
- **Repaired parallel-versus-series hazard-rate ordering (Theorem 3.4)**:
  `theorem_3_4_fischerKock_biv_identical_hr` (bivariate identical marginals for all `α ∈ [-1, 1]`,
  `r ≥ 1`) and `theorem_3_4_fischerKock_biv_nonpos_hr` (bivariate arbitrary marginals for
  `α ∈ [-1, 0]`, `r ≥ 1`).

## Main declarations

- `Papers.«arxiv-2503.21286».fischerKockBivFun`,
  `Papers.«arxiv-2503.21286».fischerKockCopula`,
  `Papers.«arxiv-2503.21286».fischerKockTwoCopula`,
  `Papers.«arxiv-2503.21286».survival_fischerKockTwoCopula`,
  `Papers.«arxiv-2503.21286».fischerKockFun`,
  `Papers.«arxiv-2503.21286».fischerKockFun_ratio_antitoneOn`,
  `Papers.«arxiv-2503.21286».fischerKockFun_ratio_monotoneOn`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_biv_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_biv_nonpos`,
  `Papers.«arxiv-2503.21286».fischerKockTwoCopula_parallelCopulaRatio_antitoneOn`,
  `Papers.«arxiv-2503.21286».fischerKockTwoCopula_parallelCopulaRatio_monotoneOn`,
  `Papers.«arxiv-2503.21286».theorem_3_3_ii_biv_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_3_ii_biv_nonpos`,
  `Papers.«arxiv-2503.21286».exists_fischerKockTwo_three_seriesSurvival_not_mono`,
  `Papers.«arxiv-2503.21286».theorem_3_4_fischerKock_biv_identical_hr`,
  `Papers.«arxiv-2503.21286».theorem_3_4_fischerKock_biv_nonpos_hr`.

## Source correspondence

- Section 3.3 (`main.tex` lines 273–307, Theorems 3.3–3.4): `fischerKockCopula`–
  `theorem_3_4_fischerKock_biv_nonpos_hr`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2503_21286

/-! ### 0. Shared Hyperrectangle Volume, Product, and Analytic Helpers -/

section Helpers

private lemma hyperrectVol_add {d : ℕ} (f g : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ f u + g u) a b = hyperrectVol f a b + hyperrectVol g a b := by
  simp only [hyperrectVol_def, mul_add, Finset.sum_add_distrib]

private lemma hyperrectVol_smul {d : ℕ} (c : ℝ) (f : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ c * f u) a b = c * hyperrectVol f a b := by
  simp only [hyperrectVol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ by ring

private lemma hyperrectVol_prod {d : ℕ} (g : Fin d → unitInterval → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ ∏ i : Fin d, g i (u i)) a b =
      ∏ i : Fin d, (g i (b i) - g i (a i)) := by
  rw [hyperrectVol_def]
  have hterm : ∀ S : Finset (Fin d),
      (-1 : ℝ) ^ S.card * (∏ i : Fin d, g i (boxVertex a b S i)) =
        (∏ i ∈ S, -g i (a i)) * (∏ i ∈ Finset.univ \ S, g i (b i)) := fun S ↦ by
    have hsplit : ∏ i : Fin d, g i (boxVertex a b S i) =
        (∏ i ∈ S, g i (a i)) * (∏ i ∈ Finset.univ \ S, g i (b i)) := by
      have hite : ∏ i : Fin d, g i (boxVertex a b S i) =
          ∏ i : Fin d, if i ∈ S then g i (a i) else g i (b i) :=
        Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [boxVertex_apply, hi]
      rw [hite, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 1; exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hsplit, ← mul_assoc, Finset.prod_neg, mul_comm ((-1 : ℝ) ^ S.card)]
  simp_rw [hterm]
  rw [show (∏ i : Fin d, (g i (b i) - g i (a i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin d)), (-g i (a i) + g i (b i)) from
    Finset.prod_congr rfl fun _ _ ↦ by ring, Finset.prod_add]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma hazardRateLe_series_parallel_of_monotoneOn_div {d : ℕ} [NeZero d]
    (M : DependentComponentModel d)
    (hmono : MonotoneOn (fun t : ℝ ↦ survivalFun M.parallelLaw t / survivalFun M.seriesLaw t)
      {t : ℝ | 0 ≤ t ∧ 0 < survivalFun M.seriesLaw t}) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  rcases (survivalFun_nonneg M.seriesLaw t).eq_or_lt with ht0 | ht_pos
  · rw [← ht0, zero_mul]
    exact mul_nonneg (survivalFun_nonneg M.seriesLaw s) (survivalFun_nonneg M.parallelLaw t)
  · have hs_pos : 0 < survivalFun M.seriesLaw s :=
      ht_pos.trans_le (antitone_survivalFun M.seriesLaw hst)
    have hdiv := hmono ⟨hs, hs_pos⟩ ⟨hs.trans hst, ht_pos⟩ hst
    rw [div_le_div_iff₀ hs_pos ht_pos] at hdiv
    linarith

private lemma monotoneOn_Icc_of_Ioo {f : ℝ → ℝ} (hcont : ContinuousOn f (Set.Icc 0 1))
    (hmono : MonotoneOn f (Set.Ioo 0 1)) : MonotoneOn f (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hm : (x + y) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hy.2]⟩
    have hx_le : f x ≤ f ((x + y) / 2) := by
      rcases hx.1.eq_or_lt with hx0 | hx_pos
      · have hcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] x :=
          mem_of_superset (Ioo_mem_nhdsGT (hlt.trans_le hy.2))
            fun z hz ↦ ⟨hx.1.trans hz.1.le, hz.2.le⟩
        have ht : Tendsto f (𝓝[>] x) (𝓝 (f x)) :=
          (hcont x hx).mono_left (le_inf inf_le_left (le_principal_iff.mpr hcc))
        exact le_of_tendsto ht (Filter.Eventually.mono (Ioo_mem_nhdsGT (by linarith :
          x < (x + y) / 2)) fun z hz ↦ hmono ⟨hx.1.trans_lt hz.1, hz.2.trans hm.2⟩ hm hz.2.le)
      · exact hmono ⟨hx_pos, hlt.trans_le hy.2⟩ hm (by linarith)
    have hy_ge : f ((x + y) / 2) ≤ f y := by
      rcases hy.2.eq_or_lt with hy1 | hy_lt1
      · have hcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] y :=
          mem_of_superset (Ioo_mem_nhdsLT (hx.1.trans_lt hlt))
            fun z hz ↦ ⟨hz.1.le, hz.2.le.trans hy.2⟩
        have ht : Tendsto f (𝓝[<] y) (𝓝 (f y)) :=
          (hcont y hy).mono_left (le_inf inf_le_left (le_principal_iff.mpr hcc))
        exact ge_of_tendsto ht (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith :
          (x + y) / 2 < y)) fun z hz ↦ hmono hm ⟨hm.1.trans hz.1, hz.2.trans_le hy.2⟩ hz.1.le)
      · exact hmono hm ⟨hx.1.trans_lt hlt, hy_lt1⟩ (by linarith)
    exact hx_le.trans hy_ge

private lemma self_mul_rpow_sub_one {t p : ℝ} (ht : 0 < t) : t * t ^ (p - 1) = t ^ p := by
  calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
    _ = t ^ (1 + (p - 1)) := (Real.rpow_add ht 1 (p - 1)).symm
    _ = t ^ p := by ring_nf

private lemma one_sub_rpow_mul_add_le_one {s z : ℝ} (hs : 0 ≤ s) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (1 - z) ^ s * (1 + s * z) ≤ 1 := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h1sz : 0 < 1 + s * z := by nlinarith
  have hlog : Real.log ((1 - z) ^ s * (1 + s * z)) ≤ 0 := by
    rw [Real.log_mul (Real.rpow_pos_of_pos h1z s).ne' h1sz.ne', Real.log_rpow h1z]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1z) hs,
      Real.log_le_sub_one_of_pos h1sz]
  calc (1 - z) ^ s * (1 + s * z)
      = Real.exp (Real.log ((1 - z) ^ s * (1 + s * z))) :=
          (Real.exp_log (mul_pos (Real.rpow_pos_of_pos h1z s) h1sz)).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
    _ = 1 := Real.exp_zero

private lemma rpow_ge_one_sub_mul {x p : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hp : 1 ≤ p) :
    1 - p * (1 - x) ≤ x ^ p := by
  let g : ℝ → ℝ := fun t ↦ t ^ p - p * t
  have hcont : ContinuousOn g (Set.Ioc 0 1) := fun t ht ↦
    ((Real.continuousAt_rpow_const t p (Or.inl ht.1.ne')).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hanti : AntitoneOn g (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    all_goals rw [interior_Ioc] at ht
    all_goals
      have hd : HasDerivAt g (p * (t ^ (p - 1) - 1)) t :=
        ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).sub
          ((hasDerivAt_id t).const_mul p)).congr_deriv (by ring)
    · exact hd.differentiableAt.differentiableWithinAt
    · rw [hd.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hp)
        (sub_nonpos.mpr (Real.rpow_le_one ht.1.le ht.2.le (sub_nonneg.mpr hp)))
  have hge := hanti ⟨hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  dsimp only [g] at hge
  rw [Real.one_rpow, mul_one] at hge
  linarith

end Helpers

/-! ### 1. Section 3.3: Fischer–Köck Copula (`C_3`) -/

section FischerKockCopula

/-- Bivariate Fischer–Köck copula formula
`C_3(u, v) = u * v * (1 + α * (1 - u^(1/r)) * (1 - v^(1/r)))^r`. -/
@[expose]
def fischerKockBivFun (α r u v : ℝ) : ℝ :=
  u * v * (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ r

/-- Definitional unfolding of `fischerKockBivFun`. -/
theorem fischerKockBivFun_def (α r u v : ℝ) :
    fischerKockBivFun α r u v = u * v * (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ r :=
  rfl

/-- Pointwise evaluation of `fischerKockBivFun`. -/
@[simp, grind =]
theorem fischerKockBivFun_apply (α r u v : ℝ) :
    fischerKockBivFun α r u v = u * v * (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ r :=
  rfl

private lemma fischerKock_base_pos {α r x y : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + α * (1 - x ^ (1 / r)) * (1 - y ^ (1 / r)) := by
  have hr_pos : 0 < 1 / r := one_div_pos.mpr (zero_lt_one.trans_le hr)
  have hxp0 : 0 < x ^ (1 / r) := Real.rpow_pos_of_pos hx.1 _
  have hxp1 : x ^ (1 / r) < 1 := Real.rpow_lt_one hx.1.le hx.2 hr_pos
  have hyp : y ^ (1 / r) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_one hy.1 hy.2 hr_pos.le⟩
  have hlt : (1 - x ^ (1 / r)) * (1 - y ^ (1 / r)) < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [hyp.1] : 1 - y ^ (1 / r) ≤ 1)
      (by linarith)).trans_lt (by linarith)
  have hp_nn : 0 ≤ (1 - x ^ (1 / r)) * (1 - y ^ (1 / r)) :=
    mul_nonneg (by linarith) (by linarith [hyp.2])
  nlinarith [hα.1, hα.2]

private lemma continuousOn_fischerKockBivFun_left {α r : ℝ} (_hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hr : 1 ≤ r) {v : ℝ} (_hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ fischerKockBivFun α r u v) (Set.Icc 0 1) := by
  have hr_nn : 0 ≤ r := zero_le_one.trans hr
  intro u _
  have hinner : ContinuousWithinAt (fun t : ℝ ↦ 1 + α * (1 - t ^ (1 / r)) * (1 - v ^ (1 / r)))
      (Set.Icc 0 1) u :=
    continuousWithinAt_const.add ((continuousWithinAt_const.mul (continuousWithinAt_const.sub
      (Real.continuous_rpow_const (div_nonneg zero_le_one hr_nn)).continuousWithinAt)).mul
      continuousWithinAt_const)
  exact (continuousWithinAt_id.mul continuousWithinAt_const).mul
    (ContinuousWithinAt.rpow_const hinner (Or.inr hr_nn))

private lemma continuousOn_fischerKockBivFun_right {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hr : 1 ≤ r) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun v ↦ fischerKockBivFun α r u v) (Set.Icc 0 1) := by
  have heq : (fun v ↦ fischerKockBivFun α r u v) = fun v ↦ fischerKockBivFun α r v u := by
    ext v; simp only [fischerKockBivFun]; rw [mul_comm u v, mul_right_comm α]
  rw [heq]
  exact continuousOn_fischerKockBivFun_left hα hr hu

private def fischerKockDerivU (α r u v : ℝ) : ℝ :=
  v * (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ (r - 1) *
    (1 + α * (1 - 2 * u ^ (1 / r)) * (1 - v ^ (1 / r)))

private lemma hasDerivAt_fischerKockBivFun_left {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hr : 1 ≤ r) {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ fischerKockBivFun α r t v) (fischerKockDerivU α r u v) u := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hB : 0 < 1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r)) :=
    fischerKock_base_pos hα hr hu hv
  have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / r)) ((1 / r) * u ^ (1 / r - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + α * (1 - t ^ (1 / r)) * (1 - v ^ (1 / r)))
      (-α * (1 - v ^ (1 / r)) * ((1 / r) * u ^ (1 / r - 1))) u :=
    ((((hasDerivAt_const u (1 : ℝ)).sub hpow1).const_mul α).mul_const
      (1 - v ^ (1 / r))).const_add 1 |>.congr_deriv (by ring)
  have hprod := ((hasDerivAt_id u).mul_const v).mul (hbase.rpow_const (p := r) (Or.inl hB.ne'))
  have hx_mul : u * u ^ (1 / r - 1) = u ^ (1 / r) := self_mul_rpow_sub_one hu.1
  refine hprod.congr_deriv ?_
  dsimp only [fischerKockDerivU]; simp only [id_eq, one_div] at hx_mul hB ⊢
  have hB_pow : (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ r =
      (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ (r - 1) *
        (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) := by
    calc (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ r
        = (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ ((r - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hB, Real.rpow_one]
  rw [hB_pow]
  calc (1 * v) * ((1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ (r - 1) *
        (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹))) +
      u * v * ((-α * (1 - v ^ r⁻¹) * (r⁻¹ * u ^ (r⁻¹ - 1))) * r *
        (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ (r - 1))
      = v * (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ (r - 1) *
          ((1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) -
            α * (1 - v ^ r⁻¹) * (u * u ^ (r⁻¹ - 1))) := by field_simp [hr_pos.ne']; ring
    _ = v * (1 + α * (1 - u ^ r⁻¹) * (1 - v ^ r⁻¹)) ^ (r - 1) *
          (1 + α * (1 - 2 * u ^ r⁻¹) * (1 - v ^ r⁻¹)) := by rw [hx_mul]; ring

private lemma monotoneOn_fischerKockDerivU_right {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hr : 1 ≤ r) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (fun v ↦ fischerKockDerivU α r u v) (Set.Ioo 0 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  set x := u ^ (1 / r)
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hr_pos)⟩
  have hderiv_v : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ fischerKockDerivU α r u t)
        ((1 + α * (1 - x) * (1 - v ^ (1 / r))) ^ (r - 2) *
          ((1 - 1 / r) * (1 + α * (1 - x) * (1 - 2 * v ^ (1 / r))) *
            (1 + α * (1 - 2 * x) * (1 - v ^ (1 / r))) +
            (1 / r) * (1 + α * (1 - x) * (1 - v ^ (1 / r))) *
              (1 + α * (1 - 2 * x) * (1 - 2 * v ^ (1 / r))))) v := fun v hv ↦ by
    set y := v ^ (1 / r); set B := 1 + α * (1 - x) * (1 - y)
    have hB : 0 < B := fischerKock_base_pos hα hr hu ⟨hv.1.le, hv.2.le⟩
    have hrp : HasDerivAt (fun t : ℝ ↦ t ^ (1 / r)) ((1 / r) * v ^ (1 / r - 1)) v :=
      Real.hasDerivAt_rpow_const (Or.inl hv.1.ne')
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + α * (1 - x) * (1 - t ^ (1 / r)))
        (-α * (1 - x) * ((1 / r) * v ^ (1 / r - 1))) v :=
      (((hasDerivAt_const v 1).sub hrp).const_mul (α * (1 - x))).const_add 1 |>.congr_deriv
        (by ring)
    have hBpow : HasDerivAt (fun t : ℝ ↦ (1 + α * (1 - x) * (1 - t ^ (1 / r))) ^ (r - 1))
        ((r - 1) * B ^ (r - 2) * (-α * (1 - x) * ((1 / r) * v ^ (1 / r - 1)))) v := by
      have hd := hbase.rpow_const (p := r - 1) (Or.inl hB.ne')
      rw [show r - 1 - 1 = r - 2 by ring] at hd; exact hd.congr_deriv (by ring)
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + α * (1 - 2 * x) * (1 - t ^ (1 / r)))
        (-α * (1 - 2 * x) * ((1 / r) * v ^ (1 / r - 1))) v :=
      (((hasDerivAt_const v 1).sub hrp).const_mul (α * (1 - 2 * x))).const_add 1
        |>.congr_deriv (by ring)
    have hy_mul : v * v ^ (1 / r - 1) = y := self_mul_rpow_sub_one hv.1
    have hB_pow : B ^ (r - 1) = B ^ (r - 2) * B := by
      calc B ^ (r - 1) = B ^ ((r - 2) + 1) := by congr 1; ring
        _ = B ^ (r - 2) * B := by rw [Real.rpow_add hB, Real.rpow_one]
    have heq : (fun t ↦ fischerKockDerivU α r u t) =
        ((id * fun t ↦ (1 + α * (1 - x) * (1 - t ^ (1 / r))) ^ (r - 1)) *
          fun t ↦ 1 + α * (1 - 2 * x) * (1 - t ^ (1 / r))) := by
      ext t; simp [fischerKockDerivU, x]
    rw [heq]
    refine (((hasDerivAt_id v).mul hBpow).mul hlin).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq]
    change (1 * B ^ (r - 1) + v * ((r - 1) * B ^ (r - 2) *
          (-α * (1 - x) * ((1 / r) * v ^ (1 / r - 1))))) *
          (1 + α * (1 - 2 * x) * (1 - y)) +
        (v * B ^ (r - 1)) * (-α * (1 - 2 * x) * ((1 / r) * v ^ (1 / r - 1))) =
      B ^ (r - 2) * ((1 - 1 / r) * (1 + α * (1 - x) * (1 - 2 * y)) *
          (1 + α * (1 - 2 * x) * (1 - y)) +
        (1 / r) * B * (1 + α * (1 - 2 * x) * (1 - 2 * y)))
    rw [hB_pow]
    calc (1 * (B ^ (r - 2) * B) + v * ((r - 1) * B ^ (r - 2) *
            (-α * (1 - x) * ((1 / r) * v ^ (1 / r - 1))))) *
            (1 + α * (1 - 2 * x) * (1 - y)) +
          (v * (B ^ (r - 2) * B)) * (-α * (1 - 2 * x) * ((1 / r) * v ^ (1 / r - 1)))
        = B ^ (r - 2) * ((B - (1 - 1 / r) * α * (1 - x) * (v * v ^ (1 / r - 1))) *
            (1 + α * (1 - 2 * x) * (1 - y)) -
            (1 / r) * α * (1 - 2 * x) * B * (v * v ^ (1 / r - 1))) := by
            field_simp [hr_pos.ne']; ring
      _ = B ^ (r - 2) * ((1 - 1 / r) * (1 + α * (1 - x) * (1 - 2 * y)) *
            (1 + α * (1 - 2 * x) * (1 - y)) +
            (1 / r) * B * (1 + α * (1 - 2 * x) * (1 - 2 * y))) := by
          rw [hy_mul]; dsimp only [B]; field_simp [hr_pos.ne']; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    (fun v hv ↦ (hderiv_v v hv).continuousAt.continuousWithinAt)
    (fun v hv ↦ by
      rw [interior_Ioo] at hv; exact (hderiv_v v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ ?_)
  rw [interior_Ioo] at hv; rw [(hderiv_v v hv).deriv]
  set y := v ^ (1 / r); set B := 1 + α * (1 - x) * (1 - y)
  have hy : y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hv.1 _, Real.rpow_lt_one hv.1.le hv.2 (one_div_pos.mpr hr_pos)⟩
  have hB : 0 < B := fischerKock_base_pos hα hr hu ⟨hv.1.le, hv.2.le⟩
  have hmul_nn : ∀ {p q : ℝ}, p ∈ Set.Icc (-1 : ℝ) 1 → q ∈ Set.Icc (-1 : ℝ) 1 →
      0 ≤ 1 + α * p * q := fun {p q} hp hq ↦ by
    have hpq : p * q ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hp.1, hp.2, hq.1, hq.2], by nlinarith [hp.1, hp.2, hq.1, hq.2]⟩
    nlinarith [hα.1, hα.2, hpq.1, hpq.2]
  exact mul_nonneg (Real.rpow_nonneg hB.le _)
    (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hr_pos).mpr hr))
        (hmul_nn ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩))
      (hmul_nn ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩))
    (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hr_pos.le) hB.le)
      (hmul_nn ⟨by linarith [hx.2], by linarith [hx.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩)))

/-- Bivariate Fischer–Köck copula `C_3(α, r)` for `α ∈ [-1, 1]` and `r ≥ 1`. -/
@[expose]
def fischerKockCopula (α r : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r) : Copula where
  toFun u v := fischerKockBivFun α r u v
  zero_right' u := by simp [fischerKockBivFun]
  zero_left' v := by simp [fischerKockBivFun]
  one_right' u := by simp [fischerKockBivFun]
  one_left' v := by simp [fischerKockBivFun]
  rectVol_nonneg' u₁ u₂ v₁ v₂ hu hv := by
    have hderiv_u : ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ fischerKockBivFun α r t v) (fischerKockDerivU α r x v) x :=
      fun v hv x hx ↦ hasDerivAt_fischerKockBivFun_left hα hr hx ⟨hv.1.le, hv.2.le⟩
    have hmono_Ioo : ∀ {v₁' v₂' : ℝ}, v₁' ∈ Set.Ioo (0 : ℝ) 1 → v₂' ∈ Set.Ioo (0 : ℝ) 1 →
        v₁' ≤ v₂' → MonotoneOn (fun x ↦ fischerKockBivFun α r x v₂' -
          fischerKockBivFun α r x v₁') (Set.Icc 0 1) := fun {v₁' v₂'} hv₁' hv₂' hv' ↦
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuousOn_fischerKockBivFun_left hα hr ⟨hv₂'.1.le, hv₂'.2.le⟩).sub
          (continuousOn_fischerKockBivFun_left hα hr ⟨hv₁'.1.le, hv₁'.2.le⟩))
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          exact ((hderiv_u v₂' hv₂' x hx).sub (hderiv_u v₁' hv₁' x hx)).differentiableAt
            |>.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          have hsub : HasDerivAt (fun t ↦ fischerKockBivFun α r t v₂' -
                fischerKockBivFun α r t v₁')
              (fischerKockDerivU α r x v₂' - fischerKockDerivU α r x v₁') x :=
            (hderiv_u v₂' hv₂' x hx).sub (hderiv_u v₁' hv₁' x hx)
          rw [hsub.deriv]
          exact sub_nonneg.mpr (monotoneOn_fischerKockDerivU_right hα hr hx hv₁' hv₂' hv'))
    have hres := monotoneOn_Icc_of_Ioo
      ((continuousOn_fischerKockBivFun_right hα hr u₂.2).sub
        (continuousOn_fischerKockBivFun_right hα hr u₁.2))
      (fun v₁' hv₁' v₂' hv₂' hv' ↦ by
        have hle := hmono_Ioo hv₁' hv₂' hv' u₁.2 u₂.2 (Subtype.coe_le_coe.mpr hu)
        dsimp only [Pi.sub_apply] at hle ⊢; linarith)
      v₁.2 v₂.2 (Subtype.coe_le_coe.mpr hv)
    dsimp only [Pi.sub_apply] at hres; linarith

/-- Definitional unfolding of `fischerKockCopula`. -/
theorem fischerKockCopula_def (α r : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (u v : unitInterval) :
    fischerKockCopula α r hα hr u v = fischerKockBivFun α r u v := by
  rw [← Copula.toFun_eq_coe]
  rfl

/-- Pointwise evaluation of `fischerKockCopula`. -/
@[simp, grind =]
theorem fischerKockCopula_apply (α r : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (u v : unitInterval) :
    fischerKockCopula α r hα hr u v =
      (u : ℝ) * v * (1 + α * (1 - (u : ℝ) ^ (1 / r)) * (1 - (v : ℝ) ^ (1 / r))) ^ r := by
  rw [fischerKockCopula_def, fischerKockBivFun_apply]

/-- Every bivariate Fischer–Köck copula is symmetric. -/
@[simp]
theorem swap_fischerKockCopula (α r : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r) :
    (fischerKockCopula α r hα hr).swap = fischerKockCopula α r hα hr := by
  ext u v
  simp only [Copula.swap_apply, fischerKockCopula_apply]
  rw [mul_comm (v : ℝ) u, mul_right_comm α]

private lemma abs_sub_le_of_abs_deriv_le_one {g g' : ℝ → ℝ} (a b : unitInterval) (hab : a ≤ b)
    (hcont : ContinuousOn g (Set.Icc (a : ℝ) b))
    (hdiff : ∀ x ∈ Set.Ioo (a : ℝ) b, HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |g' x| ≤ 1) :
    |g b - g a| ≤ (b : ℝ) - a := by
  have hab' : (a : ℝ) ≤ b := Subtype.coe_le_coe.mpr hab
  rcases hab'.eq_or_lt with hEq | hlt
  · simp [hEq]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
    have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt a.2.1 hc.1, lt_of_lt_of_le hc.2 b.2.2⟩
    have hgb : g b - g a = g' c * ((b : ℝ) - a) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hgb, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab')]
    nlinarith [hbound c hc_mem, sub_nonneg.mpr hab']

private lemma abs_sub_mul_one_sub_sqrt_le (a b : unitInterval) (hab : a ≤ b) :
    |(b : ℝ) * (1 - (b : ℝ) ^ (1 / 2 : ℝ)) - (a : ℝ) * (1 - (a : ℝ) ^ (1 / 2 : ℝ))| ≤
      (b : ℝ) - a := by
  refine abs_sub_le_of_abs_deriv_le_one (g := fun t : ℝ ↦ t * (1 - t ^ (1 / 2 : ℝ)))
    (g' := fun t : ℝ ↦ 1 - (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) a b hab
    (continuousOn_id.mul (continuousOn_const.sub
      (Real.continuous_rpow_const (by norm_num)).continuousOn))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := lt_of_le_of_lt a.2.1 hx.1
    have hd1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx0.ne')
    have hmul : x * x ^ (1 / 2 - 1 : ℝ) = x ^ (1 / 2 : ℝ) := self_mul_rpow_sub_one hx0
    refine ((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub hd1)).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    linarith [show 1 * (1 - x ^ (1 / 2 : ℝ)) + x * (0 - 1 / 2 * x ^ (1 / 2 - 1 : ℝ)) =
      1 - x ^ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (x * x ^ (1 / 2 - 1 : ℝ)) by ring, hmul]
  · have hp : x ^ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg hx.1.le _, Real.rpow_le_one hx.1.le hx.2.le (by norm_num)⟩
    exact abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩

private lemma abs_sub_mul_one_sub_sqrt_sq_le (a b : unitInterval) (hab : a ≤ b) :
    |(b : ℝ) * (1 - (b : ℝ) ^ (1 / 2 : ℝ)) ^ 2 -
        (a : ℝ) * (1 - (a : ℝ) ^ (1 / 2 : ℝ)) ^ 2| ≤ (b : ℝ) - a := by
  refine abs_sub_le_of_abs_deriv_le_one (g := fun t : ℝ ↦ t * (1 - t ^ (1 / 2 : ℝ)) ^ 2)
    (g' := fun t : ℝ ↦ (1 - t ^ (1 / 2 : ℝ)) * (1 - 2 * t ^ (1 / 2 : ℝ))) a b hab
    (continuousOn_id.mul ((continuousOn_const.sub
      (Real.continuous_rpow_const (by norm_num)).continuousOn).pow 2))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx0 : 0 < x := lt_of_le_of_lt a.2.1 hx.1
    have hd1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx0.ne')
    have hmul : x * x ^ (1 / 2 - 1 : ℝ) = x ^ (1 / 2 : ℝ) := self_mul_rpow_sub_one hx0
    refine ((hasDerivAt_id x).mul (((hasDerivAt_const x 1).sub hd1).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.sub_apply, id_eq]
    calc 1 * (1 - x ^ (1 / 2 : ℝ)) ^ 2 +
          x * (2 * (1 - x ^ (1 / 2 : ℝ)) ^ (2 - 1) * (0 - 1 / 2 * x ^ (1 / 2 - 1 : ℝ)))
        = (1 - x ^ (1 / 2 : ℝ)) ^ 2 - (1 - x ^ (1 / 2 : ℝ)) * (x * x ^ (1 / 2 - 1 : ℝ)) := by ring
      _ = (1 - x ^ (1 / 2 : ℝ)) * (1 - 2 * x ^ (1 / 2 : ℝ)) := by rw [hmul]; ring
  · have hp : x ^ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg hx.1.le _, Real.rpow_le_one hx.1.le hx.2.le (by norm_num)⟩
    exact abs_le.mpr ⟨by linarith [sq_nonneg (x ^ (1 / 2 : ℝ) - 3 / 4)],
      by nlinarith [hp.1, hp.2]⟩

private lemma hyperrectVol_fischerKockTwo_eq {d : ℕ} (α : ℝ) (a b : Fin d → unitInterval) :
    hyperrectVol (fun u : Fin d → unitInterval ↦ (∏ i : Fin d, (u i : ℝ)) *
          (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / 2 : ℝ))) ^ 2) a b =
      (∏ i : Fin d, ((b i : ℝ) - a i)) +
        2 * α * ∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ) ^ (1 / 2 : ℝ)) -
          (a i : ℝ) * (1 - (a i : ℝ) ^ (1 / 2 : ℝ))) +
        α ^ 2 * ∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ) ^ (1 / 2 : ℝ)) ^ 2 -
          (a i : ℝ) * (1 - (a i : ℝ) ^ (1 / 2 : ℝ)) ^ 2) := by
  have hdecomp : (fun u : Fin d → unitInterval ↦ (∏ i : Fin d, (u i : ℝ)) *
        (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / 2 : ℝ))) ^ 2) =
      fun u ↦ (∏ i : Fin d, (u i : ℝ)) +
        (2 * α) * (∏ i : Fin d, ((u i : ℝ) * (1 - (u i : ℝ) ^ (1 / 2 : ℝ)))) +
        α ^ 2 * (∏ i : Fin d, ((u i : ℝ) * (1 - (u i : ℝ) ^ (1 / 2 : ℝ)) ^ 2)) := by
    ext u; simp only [Finset.prod_mul_distrib, Finset.prod_pow]; ring
  rw [hdecomp, hyperrectVol_add, hyperrectVol_add, hyperrectVol_smul, hyperrectVol_smul,
    hyperrectVol_prod (fun _ x ↦ (x : ℝ)),
    hyperrectVol_prod (fun _ x ↦ (x : ℝ) * (1 - (x : ℝ) ^ (1 / 2 : ℝ))),
    hyperrectVol_prod (fun _ x ↦ (x : ℝ) * (1 - (x : ℝ) ^ (1 / 2 : ℝ)) ^ 2)]

/-- Multivariate `r = 2` Fischer–Köck copula `C_3^{(2)}` on `[0, 1]^d` (`d ≥ 2`, `|α| ≤ 1/3`),
established by expanding `(1 + α ∏ (1 - u_i^{1/2}))^2` into `hyperrectVol_prod` terms. -/
@[expose]
def fischerKockTwoCopula {d : ℕ} [d.AtLeastTwo] (α : ℝ) (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3)) :
    MultivariateCopula d where
  toFun u := (∏ i : Fin d, (u i : ℝ)) * (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / 2 : ℝ))) ^ 2
  grounded' := fun u ⟨i, hi⟩ ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  uniform_margin' i t := by
    have h1 : ∀ j ≠ i, (Function.update (1 : Fin d → unitInterval) i t j : ℝ) = 1 := fun j hj ↦ by
      simp [Function.update_of_ne hj]
    have hprod1 : (∏ j : Fin d, (Function.update (1 : Fin d → unitInterval) i t j : ℝ)) = t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Finset.prod_eq_one (fun j hj ↦ h1 j (Finset.ne_of_mem_erase hj)), mul_one]
    have hprod2 : (∏ j : Fin d,
        (1 - (Function.update (1 : Fin d → unitInterval) i t j : ℝ) ^ (1 / 2 : ℝ))) = 0 := by
      let j₀ : Fin d := if i = ⟨0, NeZero.pos d⟩ then ⟨1, Nat.AtLeastTwo.one_lt⟩ else
        ⟨0, NeZero.pos d⟩
      have hj₀ : j₀ ≠ i := by
        dsimp only [j₀]; split_ifs with h
        · exact Fin.ne_of_val_ne (by simp [h])
        · exact Ne.symm h
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [h1 j₀ hj₀, Real.one_rpow, sub_self])
    rw [hprod1, hprod2, mul_zero, add_zero, one_pow, mul_one]
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_fischerKockTwo_eq]
    have hV0_nn : 0 ≤ ∏ i : Fin d, ((b i : ℝ) - a i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hab i))
    have hb1 : |∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ) ^ (1 / 2 : ℝ)) -
          (a i : ℝ) * (1 - (a i : ℝ) ^ (1 / 2 : ℝ)))| ≤ ∏ i : Fin d, ((b i : ℝ) - a i) := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun i _ ↦ abs_sub_mul_one_sub_sqrt_le (a i) (b i) (hab i)
    have hb2 : |∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ) ^ (1 / 2 : ℝ)) ^ 2 -
          (a i : ℝ) * (1 - (a i : ℝ) ^ (1 / 2 : ℝ)) ^ 2)| ≤ ∏ i : Fin d, ((b i : ℝ) - a i) := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun i _ ↦ abs_sub_mul_one_sub_sqrt_sq_le (a i) (b i) (hab i)
    have hα_abs : |α| ≤ 1 / 3 := abs_le.mpr ⟨by linarith [hα.1], hα.2⟩
    have h2α : |(2 * α) * ∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ) ^ (1 / 2 : ℝ)) -
          (a i : ℝ) * (1 - (a i : ℝ) ^ (1 / 2 : ℝ)))| ≤
        (2 / 3 : ℝ) * ∏ i : Fin d, ((b i : ℝ) - a i) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hα_abs (by norm_num)) hb1
        (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hα2 : |α ^ 2 * ∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ) ^ (1 / 2 : ℝ)) ^ 2 -
          (a i : ℝ) * (1 - (a i : ℝ) ^ (1 / 2 : ℝ)) ^ 2)| ≤
        (1 / 9 : ℝ) * ∏ i : Fin d, ((b i : ℝ) - a i) := by
      rw [abs_mul, abs_sq]
      exact mul_le_mul (by nlinarith [hα.1, hα.2] : α ^ 2 ≤ 1 / 9) hb2 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h2α).1, (abs_le.mp hα2).1, hV0_nn]

/-- Definitional unfolding of `fischerKockTwoCopula`. -/
theorem fischerKockTwoCopula_def {d : ℕ} [d.AtLeastTwo] (α : ℝ)
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3)) (u : Fin d → unitInterval) :
    fischerKockTwoCopula α hα u =
      (∏ i : Fin d, (u i : ℝ)) *
        (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / 2 : ℝ))) ^ 2 := by
  rw [← MultivariateCopula.toFun_eq_coe]; rfl

/-- Pointwise evaluation of `fischerKockTwoCopula`. -/
@[simp, grind =]
theorem fischerKockTwoCopula_apply {d : ℕ} [d.AtLeastTwo] (α : ℝ)
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3)) (u : Fin d → unitInterval) :
    fischerKockTwoCopula α hα u =
      (∏ i : Fin d, (u i : ℝ)) *
        (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / 2 : ℝ))) ^ 2 :=
  fischerKockTwoCopula_def α hα u

/-- Exact survival copula formula for `fischerKockTwoCopula` via multilinear inclusion–exclusion.
-/
theorem survival_fischerKockTwoCopula {d : ℕ} [d.AtLeastTwo] (α : ℝ)
    (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3)) (u : Fin d → unitInterval) :
    (fischerKockTwoCopula α hα).survival u =
      ∏ i : Fin d, (u i : ℝ) +
        2 * α * (-1 : ℝ) ^ d * ∏ i : Fin d, ((1 - (u i : ℝ)) *
          (1 - (1 - (u i : ℝ)) ^ (1 / 2 : ℝ))) +
        α ^ 2 * (-1 : ℝ) ^ d * ∏ i : Fin d, ((1 - (u i : ℝ)) *
          (1 - (1 - (u i : ℝ)) ^ (1 / 2 : ℝ)) ^ 2) := by
  have hfn : ⇑(fischerKockTwoCopula α hα) = fun v : Fin d → unitInterval ↦
      (∏ i : Fin d, (v i : ℝ)) * (1 + α * ∏ i : Fin d, (1 - (v i : ℝ) ^ (1 / 2 : ℝ))) ^ 2 :=
    funext (fischerKockTwoCopula_apply α hα)
  rw [MultivariateCopula.survival_apply, hfn, hyperrectVol_fischerKockTwo_eq]
  have h1_coe : ∀ i : Fin d, (((1 : Fin d → unitInterval) i : unitInterval) : ℝ) = 1 := fun _ ↦ rfl
  have h0 : (∏ i : Fin d, (((1 : Fin d → unitInterval) i : ℝ) - (unitInterval.symm (u i) : ℝ))) =
      ∏ i : Fin d, (u i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [h1_coe i, unitInterval.coe_symm_eq]; ring
  have hk : ∀ k : ℕ, k ≠ 0 →
      (∏ i : Fin d, (((1 : Fin d → unitInterval) i : ℝ) *
          (1 - ((1 : Fin d → unitInterval) i : ℝ) ^ (1 / 2 : ℝ)) ^ k -
          (unitInterval.symm (u i) : ℝ) *
            (1 - (unitInterval.symm (u i) : ℝ) ^ (1 / 2 : ℝ)) ^ k)) =
        (-1 : ℝ) ^ d * ∏ i : Fin d, ((1 - (u i : ℝ)) *
          (1 - (1 - (u i : ℝ)) ^ (1 / 2 : ℝ)) ^ k) := fun k hk0 ↦ by
    rw [Finset.prod_congr rfl fun i _ ↦ by
      rw [h1_coe i, Real.one_rpow, sub_self, zero_pow hk0, mul_zero, zero_sub,
        unitInterval.coe_symm_eq, neg_eq_neg_one_mul],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have h1 := hk 1 one_ne_zero; simp only [pow_one] at h1
  rw [h0, h1, hk 2 two_ne_zero]; ring

/-- Arbitrary-dimension `d`-variate Fischer–Köck functional
`C_3(u) = (∏ u_i) (1 + α ∏ (1 - u_i^{1/r}))^r`. -/
@[expose]
def fischerKockFun {d : ℕ} (α r : ℝ) (u : Fin d → unitInterval) : ℝ :=
  (∏ i : Fin d, (u i : ℝ)) * (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / r))) ^ r

/-- Definitional unfolding of `fischerKockFun`. -/
theorem fischerKockFun_def {d : ℕ} (α r : ℝ) (u : Fin d → unitInterval) :
    fischerKockFun α r u =
      (∏ i : Fin d, (u i : ℝ)) * (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / r))) ^ r := rfl

/-- Pointwise evaluation of `fischerKockFun`. -/
@[simp, grind =]
theorem fischerKockFun_apply {d : ℕ} (α r : ℝ) (u : Fin d → unitInterval) :
    fischerKockFun α r u =
      (∏ i : Fin d, (u i : ℝ)) * (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / r))) ^ r := rfl

private lemma fischerKockFun_ratio_eval {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    (α r t : ℝ) (ht : 0 < ∏ i : Fin d, cdf (M.marginal i) t) :
    fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) / ∏ i : Fin d, cdf (M.marginal i) t =
      (1 + α * ∏ i : Fin d, (1 - cdf (M.marginal i) t ^ (1 / r))) ^ r := by
  rw [fischerKockFun_apply]; simp only [coe_cdfUnit]; exact mul_div_cancel_left₀ _ ht.ne'

private lemma fischerKockFun_prod_bounds {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    {r s t : ℝ} (hr : 1 ≤ r) (hst : s ≤ t) :
    (0 ≤ ∏ i : Fin d, (1 - cdf (M.marginal i) s ^ (1 / r)) ∧
      ∏ i : Fin d, (1 - cdf (M.marginal i) s ^ (1 / r)) ≤ 1) ∧
    (0 ≤ ∏ i : Fin d, (1 - cdf (M.marginal i) t ^ (1 / r)) ∧
      ∏ i : Fin d, (1 - cdf (M.marginal i) t ^ (1 / r)) ≤
        ∏ i : Fin d, (1 - cdf (M.marginal i) s ^ (1 / r))) := by
  have hr_inv : 0 ≤ 1 / r := div_nonneg zero_le_one (zero_le_one.trans hr)
  have hm : ∀ x i, 1 - cdf (M.marginal i) x ^ (1 / r) ∈ Set.Icc (0 : ℝ) 1 := fun x i ↦
    ⟨sub_nonneg.mpr (Real.rpow_le_one (cdf_nonneg _ _) (cdf_le_one _ _) hr_inv),
     sub_le_self 1 (Real.rpow_nonneg (cdf_nonneg _ _) _)⟩
  refine ⟨⟨Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ (hm s i).1,
      Finset.prod_le_one₀ (fun i _ ↦ (hm s i).1) (fun i _ ↦ (hm s i).2)⟩,
    ⟨Finset.prod_nonneg (s := Finset.univ) fun i _ ↦ (hm t i).1,
      Finset.prod_le_prod₀ (fun i _ ↦ (hm t i).1) fun i _ ↦
        sub_le_sub_left (Real.rpow_le_rpow (cdf_nonneg _ _)
          (monotone_cdf (M.marginal i) hst) hr_inv) 1⟩⟩

/-- For arbitrary `d ≥ 1`, `r ≥ 1`, and `α ≥ 0`, the Fischer–Köck functional ratio
`fischerKockFun α r (u(t)) / ∏ u_i(t)` is nonincreasing on `{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem fischerKockFun_ratio_antitoneOn {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    {α r : ℝ} (_hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : 0 ≤ α) (hr : 1 ≤ r) :
    AntitoneOn
      (fun t : ℝ ↦
        fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t)
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  dsimp only
  rw [fischerKockFun_ratio_eval M α r s hs.2, fischerKockFun_ratio_eval M α r t ht.2]
  have hb := fischerKockFun_prod_bounds M hr hst
  exact Real.rpow_le_rpow (by nlinarith [hα0, hb.2.1])
    (by linarith [mul_le_mul_of_nonneg_left hb.2.2 hα0]) (zero_le_one.trans hr)

/-- For arbitrary `d ≥ 1`, `r ≥ 1`, and `α ≤ 0`, the Fischer–Köck functional ratio
`fischerKockFun α r (u(t)) / ∏ u_i(t)` is nondecreasing on `{t ≥ 0 | 0 < ∏ u_i(t)}`. -/
theorem fischerKockFun_ratio_monotoneOn {d : ℕ} [NeZero d] (M : DependentComponentModel d)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0) (hr : 1 ≤ r) :
    MonotoneOn
      (fun t : ℝ ↦
        fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t)
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  intro s hs t ht hst
  dsimp only
  rw [fischerKockFun_ratio_eval M α r s hs.2, fischerKockFun_ratio_eval M α r t ht.2]
  have hb := fischerKockFun_prod_bounds M hr hst
  exact Real.rpow_le_rpow (by nlinarith [hα.1, hb.1.1, hb.1.2])
    (by linarith [mul_le_mul_of_nonpos_left hb.2.2 hα0]) (zero_le_one.trans hr)

private lemma equivBivariate_symm_eval (C : Copula) (w : Fin 2 → unitInterval) :
    (MultivariateCopula.equivBivariate.symm C) w = C (w 0) (w 1) := by
  have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  have h := congrArg (fun D : Copula ↦ D (w 0) (w 1))
    (MultivariateCopula.equivBivariate.apply_symm_apply C)
  simpa only [MultivariateCopula.equivBivariate_apply, hw] using h

private lemma equivBivariate_symm_survival_eval (C : Copula) (w : Fin 2 → unitInterval) :
    (MultivariateCopula.equivBivariate.symm C).survival w = C.survival (w 0) (w 1) := by
  have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  have h := congrArg (fun D : Copula ↦ D (w 0) (w 1))
    (MultivariateCopula.equivBivariate_survival (MultivariateCopula.equivBivariate.symm C))
  rw [MultivariateCopula.equivBivariate.apply_symm_apply] at h
  simpa only [MultivariateCopula.equivBivariate_apply, hw] using h

private lemma biv_parallelRatio_eq_fischerKockFun (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr))
    (t : ℝ) :
    M.parallelCopulaRatio t =
      fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin 2, cdf (M.marginal i) t := by
  rw [DependentComponentModel.parallelCopulaRatio_def, hc, equivBivariate_symm_eval,
    fischerKockCopula_apply, fischerKockFun_apply]
  simp only [Fin.prod_univ_two, coe_cdfUnit, mul_assoc α]

/-- Bivariate parallel ratio antitonicity (`α ≥ 0`): under `C_3(α, r)` with `α ∈ [0, 1]` and
`r ≥ 1`, `M.parallelCopulaRatio` is nonincreasing on `{t ≥ 0 | 0 < ∏ F_i(t)}`. -/
theorem fischerKockCopula_parallelCopulaRatio_antitoneOn (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : 0 ≤ α) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    AntitoneOn M.parallelCopulaRatio {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  rw [show M.parallelCopulaRatio = fun t ↦
      fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) / ∏ i : Fin 2, cdf (M.marginal i) t from
    funext (biv_parallelRatio_eq_fischerKockFun M hα hr hc)]
  exact fischerKockFun_ratio_antitoneOn M hα hα0 hr

/-- Bivariate parallel ratio monotonicity (`α ≤ 0`): under `C_3(α, r)` with `α ∈ [-1, 0]` and
`r ≥ 1`, `M.parallelCopulaRatio` is nondecreasing on `{t ≥ 0 | 0 < ∏ F_i(t)}`. -/
theorem fischerKockCopula_parallelCopulaRatio_monotoneOn (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    MonotoneOn M.parallelCopulaRatio {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := by
  rw [show M.parallelCopulaRatio = fun t ↦
      fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) / ∏ i : Fin 2, cdf (M.marginal i) t from
    funext (biv_parallelRatio_eq_fischerKockFun M hα hr hc)]
  exact fischerKockFun_ratio_monotoneOn M hα hα0 hr

/-- Bivariate Fischer–Köck parallel comparison (`α ∈ [0, 1]`, `r ≥ 1`): `T_P^D ≤_rhr T_P^I` and
`T_P^D ≤_st T_P^I`. -/
theorem theorem_3_3_i_biv_nonneg (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : 0 ≤ α) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw :=
  theorem_2_2_parallel_rhr_decr M (fischerKockCopula_parallelCopulaRatio_antitoneOn M hα hα0 hr hc)

/-- Bivariate Fischer–Köck parallel comparison (`α ∈ [-1, 0]`, `r ≥ 1`): `T_P^I ≤_rhr T_P^D` and
`T_P^I ≤_st T_P^D`. -/
theorem theorem_3_3_i_biv_nonpos (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw :=
  theorem_2_2_parallel_rhr_incr M (fischerKockCopula_parallelCopulaRatio_monotoneOn M hα hα0 hr hc)

private lemma fischerKockTwo_parallelRatio_eq {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3))
    (hc : M.copula = fischerKockTwoCopula α hα) :
    M.parallelCopulaRatio = fun t ↦
      fischerKockFun α 2 (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin d, cdf (M.marginal i) t := by
  ext t
  rw [DependentComponentModel.parallelCopulaRatio_def, hc, fischerKockTwoCopula_apply,
    fischerKockFun_apply]
  norm_num

/-- Multivariate `r = 2` parallel ratio antitonicity (`α ∈ [0, 1/3]`): `M.parallelCopulaRatio` is
nonincreasing on `{t ≥ 0 | 0 < ∏ F_i(t)}` for all `d ≥ 2`. -/
theorem fischerKockTwoCopula_parallelCopulaRatio_antitoneOn {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3))
    (hα0 : 0 ≤ α) (hc : M.copula = fischerKockTwoCopula α hα) :
    AntitoneOn M.parallelCopulaRatio {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  rw [fischerKockTwo_parallelRatio_eq M hα hc]
  exact fischerKockFun_ratio_antitoneOn M ⟨by linarith [hα.1], by linarith [hα.2]⟩ hα0 (by norm_num)

/-- Multivariate `r = 2` parallel ratio monotonicity (`α ∈ [-1/3, 0]`): `M.parallelCopulaRatio` is
nondecreasing on `{t ≥ 0 | 0 < ∏ F_i(t)}` for all `d ≥ 2`. -/
theorem fischerKockTwoCopula_parallelCopulaRatio_monotoneOn {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3))
    (hα0 : α ≤ 0) (hc : M.copula = fischerKockTwoCopula α hα) :
    MonotoneOn M.parallelCopulaRatio {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
  rw [fischerKockTwo_parallelRatio_eq M hα hc]
  exact fischerKockFun_ratio_monotoneOn M ⟨by linarith [hα.1], by linarith [hα.2]⟩ hα0 (by norm_num)

private lemma fk_pos_branch {r x β : ℝ} (hr : 1 ≤ r) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (1 + β * (1 - x)) ^ (r - 1) * (1 + β * (1 - 2 * x + x ^ (r + 1))) := by
  set a := 1 - x; set d := 1 - 2 * x + x ^ (r + 1)
  rcases le_or_gt 0 d with hd_nn | hd_neg
  · exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by nlinarith [hβ.1, hx.2]) (sub_nonneg.mpr hr)) (by nlinarith [hβ.1])
  · have h_r1 : 1 ≤ (2 - x) ^ (r - 1) * (2 - 2 * x + x ^ (r + 1)) := by
      let h : ℝ → ℝ := fun p ↦ (2 - x) ^ (p - 1) * (2 - 2 * x + x ^ (p + 1))
      have h2x_pos : 0 < 2 - x := by linarith [hx.2]
      have hderiv : ∀ p ∈ Set.Ioi (1 : ℝ), HasDerivAt h
          ((2 - x) ^ (p - 1) * (2 * a * Real.log (2 - x) +
            x ^ (p + 1) * Real.log (x * (2 - x)))) p := fun p _ ↦ by
        have hd1 : HasDerivAt (fun q : ℝ ↦ (2 - x) ^ (q - 1))
            ((2 - x) ^ (p - 1) * Real.log (2 - x)) p :=
          (((hasDerivAt_id p).sub_const 1).const_rpow h2x_pos).congr_deriv
            (by simp only [id_eq]; ring)
        have hd2 : HasDerivAt (fun q : ℝ ↦ 2 - 2 * x + x ^ (q + 1))
            (x ^ (p + 1) * Real.log x) p :=
          ((((hasDerivAt_id p).add_const 1).const_rpow hx.1).const_add (2 - 2 * x)).congr_deriv
            (by simp only [id_eq]; ring)
        refine (hd1.mul hd2).congr_deriv ?_
        rw [Real.log_mul hx.1.ne' h2x_pos.ne']; dsimp only [a]; ring
      have hmono : MonotoneOn h (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun p _ ↦
          ((ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const)
              (Or.inl h2x_pos.ne')).mul (continuousAt_const.add (ContinuousAt.rpow
              continuousAt_const (continuousAt_id.add continuousAt_const)
              (Or.inl hx.1.ne')))).continuousWithinAt)
          (fun p hp ↦ by
            rw [interior_Ici] at hp
            exact (hderiv p hp).differentiableAt.differentiableWithinAt)
          (fun p hp ↦ ?_)
        rw [interior_Ici] at hp; rw [(hderiv p hp).deriv]
        have ha_pos : 0 < a := sub_pos.mpr hx.2
        have ha_lt : a < 1 := sub_lt_self 1 hx.1
        have h1a : 0 < 1 + a := by linarith
        have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
        have hlog1 : a / (1 + a) ≤ Real.log (2 - x) := by
          have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a)
          rw [Real.log_inv, show (1 + a : ℝ) = 2 - x by dsimp only [a]; ring] at hle
          have hinv : 1 - (2 - x)⁻¹ = a / (1 + a) := by
            rw [show (2 - x : ℝ) = 1 + a by dsimp only [a]; ring]; field_simp [h1a.ne']; ring
          linarith
        have hlog2 : -(a ^ 2) / (1 - a ^ 2) ≤ Real.log (x * (2 - x)) := by
          have hx2x : x * (2 - x) = 1 - a ^ 2 := by dsimp only [a]; ring
          have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1a2)
          rw [Real.log_inv, ← hx2x] at hle
          have hinv : 1 - (x * (2 - x))⁻¹ = -(a ^ 2) / (1 - a ^ 2) := by
            rw [hx2x]; field_simp [h1a2.ne']; ring
          linarith
        have hlog_neg : Real.log (x * (2 - x)) ≤ 0 :=
          Real.log_nonpos (mul_pos hx.1 h2x_pos).le
            (by nlinarith [show x * (2 - x) = 1 - (1 - x) ^ 2 by ring])
        have hxp : x ^ (p + 1) ≤ (1 - a) ^ 2 := by
          rw [← Real.rpow_two, show (1 - a : ℝ) = x by dsimp only [a]; ring]
          exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [mem_Ioi.mp hp])
        have hsum_id : 2 * a * (a / (1 + a)) + (1 - a) ^ 2 * (-(a ^ 2) / (1 - a ^ 2)) =
            a ^ 2 := by
          field_simp [h1a.ne', h1a2.ne']; ring
        have h1 := mul_le_mul_of_nonneg_left hlog1 (by linarith : 0 ≤ 2 * a)
        have h2 := mul_le_mul_of_nonpos_right hxp hlog_neg
        have h3 := mul_le_mul_of_nonneg_left hlog2 (sq_nonneg (1 - a))
        exact mul_nonneg (Real.rpow_nonneg h2x_pos.le _) (by linarith [sq_nonneg a])
      have h1_le := hmono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hr hr
      dsimp only [h] at h1_le
      rw [sub_self, Real.rpow_zero, one_mul, show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two]
        at h1_le
      exact (by nlinarith [sq_nonneg (1 - x)] : 1 ≤ 2 - 2 * x + x ^ 2).trans h1_le
    have h1d_pos : 0 < 1 + d := by
      have : 0 < x ^ (r + 1) := Real.rpow_pos_of_pos hx.1 _; dsimp only [d]; linarith [hx.2]
    have h1a_pos : 0 < 1 + a := by dsimp only [a]; linarith [hx.2]
    have h1βa_pos : 0 < 1 + β * a := by dsimp only [a]; nlinarith [hβ.1, hx.2]
    have h1βd_pos : 0 < 1 + β * d := by nlinarith [hβ.2]
    have hconc := strictConcaveOn_log_Ioi.concaveOn
    have hc1 := hconc.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr h1a_pos)
      (sub_nonneg.mpr hβ.2) hβ.1 (by ring)
    have hc2 := hconc.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr h1d_pos)
      (sub_nonneg.mpr hβ.2) hβ.1 (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add,
      show (1 - β) * 1 + β * (1 + a) = 1 + β * a by ring,
      show (1 - β) * 1 + β * (1 + d) = 1 + β * d by ring] at hc1 hc2
    have hlog_r1 : 0 ≤ (r - 1) * Real.log (1 + a) + Real.log (1 + d) := by
      rw [show (2 - x : ℝ) = 1 + a by dsimp only [a]; ring,
        show 2 - 2 * x + x ^ (r + 1) = 1 + d by dsimp only [d]; ring] at h_r1
      rw [← Real.log_rpow h1a_pos, ← Real.log_mul (Real.rpow_pos_of_pos h1a_pos _).ne' h1d_pos.ne']
      exact Real.log_nonneg h_r1
    have hlog_β : 0 ≤ (r - 1) * Real.log (1 + β * a) + Real.log (1 + β * d) := by
      have hm := mul_le_mul_of_nonneg_left hc1 (sub_nonneg.mpr hr); nlinarith [hβ.1]
    rw [← Real.log_rpow h1βa_pos, ← Real.log_mul (Real.rpow_pos_of_pos h1βa_pos _).ne' h1βd_pos.ne']
      at hlog_β
    exact (Real.log_nonneg_iff (mul_pos (Real.rpow_pos_of_pos h1βa_pos _) h1βd_pos)).mp hlog_β

private lemma fk_neg_branch {r x γ : ℝ} (hr : 1 ≤ r) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - γ * (1 - x)) ^ (r - 1) * (1 - γ * (1 - 2 * x + x ^ (r + 1))) ≤ 1 := by
  have hge := rpow_ge_one_sub_mul hx.1 hx.2.le (by linarith : 1 ≤ r + 1)
  have hfac : 1 - γ * (1 - 2 * x + x ^ (r + 1)) ≤ 1 + (r - 1) * γ * (1 - x) := by nlinarith [hγ.1]
  have hone := one_sub_rpow_mul_add_le_one (sub_nonneg.mpr hr)
    (mul_nonneg hγ.1 (sub_nonneg.mpr hx.2.le)) (by nlinarith [hγ.1, hγ.2, hx.1, hx.2])
  have hpow_nn : 0 ≤ (1 - γ * (1 - x)) ^ (r - 1) :=
    Real.rpow_nonneg (by nlinarith [hγ.1, hγ.2, hx.1, hx.2]) _
  exact (mul_le_mul_of_nonneg_left hfac hpow_nn).trans (by convert hone using 2; ring)

private def fkSurvCore (β r u : ℝ) : ℝ :=
  u * ((1 + β * (1 - u ^ (1 / r))) ^ r - 1) / (1 - u)

private lemma fkSurvCore_deriv {β r u : ℝ} (hβ : β ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fkSurvCore β r)
      (((1 + β * (1 - u ^ (1 / r))) ^ (r - 1) *
          (1 + β * (1 - 2 * u ^ (1 / r) + u * u ^ (1 / r))) - 1) / (1 - u) ^ 2) u := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hB : 0 < 1 + β * (1 - u ^ (1 / r)) := by
    have h0 := Real.rpow_pos_of_pos hu.1 (1 / r)
    have h1 := Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hr_pos)
    nlinarith [hβ.1, hβ.2]
  have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / r)) ((1 / r) * u ^ (1 / r - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + β * (1 - t ^ (1 / r)))
      (-β * ((1 / r) * u ^ (1 / r - 1))) u :=
    (((hasDerivAt_const u 1).sub hpow1).const_mul β).const_add 1 |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have hq := ((hasDerivAt_id u).mul ((hbase.rpow_const (p := r) (Or.inl hB.ne')).sub_const 1)).div
    hden (sub_ne_zero.mpr hu.2.ne')
  have hx_mul : u * u ^ (1 / r - 1) = u ^ (1 / r) := self_mul_rpow_sub_one hu.1
  have hB_pow : (1 + β * (1 - u ^ (1 / r))) ^ r =
      (1 + β * (1 - u ^ (1 / r))) ^ (r - 1) * (1 + β * (1 - u ^ (1 / r))) := by
    calc (1 + β * (1 - u ^ (1 / r))) ^ r = (1 + β * (1 - u ^ (1 / r))) ^ ((r - 1) + 1) := by
          congr 1; ring
      _ = _ := by rw [Real.rpow_add hB, Real.rpow_one]
  refine hq.congr_deriv ?_
  simp only [Pi.mul_apply, id_eq, one_mul, mul_neg, mul_one]
  have h1u : (1 - u : ℝ) ≠ 0 := sub_ne_zero.mpr hu.2.ne'
  rw [hB_pow]
  calc (((1 + β * (1 - u ^ (1 / r))) ^ (r - 1) * (1 + β * (1 - u ^ (1 / r))) - 1 +
          u * (-β * (1 / r * u ^ (1 / r - 1)) * r *
            (1 + β * (1 - u ^ (1 / r))) ^ (r - 1))) * (1 - u) -
        -(u * ((1 + β * (1 - u ^ (1 / r))) ^ (r - 1) *
          (1 + β * (1 - u ^ (1 / r))) - 1))) / (1 - u) ^ 2
      = ((1 + β * (1 - u ^ (1 / r))) ^ (r - 1) *
            ((1 + β * (1 - u ^ (1 / r))) - (1 - u) * β * (u * u ^ (1 / r - 1))) - 1) /
          (1 - u) ^ 2 := by field_simp [hr_pos.ne', h1u]; ring
    _ = ((1 + β * (1 - u ^ (1 / r))) ^ (r - 1) *
            (1 + β * (1 - 2 * u ^ (1 / r) + u * u ^ (1 / r))) - 1) / (1 - u) ^ 2 := by
          rw [hx_mul]; ring

private lemma continuousOn_fkSurvCore {β r : ℝ} (hr : 1 ≤ r) :
    ContinuousOn (fkSurvCore β r) (Set.Ico 0 1) := by
  have hr_nn : 0 ≤ r := zero_le_one.trans hr
  intro u hu
  have hinner : ContinuousWithinAt (fun t : ℝ ↦ 1 + β * (1 - t ^ (1 / r))) (Set.Ico 0 1) u :=
    continuousWithinAt_const.add (continuousWithinAt_const.mul (continuousWithinAt_const.sub
      (Real.continuous_rpow_const (div_nonneg zero_le_one hr_nn)).continuousWithinAt))
  exact (continuousWithinAt_id.mul ((ContinuousWithinAt.rpow_const hinner (Or.inr hr_nn)).sub
    continuousWithinAt_const)).div (continuousWithinAt_const.sub continuousWithinAt_id)
    (sub_ne_zero.mpr hu.2.ne')

private lemma fkSurvCore_ux_eq {r u : ℝ} (hr : 1 ≤ r) (hu : 0 < u) :
    u * u ^ (1 / r) = (u ^ (1 / r)) ^ (r + 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  calc u * u ^ (1 / r)
      = (u ^ (1 / r)) ^ r * u ^ (1 / r) := by
          rw [← Real.rpow_mul hu.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    _ = (u ^ (1 / r)) ^ r * (u ^ (1 / r)) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (u ^ (1 / r)) ^ (r + 1) := (Real.rpow_add (Real.rpow_pos_of_pos hu _) r 1).symm

private lemma fkSurvCore_monotoneOn {β r : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r) :
    MonotoneOn (fkSurvCore β r) (Set.Ico 0 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hβ' : β ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) (continuousOn_fkSurvCore hr)
    (fun u hu ↦ by
      rw [interior_Ico] at hu
      exact (fkSurvCore_deriv hβ' hr hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ?_)
  rw [interior_Ico] at hu
  rw [(fkSurvCore_deriv hβ' hr hu).deriv, fkSurvCore_ux_eq hr hu.1]
  have hx : u ^ (1 / r) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hr_pos)⟩
  exact div_nonneg (sub_nonneg.mpr (fk_pos_branch hr hx hβ)) (sq_nonneg _)

private lemma fkSurvCore_antitoneOn {β r : ℝ} (hβ : β ∈ Set.Icc (-1 : ℝ) 0) (hr : 1 ≤ r) :
    AntitoneOn (fkSurvCore β r) (Set.Ico 0 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hβ' : β ∈ Set.Icc (-1 : ℝ) 1 := ⟨hβ.1, by linarith [hβ.2]⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) (continuousOn_fkSurvCore hr)
    (fun u hu ↦ by
      rw [interior_Ico] at hu
      exact (fkSurvCore_deriv hβ' hr hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ?_)
  rw [interior_Ico] at hu
  rw [(fkSurvCore_deriv hβ' hr hu).deriv, fkSurvCore_ux_eq hr hu.1]
  have hx : u ^ (1 / r) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hr_pos)⟩
  have hle := fk_neg_branch hr hx (⟨by linarith [hβ.2], by linarith [hβ.1]⟩ : -β ∈ Set.Icc 0 1)
  rw [show 1 + β * (1 - u ^ (1 / r)) = 1 - (-β) * (1 - u ^ (1 / r)) by ring,
    show 1 + β * (1 - 2 * u ^ (1 / r) + (u ^ (1 / r)) ^ (r + 1)) =
      1 - (-β) * (1 - 2 * u ^ (1 / r) + (u ^ (1 / r)) ^ (r + 1)) by ring]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private lemma fk_surv_eval {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) :
    (fischerKockCopula α r hα hr).survival (unitInterval.symm u) (unitInterval.symm v) /
        ((1 - (u : ℝ)) * (1 - (v : ℝ))) =
      1 + ((v : ℝ) / (1 - (v : ℝ))) * fkSurvCore (α * (1 - (v : ℝ) ^ (1 / r))) r u := by
  rw [Copula.survival_apply, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
    unitInterval.symm_symm, unitInterval.symm_symm, fischerKockCopula_apply]
  dsimp only [fkSurvCore]
  rw [show α * (1 - (v : ℝ) ^ (1 / r)) * (1 - (u : ℝ) ^ (1 / r)) =
    α * (1 - (u : ℝ) ^ (1 / r)) * (1 - (v : ℝ) ^ (1 / r)) by ring]
  field_simp [sub_ne_zero.mpr hu.ne', sub_ne_zero.mpr hv.ne']; ring

private lemma fk_surv_ratio_order_aux (M : DependentComponentModel 2) {α r : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) (σ : ℝ)
    (hQ : ∀ {u₁ u₂ v : unitInterval}, (u₁ : ℝ) < 1 → (u₂ : ℝ) < 1 → (v : ℝ) < 1 → u₁ ≤ u₂ →
      σ * ((fischerKockCopula α r hα hr).survival (unitInterval.symm u₁) (unitInterval.symm v) /
          ((1 - (u₁ : ℝ)) * (1 - (v : ℝ)))) ≤
        σ * ((fischerKockCopula α r hα hr).survival (unitInterval.symm u₂) (unitInterval.symm v) /
          ((1 - (u₂ : ℝ)) * (1 - (v : ℝ)))))
    {s t : ℝ} (hs : 0 < ∏ i : Fin 2, survivalFun (M.marginal i) s)
    (ht : 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t) (hst : s ≤ t) :
    σ * M.seriesSurvivalCopulaRatio s ≤ σ * M.seriesSurvivalCopulaRatio t := by
  let Q (u v : unitInterval) : ℝ :=
    σ * ((fischerKockCopula α r hα hr).survival (unitInterval.symm u) (unitInterval.symm v) /
      ((1 - (u : ℝ)) * (1 - (v : ℝ))))
  have hQ_symm (u v : unitInterval) : Q u v = Q v u := by
    have hcs := congrArg (fun D : Copula ↦ D (unitInterval.symm v) (unitInterval.symm u))
      (by rw [Copula.swap_survival, swap_fischerKockCopula] :
        (fischerKockCopula α r hα hr).survival.swap = (fischerKockCopula α r hα hr).survival)
    simp only [Copula.swap_apply] at hcs
    simp only [Q, hcs, mul_comm (1 - (u : ℝ))]
  have heq (x : ℝ) : σ * M.seriesSurvivalCopulaRatio x =
      Q (cdfUnit (M.marginal 0) x) (cdfUnit (M.marginal 1) x) := by
    rw [DependentComponentModel.seriesSurvivalCopulaRatio_def, hc,
      equivBivariate_symm_survival_eval]
    simp only [Q, Fin.prod_univ_two, survivalFun_def, coe_cdfUnit]
  rw [Fin.prod_univ_two] at hs ht
  have hc0s : (cdfUnit (M.marginal 0) s : ℝ) < 1 := by
    simpa [survivalFun_def] using pos_of_mul_pos_left hs (survivalFun_nonneg _ _)
  have hc1s : (cdfUnit (M.marginal 1) s : ℝ) < 1 := by
    simpa [survivalFun_def] using pos_of_mul_pos_right hs (survivalFun_nonneg _ _)
  have hc0t : (cdfUnit (M.marginal 0) t : ℝ) < 1 := by
    simpa [survivalFun_def] using pos_of_mul_pos_left ht (survivalFun_nonneg _ _)
  have hc1t : (cdfUnit (M.marginal 1) t : ℝ) < 1 := by
    simpa [survivalFun_def] using pos_of_mul_pos_right ht (survivalFun_nonneg _ _)
  have hm0 : cdfUnit (M.marginal 0) s ≤ cdfUnit (M.marginal 0) t :=
    Subtype.coe_le_coe.mp (by simpa [coe_cdfUnit] using monotone_cdf (M.marginal 0) hst)
  have hm1 : cdfUnit (M.marginal 1) s ≤ cdfUnit (M.marginal 1) t :=
    Subtype.coe_le_coe.mp (by simpa [coe_cdfUnit] using monotone_cdf (M.marginal 1) hst)
  rw [heq s, heq t]
  calc Q (cdfUnit (M.marginal 0) s) (cdfUnit (M.marginal 1) s)
      ≤ Q (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) s) := hQ hc0s hc0t hc1s hm0
    _ = Q (cdfUnit (M.marginal 1) s) (cdfUnit (M.marginal 0) t) := hQ_symm _ _
    _ ≤ Q (cdfUnit (M.marginal 1) t) (cdfUnit (M.marginal 0) t) := hQ hc1s hc1t hc0t hm1
    _ = Q (cdfUnit (M.marginal 0) t) (cdfUnit (M.marginal 1) t) := hQ_symm _ _

/-- Bivariate series survival ratio monotonicity (`α ≥ 0`): for `d = 2`, `α ∈ [0, 1]`, and
`r ≥ 1`, `M.seriesSurvivalCopulaRatio` is nondecreasing on `{t ≥ 0 | 0 < ∏ S_i(t)}`. -/
theorem fischerKockCopula_seriesSurvivalCopulaRatio_monotoneOn (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : 0 ≤ α) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    MonotoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  simpa using fk_surv_ratio_order_aux M hα hr hc 1 (fun {u₁ u₂ v} hu₁ hu₂ hv hu ↦ by
    simp only [one_mul]
    rw [fk_surv_eval hα hr hu₁ hv, fk_surv_eval hα hr hu₂ hv]
    have hv_pow : (v : ℝ) ^ (1 / r) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg v.2.1 _,
       Real.rpow_le_one v.2.1 v.2.2 (div_nonneg zero_le_one (zero_le_one.trans hr))⟩
    have hβ : α * (1 - (v : ℝ) ^ (1 / r)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hα0 (sub_nonneg.mpr hv_pow.2), by nlinarith [hα.2, hv_pow.1, hv_pow.2]⟩
    have hm := fkSurvCore_monotoneOn hβ hr ⟨u₁.2.1, hu₁⟩ ⟨u₂.2.1, hu₂⟩ (Subtype.coe_le_coe.mpr hu)
    linarith [mul_le_mul_of_nonneg_left hm (div_nonneg v.2.1 (sub_nonneg.mpr hv.le))])
    hs.2 ht.2 hst

/-- Bivariate series survival ratio antitonicity (`α ≤ 0`): for `d = 2`, `α ∈ [-1, 0]`, and
`r ≥ 1`, `M.seriesSurvivalCopulaRatio` is nonincreasing on `{t ≥ 0 | 0 < ∏ S_i(t)}`. -/
theorem fischerKockCopula_seriesSurvivalCopulaRatio_antitoneOn (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    AntitoneOn M.seriesSurvivalCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  intro s hs t ht hst
  have hle := fk_surv_ratio_order_aux M hα hr hc (-1) (fun {u₁ u₂ v} hu₁ hu₂ hv hu ↦ by
    simp only [neg_one_mul, neg_le_neg_iff]
    rw [fk_surv_eval hα hr hu₁ hv, fk_surv_eval hα hr hu₂ hv]
    have hv_pow : (v : ℝ) ^ (1 / r) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.rpow_nonneg v.2.1 _,
       Real.rpow_le_one v.2.1 v.2.2 (div_nonneg zero_le_one (zero_le_one.trans hr))⟩
    have hβ : α * (1 - (v : ℝ) ^ (1 / r)) ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨by nlinarith [hα.1, hv_pow.1, hv_pow.2],
       mul_nonpos_of_nonpos_of_nonneg hα0 (by linarith [hv_pow.2])⟩
    have ha := fkSurvCore_antitoneOn hβ hr ⟨u₁.2.1, hu₁⟩ ⟨u₂.2.1, hu₂⟩ (Subtype.coe_le_coe.mpr hu)
    linarith [mul_le_mul_of_nonneg_left ha (div_nonneg v.2.1 (sub_nonneg.mpr hv.le))])
    hs.2 ht.2 hst
  linarith

/-- Bivariate Fischer–Köck series comparison (`α ∈ [0, 1]`, `r ≥ 1`): `T_S^I ≤_hr T_S^D`
together with the implied stochastic and mean residual life orderings. -/
theorem theorem_3_3_ii_biv_nonneg (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : 0 ≤ α) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    HazardRateLe M.seriesIndepLaw M.seriesLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesIndepLaw M.seriesLaw) ∧
      (Integrable id M.seriesIndepLaw → Integrable id M.seriesLaw →
        0 < survivalFun M.seriesLaw 0 → MrlOrderLe M.seriesIndepLaw M.seriesLaw) :=
  theorem_2_3_series_hr_incr M
    (fischerKockCopula_seriesSurvivalCopulaRatio_monotoneOn M hα hα0 hr hc)

/-- Bivariate Fischer–Köck series comparison (`α ∈ [-1, 0]`, `r ≥ 1`): `T_S^D ≤_hr T_S^I`
together with the implied stochastic and mean residual life orderings. -/
theorem theorem_3_3_ii_biv_nonpos (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ((∀ i, cdf (M.marginal i) 0 = 0) → StochOrderLe M.seriesLaw M.seriesIndepLaw) ∧
      (Integrable id M.seriesLaw → Integrable id M.seriesIndepLaw →
        0 < survivalFun M.seriesIndepLaw 0 → MrlOrderLe M.seriesLaw M.seriesIndepLaw) :=
  theorem_2_3_series_hr_decr M
    (fischerKockCopula_seriesSurvivalCopulaRatio_antitoneOn M hα hα0 hr hc)

/-- **Erratum witness for `d = 3`, `r = 2`, `α = 1/3`**: the `d`-dimensional series survival
copula ratio fails monotonicity on `{t ≥ 0 | 0 < ∏ S_i(t)}` when `d = 3`. -/
theorem exists_fischerKockTwo_three_seriesSurvival_not_mono :
    ∃ (M : DependentComponentModel 3),
      M.copula = fischerKockTwoCopula (1 / 3) (by norm_num) ∧
      ¬ MonotoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t} := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hIio0 : expMeasure (1 : ℝ) (Set.Iio 0) = 0 := by
    refine measure_mono_null Set.Iio_subset_Iic_self ?_
    rw [← measureReal_eq_zero_iff]
    have h0 := survivalFun_expMeasure_of_nonneg one_pos (le_rfl : (0 : ℝ) ≤ 0)
    rw [survivalFun_def, cdf_eq_real, mul_zero, Real.exp_zero] at h0; linarith
  let C : MultivariateCopula 3 := fischerKockTwoCopula (1 / 3) (by norm_num)
  let M : DependentComponentModel 3 :=
    { marginal := fun _ ↦ expMeasure 1, isProbability := fun _ ↦ inferInstance,
      nonneg_support := fun _ ↦ hIio0, copula := C }
  refine ⟨M, rfl, fun hmono ↦ ?_⟩
  let t : ℝ := Real.log (4 / 3)
  have ht0 : 0 ≤ t := Real.log_nonneg (by norm_num)
  have hsurv_0 : survivalFun (expMeasure (1 : ℝ)) 0 = 1 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos le_rfl]; norm_num
  have hsurv_t : survivalFun (expMeasure (1 : ℝ)) t = 3 / 4 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos ht0, neg_one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hcdf_0 : cdf (expMeasure (1 : ℝ)) 0 = 0 := by
    have := hsurv_0; rw [survivalFun_def] at this; linarith
  have hcdf_t : cdf (expMeasure (1 : ℝ)) t = 1 / 4 := by
    have := hsurv_t; rw [survivalFun_def] at this; linarith
  have hS0 : 0 < ∏ i : Fin 3, survivalFun (M.marginal i) 0 := by simp [M, hsurv_0]
  have hSt : 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t := by simp [M, hsurv_t]
  have hle := hmono ⟨le_rfl, hS0⟩ ⟨ht0, hSt⟩ ht0
  have hratio_0 : M.seriesSurvivalCopulaRatio 0 = 1 := by
    rw [DependentComponentModel.seriesSurvivalCopulaRatio_def]
    dsimp only [M, C]; rw [survival_fischerKockTwoCopula (d := 3)]
    simp only [Fin.prod_univ_three, survivalFun_def, unitInterval.coe_symm_eq, coe_cdfUnit, hcdf_0]
    norm_num
  have hratio_t : M.seriesSurvivalCopulaRatio t < 1 := by
    rw [DependentComponentModel.seriesSurvivalCopulaRatio_def]
    dsimp only [M, C]; rw [survival_fischerKockTwoCopula (d := 3)]
    simp only [Fin.prod_univ_three, survivalFun_def, unitInterval.coe_symm_eq, coe_cdfUnit, hcdf_t]
    have hsqrt : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num, hsqrt]
    norm_num
  linarith

private def fkHRObj (α r u v : ℝ) : ℝ :=
  (1 - u - v + fischerKockBivFun α r u v) / (2 - u - v)

private lemma continuousOn_fkHRObj_left {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousOn (fun u ↦ fkHRObj α r u v) (Set.Ico 0 1) := by
  have hnum : ContinuousOn (fun u ↦ 1 - u - v + fischerKockBivFun α r u v) (Set.Ico 0 1) :=
    ((continuousOn_const.sub continuousOn_id).sub continuousOn_const).add
      ((continuousOn_fischerKockBivFun_left hα hr ⟨hv.1, hv.2.le⟩).mono Set.Ico_subset_Icc_self)
  exact hnum.div ((continuousOn_const.sub continuousOn_id).sub continuousOn_const)
    fun u hu ↦ by linarith [hu.2, hv.2]

private lemma fkHRObj_hasDerivAt_left {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ fkHRObj α r t v)
      ((-1 + v * (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ (r - 1) *
        ((2 - v) + α * (1 - v ^ (1 / r)) *
          ((2 - v) * (1 - 2 * u ^ (1 / r)) + u * u ^ (1 / r)))) / (2 - u - v) ^ 2) u := by
  have hfk := hasDerivAt_fischerKockBivFun_left hα hr hu ⟨hv.1, hv.2.le⟩
  have hnum : HasDerivAt (fun t ↦ 1 - t - v + fischerKockBivFun α r t v)
      (-1 + fischerKockDerivU α r u v) u :=
    (((hasDerivAt_const u 1).sub (hasDerivAt_id u)).sub_const v).add hfk |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun t ↦ 2 - t - v) (-1) u :=
    (((hasDerivAt_const u 2).sub (hasDerivAt_id u)).sub_const v).congr_deriv (by ring)
  refine (hnum.div hden (by linarith [hu.2, hv.2])).congr_deriv ?_
  dsimp only [fkHRObj, fischerKockDerivU, fischerKockBivFun]
  have hB : 0 < 1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r)) :=
    fischerKock_base_pos hα hr hu ⟨hv.1, hv.2.le⟩
  have hB_pow : (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ r =
      (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ (r - 1) *
        (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) := by
    calc (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ r
        = (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ ((r - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hB, Real.rpow_one]
  rw [hB_pow]; field_simp [show (2 - u - v) ≠ 0 by linarith [hu.2, hv.2]]; ring

private lemma fkHRObj_antitoneOn_left_nonpos {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hα0 : α ≤ 0) (hr : 1 ≤ r) {v : ℝ} (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    AntitoneOn (fun u ↦ fkHRObj α r u v) (Set.Ico 0 1) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) (continuousOn_fkHRObj_left hα hr hv)
    (fun u hu ↦ by
      rw [interior_Ico] at hu
      exact (fkHRObj_hasDerivAt_left hα hr hu hv).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ?_)
  rw [interior_Ico] at hu; rw [(fkHRObj_hasDerivAt_left hα hr hu hv).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  rcases hv.1.eq_or_lt with rfl | hv_pos
  · simp
  · set x := u ^ (1 / r); set y := v ^ (1 / r); set γ := -α * (1 - y)
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hr_pos)⟩
    have hy : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.rpow_pos_of_pos hv_pos _, Real.rpow_lt_one hv_pos.le hv.2 (one_div_pos.mpr hr_pos)⟩
    have hvy : v ≤ y := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hv_pos hv.2.le (div_le_self zero_le_one hr)
    have hγ_nn : 0 ≤ γ := mul_nonneg (by linarith) (by linarith [hy.2])
    have hγ_le : γ ≤ 1 - y := by dsimp only [γ]; nlinarith [hα.1, hy.2]
    have hpow := one_sub_rpow_mul_add_le_one (sub_nonneg.mpr hr)
      (mul_nonneg hγ_nn (sub_nonneg.mpr hx.2.le))
      (by nlinarith [hx.1, hx.2, hy.1, hy.2, hγ_nn, hγ_le] : γ * (1 - x) < 1)
    have hw_nn : 0 ≤ (1 - γ * (1 - x)) ^ (r - 1) :=
      Real.rpow_nonneg (by nlinarith [hx.1, hx.2, hy.1, hy.2, hγ_nn, hγ_le]) _
    have hxrp := rpow_ge_one_sub_mul hx.1 hx.2.le (by linarith : 1 ≤ r + 1)
    have hu_eq : u * x = x ^ (r + 1) := fkSurvCore_ux_eq hr hu.1
    have hbrack : -((1 - v) * v) ≤ (r - 1) * (1 - x) + v * ((2 - v) * (1 - 2 * x) + u * x) := by
      have hrx_nn := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hx.2.le)
      have h1 : v * ((r - 1) * (1 - x)) ≤ (r - 1) * (1 - x) := by nlinarith [hv.2]
      have h2 : 0 ≤ v * ((r - 1) * (1 - x) + (1 - 2 * x + x ^ (r + 1))) :=
        mul_nonneg hv.1 (by linarith)
      have h3 : -((1 - v) * v) ≤ v * (1 - v) * (1 - 2 * x) := by
        have hv1_nn := mul_nonneg hv.1 (sub_nonneg.mpr hv.2.le); nlinarith [hx.2]
      have hid : v * ((r - 1) * (1 - x) + (1 - 2 * x + x ^ (r + 1))) +
            v * (1 - v) * (1 - 2 * x) =
          v * ((r - 1) * (1 - x)) + v * ((2 - v) * (1 - 2 * x) + u * x) := by rw [hu_eq]; ring
      linarith
    have hlin : v * ((2 - v) - γ * ((2 - v) * (1 - 2 * x) + u * x)) ≤
        1 + (r - 1) * (γ * (1 - x)) := by
      have hγ_br : -(γ * ((1 - v) * v)) ≤
          γ * ((r - 1) * (1 - x) + v * ((2 - v) * (1 - 2 * x) + u * x)) := by
        nlinarith [mul_le_mul_of_nonneg_left hbrack hγ_nn]
      have hγ1v : γ * ((1 - v) * v) ≤ (1 - v) * ((1 - v) * v) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sub_nonneg.mpr hv.2.le) hv.1)
      have hcub : 0 ≤ (1 - v) ^ 3 := pow_nonneg (sub_nonneg.mpr hv.2.le) 3
      linarith [show (1 - v) ^ 3 = (1 - v) ^ 2 - (1 - v) * ((1 - v) * v) by ring]
    have hmul := mul_le_mul_of_nonneg_left hlin hw_nn
    have hid : -1 + v * (1 + α * (1 - x) * (1 - y)) ^ (r - 1) *
          ((2 - v) + α * (1 - y) * ((2 - v) * (1 - 2 * x) + u * x)) =
        -1 + (1 - γ * (1 - x)) ^ (r - 1) *
          (v * ((2 - v) - γ * ((2 - v) * (1 - 2 * x) + u * x))) := by
      rw [show 1 + α * (1 - x) * (1 - y) = 1 - γ * (1 - x) by dsimp only [γ]; ring]; ring
    rw [hid]; linarith

private lemma fkHRObj_diag_antitoneOn {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r) :
    AntitoneOn (fun u ↦ fkHRObj α r u u) (Set.Ico 0 1) := by
  have hsymm : ∀ u v : ℝ, fkHRObj α r u v = fkHRObj α r v u := fun u v ↦ by
    dsimp only [fkHRObj, fischerKockBivFun]
    rw [show u * v * (1 + α * (1 - u ^ (1 / r)) * (1 - v ^ (1 / r))) ^ r =
        v * u * (1 + α * (1 - v ^ (1 / r)) * (1 - u ^ (1 / r))) ^ r by
      rw [mul_comm u v, mul_right_comm α]]; ring_nf
  rcases le_or_gt α 0 with hα0 | hα0
  · intro s hs t ht hst
    calc fkHRObj α r t t ≤ fkHRObj α r s t := fkHRObj_antitoneOn_left_nonpos hα hα0 hr ht hs ht hst
      _ = fkHRObj α r t s := hsymm s t
      _ ≤ fkHRObj α r s s := fkHRObj_antitoneOn_left_nonpos hα hα0 hr hs hs ht hst
  · have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hcont : ContinuousOn (fun u : ℝ ↦ fkHRObj α r u u) (Set.Ico 0 1) := by
      have hr_nn : 0 ≤ r := zero_le_one.trans hr
      have hrp : ContinuousOn (fun t : ℝ ↦ t ^ (1 / r)) (Set.Ico 0 1) :=
        (Real.continuous_rpow_const (div_nonneg zero_le_one hr_nn)).continuousOn
      have hinner : ContinuousOn (fun t : ℝ ↦ 1 + α * (1 - t ^ (1 / r)) * (1 - t ^ (1 / r)))
          (Set.Ico 0 1) :=
        continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub hrp)).mul
          (continuousOn_const.sub hrp))
      have hnum : ContinuousOn (fun u : ℝ ↦ 1 - u - u + fischerKockBivFun α r u u)
          (Set.Ico 0 1) :=
        ((continuousOn_const.sub continuousOn_id).sub continuousOn_id).add
          ((continuousOn_id.mul continuousOn_id).mul (hinner.rpow_const fun _ _ ↦ Or.inr hr_nn))
      exact hnum.div ((continuousOn_const.sub continuousOn_id).sub continuousOn_id)
        fun u hu ↦ by linarith [hu.2]
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hcont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    all_goals rw [interior_Ico] at hu
    all_goals
      set x := u ^ (1 / r); set a := 1 - x; set B := 1 + α * a ^ 2
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hr_pos)⟩
      have ha : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
      have hB : 0 < B := by dsimp only [B]; nlinarith [hα0, ha.1]
      have hB_pow : B ^ r = B ^ (r - 1) * B := by
        calc B ^ r = B ^ ((r - 1) + 1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hB, Real.rpow_one]
      have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / r)) ((1 / r) * u ^ (1 / r - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
      have hbase : HasDerivAt (fun t : ℝ ↦ 1 + α * (1 - t ^ (1 / r)) ^ 2)
          (-2 * α * a * ((1 / r) * u ^ (1 / r - 1))) u :=
        ((((hasDerivAt_const u 1).sub hpow1).pow 2).const_mul α |>.const_add 1).congr_deriv
          (by simp only [Nat.cast_ofNat, Pi.sub_apply]; dsimp only [a, x]; ring)
      have hB' : 0 < 1 + α * (1 - u ^ (1 / r)) ^ 2 := hB
      have hfk_diag : HasDerivAt (fun t : ℝ ↦ fischerKockBivFun α r t t)
          (2 * u * B ^ (r - 1) * (1 + α * a * (1 - 2 * x))) u := by
        have hmul_id : (fun t : ℝ ↦ fischerKockBivFun α r t t) =
            (fun t : ℝ ↦ (t ^ 2) * (1 + α * (1 - t ^ (1 / r)) ^ 2) ^ r) := by
          ext t; dsimp only [fischerKockBivFun]; rw [sq t, sq (1 - t ^ (1 / r)), mul_assoc α]
        rw [hmul_id]
        have hd := ((hasDerivAt_id u).pow 2).mul (hbase.rpow_const (p := r) (Or.inl hB'.ne'))
        have hx_mul : u * u ^ (1 / r - 1) = x := self_mul_rpow_sub_one hu.1
        refine hd.congr_deriv ?_
        change (2 * u ^ (2 - 1) * 1) * B ^ r + u ^ 2 *
            (-2 * α * a * ((1 / r) * u ^ (1 / r - 1)) * r * B ^ (r - 1)) =
          2 * u * B ^ (r - 1) * (1 + α * a * (1 - 2 * x))
        rw [hB_pow]
        calc (2 * u ^ (2 - 1) * 1) * (B ^ (r - 1) * B) + u ^ 2 *
              (-2 * α * a * ((1 / r) * u ^ (1 / r - 1)) * r * B ^ (r - 1))
            = 2 * u * B ^ (r - 1) * (B - α * a * (u * u ^ (1 / r - 1))) := by
              field_simp [hr_pos.ne']; ring
          _ = 2 * u * B ^ (r - 1) * (1 + α * a * (1 - 2 * x)) := by
              rw [hx_mul]; dsimp only [B, a]; ring
      have hdiag : HasDerivAt (fun t : ℝ ↦ fkHRObj α r t t)
          (2 * (-1 + u * B ^ (r - 1) * (2 * (1 - u) * (1 + α * a * (1 - 2 * x)) + u * B)) /
            (2 - u - u) ^ 2) u := by
        have hnum : HasDerivAt (fun t ↦ 1 - t - t + fischerKockBivFun α r t t)
            (-2 + 2 * u * B ^ (r - 1) * (1 + α * a * (1 - 2 * x))) u :=
          ((((hasDerivAt_const u 1).sub (hasDerivAt_id u)).sub (hasDerivAt_id u)).add
            hfk_diag).congr_deriv (by ring)
        have hden : HasDerivAt (fun t ↦ 2 - t - t) (-2) u :=
          (((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).sub
            (hasDerivAt_id u)).congr_deriv (by ring)
        refine (hnum.div hden (by linarith [hu.2])).congr_deriv ?_
        dsimp only [fkHRObj, fischerKockBivFun]
        rw [show u * u * (1 + α * (1 - u ^ (1 / r)) * (1 - u ^ (1 / r))) ^ r = u ^ 2 * B ^ r by
          dsimp only [B, a, x]; rw [sq u, sq (1 - u ^ (1 / r)), mul_assoc α], hB_pow]
        field_simp [show (2 - u - u : ℝ) ≠ 0 by linarith [hu.2]]; ring
    · exact hdiag.differentiableAt.differentiableWithinAt
    · rw [hdiag.deriv]
      refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two ?_)
        (sq_nonneg _)
      have hu_eq : u = x ^ r := by
        dsimp only [x]; rw [← Real.rpow_mul hu.1.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
      have hu_pow : u = x * x ^ (r - 1) := by
        calc u = x ^ r := hu_eq
          _ = x ^ (1 + (r - 1)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hx.1, Real.rpow_one]
      set z := a * (1 - α * x * a)
      have hz_nn : 0 ≤ z := mul_nonneg ha.1.le (by nlinarith [hα0, hα.2, hx.1, hx.2, ha.1, ha.2])
      have hzxB : 1 - z = x * B := by dsimp only [z, B, a]; ring
      have hpow := one_sub_rpow_mul_add_le_one (sub_nonneg.mpr hr) hz_nn
        (by linarith [mul_pos hx.1 hB] : z < 1)
      rw [hzxB, Real.mul_rpow hx.1.le hB.le] at hpow
      have h0_end : x * (2 - u) ≤ 1 + (r - 1) * a := by
        have hge := rpow_ge_one_sub_mul hx.1 hx.2.le hr; rw [← hu_eq] at hge
        have hle2 : 2 - u ≤ 1 + r * a := by dsimp only [a]; linarith
        have hmul_le : x * (2 - u) ≤ (1 - a) * (1 + r * a) :=
          (mul_le_mul_of_nonneg_left hle2 hx.1.le).trans_eq (by dsimp only [a]; ring)
        nlinarith [mul_nonneg (zero_le_one.trans hr) (sq_nonneg a)]
      have h1_at_1 : x * (2 * (1 - u) * (1 + a * (1 - 2 * x)) + u * (1 + a ^ 2)) ≤
          1 + (r - 1) * (a * (1 - x * a)) := by
        have hq1 : 0 ≤ 1 - 2 * a + 3 * a ^ 2 := by nlinarith [sq_nonneg (a - 1 / 3)]
        have hq2 : 0 ≤ 2 - 4 * a + 3 * a ^ 2 := by nlinarith [sq_nonneg (a - 2 / 3)]
        have h12x : 1 - 2 * x = 2 * a - 1 := by dsimp only [a]; ring
        have hax : x = 1 - a := by dsimp only [a]; ring
        rw [h12x, hax]
        rcases le_or_gt (r * a) 1 with hra | hra
        · have hge := rpow_ge_one_sub_mul hx.1 hx.2.le hr
          rw [← hu_eq, show 1 - r * (1 - x) = 1 - r * a by rfl] at hge
          have hc1 : (1 - a) * (2 * (1 - (1 - r * a)) * (1 + a * (2 * a - 1)) +
                (1 - r * a) * (1 + a ^ 2)) - (1 + (r - 1) * (a * (1 - (1 - a) * a))) =
              -(r * a ^ 2 * (2 - 4 * a + 3 * a ^ 2)) := by ring
          have hdiff : (1 - a) * (2 * (1 - (1 - r * a)) * (1 + a * (2 * a - 1)) +
                (1 - r * a) * (1 + a ^ 2)) -
              (1 - a) * (2 * (1 - u) * (1 + a * (2 * a - 1)) + u * (1 + a ^ 2)) =
              (1 - a) * (1 - 2 * a + 3 * a ^ 2) * (u - (1 - r * a)) := by ring
          have hnn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) hq1) (sub_nonneg.mpr hge)
          have hnp : -(r * a ^ 2 * (2 - 4 * a + 3 * a ^ 2)) ≤ 0 := by
            nlinarith [mul_nonneg (zero_le_one.trans hr) (mul_nonneg (sq_nonneg a) hq2)]
          linarith [hc1, hdiff, hnn, hnp]
        · have hdiff : (1 - a) * (2 * (1 - 0) * (1 + a * (2 * a - 1)) + 0 * (1 + a ^ 2)) -
              (1 - a) * (2 * (1 - u) * (1 + a * (2 * a - 1)) + u * (1 + a ^ 2)) =
              (1 - a) * (1 - 2 * a + 3 * a ^ 2) * u := by ring
          have hnn := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) hq1) hu.1.le
          have hid : 1 + (1 - a) * (1 - (1 - a) * a) -
              (1 - a) * (2 * (1 - 0) * (1 + a * (2 * a - 1)) + 0 * (1 + a ^ 2)) =
              a * (2 - 4 * a + 3 * a ^ 2) := by ring
          have hnn2 := mul_nonneg ha.1.le hq2
          have h1ma : 1 - a ≤ (r - 1) * a := by linarith
          have hrhs : 1 + (1 - a) * (1 - (1 - a) * a) ≤
              1 + (r - 1) * (a * (1 - (1 - a) * a)) := by
            nlinarith [h1ma, show 0 ≤ 1 - (1 - a) * a by nlinarith [ha.1, ha.2]]
          linarith
      have hlin_eq : x * (2 * (1 - u) * (1 + α * a * (1 - 2 * x)) + u * B) - (1 + (r - 1) * z) =
          (1 - α) * (x * (2 - u) - (1 + (r - 1) * a)) +
            α * (x * (2 * (1 - u) * (1 + a * (1 - 2 * x)) + u * (1 + a ^ 2)) -
              (1 + (r - 1) * (a * (1 - x * a)))) := by dsimp only [z, B]; ring
      have hneg1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα.2)
        (by linarith [h0_end] : x * (2 - u) - (1 + (r - 1) * a) ≤ 0)
      have hneg2 := mul_nonpos_of_nonneg_of_nonpos hα0.le
        (by linarith [h1_at_1] :
          x * (2 * (1 - u) * (1 + a * (1 - 2 * x)) + u * (1 + a ^ 2)) -
            (1 + (r - 1) * (a * (1 - x * a))) ≤ 0)
      have h1_end : x * (2 * (1 - u) * (1 + α * a * (1 - 2 * x)) + u * B) ≤ 1 + (r - 1) * z := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1_end
        (mul_nonneg (Real.rpow_nonneg hx.1.le (r - 1)) (Real.rpow_nonneg hB.le (r - 1)))
      rw [show -1 + u * B ^ (r - 1) * (2 * (1 - u) * (1 + α * a * (1 - 2 * x)) + u * B) =
          -1 + x ^ (r - 1) * B ^ (r - 1) *
            (x * (2 * (1 - u) * (1 + α * a * (1 - 2 * x)) + u * B)) by rw [hu_pow]; ring]
      linarith

private lemma fk_hr_of_antitoneOn (M : DependentComponentModel 2) {α r : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr))
    (hG : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      (cdf (M.marginal 0) t < 1 ∧ cdf (M.marginal 1) t < 1) →
      fkHRObj α r (cdf (M.marginal 0) t) (cdf (M.marginal 1) t) ≤
        fkHRObj α r (cdf (M.marginal 0) s) (cdf (M.marginal 1) s)) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  refine hazardRateLe_series_parallel_of_monotoneOn_div M fun s hs t ht hst ↦ ?_
  have hlt1 : ∀ {x : ℝ}, 0 < survivalFun M.seriesLaw x →
      cdf (M.marginal 0) x < 1 ∧ cdf (M.marginal 1) x < 1 := fun {x} hx ↦ by
    rw [M.survivalFun_seriesLaw, hc, equivBivariate_symm_survival_eval] at hx
    have hup := (fischerKockCopula α r hα hr).survival.le_frechetUpper
      (unitInterval.symm (cdfUnit (M.marginal 0) x))
      (unitInterval.symm (cdfUnit (M.marginal 1) x))
    rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, coe_cdfUnit, coe_cdfUnit] at hup
    have hm := lt_min_iff.mp (hx.trans_le hup)
    exact ⟨by linarith, by linarith⟩
  have hss_eq : ∀ x : ℝ, survivalFun M.seriesLaw x =
      1 - cdf (M.marginal 0) x - cdf (M.marginal 1) x +
        fischerKockBivFun α r (cdf (M.marginal 0) x) (cdf (M.marginal 1) x) := fun x ↦ by
    rw [M.survivalFun_seriesLaw, hc, equivBivariate_symm_survival_eval, Copula.survival_apply,
      unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, unitInterval.symm_symm,
      unitInterval.symm_symm, fischerKockCopula_apply, coe_cdfUnit, coe_cdfUnit]
    dsimp only [fischerKockBivFun]; ring
  have hratio_eq : ∀ {x : ℝ}, 0 < survivalFun M.seriesLaw x →
      survivalFun M.parallelLaw x / survivalFun M.seriesLaw x =
        1 / fkHRObj α r (cdf (M.marginal 0) x) (cdf (M.marginal 1) x) - 1 := fun {x} hx ↦ by
    have hx_lt := hlt1 hx
    have hsp : survivalFun M.parallelLaw x =
        1 - fischerKockBivFun α r (cdf (M.marginal 0) x) (cdf (M.marginal 1) x) := by
      rw [survivalFun_def, M.cdf_parallelLaw, hc, equivBivariate_symm_eval, fischerKockCopula_apply,
        coe_cdfUnit, coe_cdfUnit]; rfl
    rw [hsp, hss_eq x]; dsimp only [fkHRObj]
    have hss_pos : 0 < 1 - cdf (M.marginal 0) x - cdf (M.marginal 1) x +
        fischerKockBivFun α r (cdf (M.marginal 0) x) (cdf (M.marginal 1) x) := by
      simpa only [← hss_eq x] using hx
    field_simp [hss_pos.ne', (by linarith [hx_lt.1, hx_lt.2] :
      (2 - cdf (M.marginal 0) x - cdf (M.marginal 1) x) ≠ 0)]; ring
  dsimp only; rw [hratio_eq hs.2, hratio_eq ht.2]
  have hGt_pos : 0 < fkHRObj α r (cdf (M.marginal 0) t) (cdf (M.marginal 1) t) := by
    have hlt := hlt1 ht.2; dsimp only [fkHRObj]
    exact div_pos (by simpa only [← hss_eq t] using ht.2) (by linarith [hlt.1, hlt.2])
  exact sub_le_sub_right (one_div_le_one_div_of_le hGt_pos (hG hs.1 hst (hlt1 ht.2))) 1

/-- Under a bivariate Fischer–Köck copula `C_3(α, r)` with `α ∈ [-1, 0]` and `r ≥ 1`, the
series system lifetime is hazard-rate dominated by the parallel system lifetime (`T_S^D ≤_hr T_P^D`)
for arbitrary component marginal distributions. -/
theorem theorem_3_4_fischerKock_biv_nonpos_hr (M : DependentComponentModel 2)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  refine fk_hr_of_antitoneOn M hα hr hc fun {s t} _ hst ht_lt ↦ ?_
  have hsymm : ∀ u v : ℝ, fkHRObj α r u v = fkHRObj α r v u := fun u v ↦ by
    dsimp only [fkHRObj, fischerKockBivFun]
    rw [mul_comm u v, mul_right_comm α]; simp only [sub_sub, add_comm u v]
  have h0s : cdf (M.marginal 0) s ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, (monotone_cdf _ hst).trans_lt ht_lt.1⟩
  have h0t : cdf (M.marginal 0) t ∈ Set.Ico (0 : ℝ) 1 := ⟨cdf_nonneg _ _, ht_lt.1⟩
  have h1s : cdf (M.marginal 1) s ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cdf_nonneg _ _, (monotone_cdf _ hst).trans_lt ht_lt.2⟩
  have h1t : cdf (M.marginal 1) t ∈ Set.Ico (0 : ℝ) 1 := ⟨cdf_nonneg _ _, ht_lt.2⟩
  calc fkHRObj α r (cdf (M.marginal 0) t) (cdf (M.marginal 1) t)
      ≤ fkHRObj α r (cdf (M.marginal 0) s) (cdf (M.marginal 1) t) :=
          fkHRObj_antitoneOn_left_nonpos hα hα0 hr h1t h0s h0t (monotone_cdf _ hst)
    _ = fkHRObj α r (cdf (M.marginal 1) t) (cdf (M.marginal 0) s) := hsymm _ _
    _ ≤ fkHRObj α r (cdf (M.marginal 1) s) (cdf (M.marginal 0) s) :=
          fkHRObj_antitoneOn_left_nonpos hα hα0 hr h0s h1s h1t (monotone_cdf _ hst)
    _ = fkHRObj α r (cdf (M.marginal 0) s) (cdf (M.marginal 1) s) := hsymm _ _

/-- Under a bivariate Fischer–Köck copula `C_3(α, r)` with identical marginals `μ` and arbitrary
`α ∈ [-1, 1]`, `r ≥ 1`, the series lifetime is hazard-rate dominated by the parallel lifetime. -/
theorem theorem_3_4_fischerKock_biv_identical_hr (M : DependentComponentModel 2)
    {μ : Measure ℝ} (hm : ∀ i : Fin 2, M.marginal i = μ)
    {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hr : 1 ≤ r)
    (hc : M.copula = MultivariateCopula.equivBivariate.symm (fischerKockCopula α r hα hr)) :
    HazardRateLe M.seriesLaw M.parallelLaw := by
  refine fk_hr_of_antitoneOn M hα hr hc fun {s t} _ hst ht_lt ↦ ?_
  rw [hm 0, hm 1] at ht_lt ⊢
  exact fkHRObj_diag_antitoneOn hα hr ⟨cdf_nonneg _ _, (monotone_cdf _ hst).trans_lt ht_lt.1⟩
    ⟨cdf_nonneg _ _, ht_lt.1⟩ (monotone_cdf _ hst)

end FischerKockCopula

end Papers.arxiv_2503_21286
