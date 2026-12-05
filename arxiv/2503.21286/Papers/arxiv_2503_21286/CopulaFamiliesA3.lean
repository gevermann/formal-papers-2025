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

public import Papers.arxiv_2503_21286.CopulaFamiliesA2

import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multivariate Fischer–Köck Copulas (`r ∈ ℕ`) and Section 3.3 Counterexamples

This module completes Section 3.3 (`C_3(α, r)`) of `arXiv:2503.21286v1`:

- **Multivariate `r = 2` parallel Theorem 3.3(i)**: `theorem_3_3_i_fischerKockTwo_nonneg` and
  `theorem_3_3_i_fischerKockTwo_nonpos` wiring `CopulaFamiliesA2` ratio monotonicity to
  `RevHazardRateLe` and `StochOrderLe` for all `d ≥ 2` and `|α| ≤ 1/3`.
- **Arbitrary integer-power multivariate Fischer–Köck copula (`n ≥ 1`, `d ≥ 2`, `α ∈ [-1, 1]`)**:
  `fischerKockNatCopula` constructed probabilistically via the coordinatewise maximum of `n` i.i.d.
  `MultivariateCopula.fgm α` vectors (`hyperrectVol_measureReal_sublevel`), together with
  `theorem_3_3_i_fischerKockNat_nonneg`, `theorem_3_3_i_fischerKockNat_nonpos`, and the general
  functional Theorem 3.3(i) (`theorem_3_3_i_fischerKockFun_nonneg`,
  `theorem_3_3_i_fischerKockFun_nonpos`) for all `d ≥ 1` and real `r ≥ 1`.
- **Section 3.3 (Formalization Notes #5) counterexamples**:
  `fischerKockCopula_not_radiallySymmetric` (refuting radial symmetry of `C_3`),
  `not_table1_fischerKock_series_rhr_pos` (refuting Table 1's `T_S^D ≤_rhr T_S^I` / `≤_hr` / `≤_st`
  for `α > 0`), `not_table2_fischerKock_series_ua_neg` (refuting `UA` in SF and MRL for `α < 0`),
  and `exists_fischerKockTwo_three_series_erratum` (`d = 3, r = 2, α = 1/3` refutation of radial
  symmetry, series survival-ratio monotonicity, and `T_S^I ≤_hr T_S^D`).

## Main declarations

- `Papers.«arxiv-2503.21286».theorem_3_3_i_fischerKockTwo_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_fischerKockTwo_nonpos`
- `Papers.«arxiv-2503.21286».fischerKockNatCopula`,
  `Papers.«arxiv-2503.21286».fischerKockNatCopula_def`,
  `Papers.«arxiv-2503.21286».fischerKockNatCopula_apply`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_fischerKockNat_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_fischerKockNat_nonpos`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_fischerKockFun_nonneg`,
  `Papers.«arxiv-2503.21286».theorem_3_3_i_fischerKockFun_nonpos`
- `Papers.«arxiv-2503.21286».fischerKockCopula_not_radiallySymmetric`,
  `Papers.«arxiv-2503.21286».not_table1_fischerKock_series_rhr_pos`,
  `Papers.«arxiv-2503.21286».not_table2_fischerKock_series_ua_neg`,
  `Papers.«arxiv-2503.21286».exists_fischerKockTwo_three_series_erratum`

## Source correspondence

- Section 3.3 (`main.tex` lines 273–307, Theorem 3.3(i)) & Table 1 / Table 2 (`main.tex` lines
  600–601, 647).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2503_21286

/-! ### 1. Multivariate `r = 2` (`|α| ≤ 1/3`) Parallel Theorem 3.3(i) -/

section MultivariateParallel

/-- Multivariate `r = 2` Fischer–Köck parallel comparison (`α ∈ [0, 1/3]`, `d ≥ 2`):
`T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_3_i_fischerKockTwo_nonneg {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3))
    (hα0 : 0 ≤ α) (hc : M.copula = fischerKockTwoCopula α hα) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw :=
  theorem_2_2_parallel_rhr_decr M
    (fischerKockTwoCopula_parallelCopulaRatio_antitoneOn M hα hα0 hc)

/-- Multivariate `r = 2` Fischer–Köck parallel comparison (`α ∈ [-1/3, 0]`, `d ≥ 2`):
`T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_3_i_fischerKockTwo_nonpos {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {α : ℝ} (hα : α ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3))
    (hα0 : α ≤ 0) (hc : M.copula = fischerKockTwoCopula α hα) :
    RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw :=
  theorem_2_2_parallel_rhr_incr M
    (fischerKockTwoCopula_parallelCopulaRatio_monotoneOn M hα hα0 hc)

end MultivariateParallel

/-! ### 2. Integer-Power Multivariate Fischer–Köck Copula and General Theorem 3.3(i) -/

section FischerKockNatAndFun

/-- Multivariate `r = n` (`n ≥ 1`) Fischer–Köck copula `C_3^{(n)}` on `[0, 1]^d` (`d ≥ 2`,
`α ∈ [-1, 1]`), realized as the law of the coordinatewise `n`-th power of the maximum of `n`
independent `MultivariateCopula.fgm α` vectors. -/
def fischerKockNatCopula {d : ℕ} [d.AtLeastTwo] (n : ℕ) (hn : 1 ≤ n)
    (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) : MultivariateCopula d where
  toFun u := fischerKockFun α (n : ℝ) u
  grounded' := fun u ⟨i, hi⟩ ↦ by
    rw [fischerKockFun_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  uniform_margin' i t := by
    have h1 : ∀ j ≠ i, (Function.update (1 : Fin d → unitInterval) i t j : ℝ) = 1 :=
      fun j hj ↦ by simp [Function.update_of_ne hj]
    have hprod1 :
        (∏ j : Fin d, (Function.update (1 : Fin d → unitInterval) i t j : ℝ)) = t := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Finset.prod_eq_one (fun j hj ↦ h1 j (Finset.ne_of_mem_erase hj)), mul_one]
    have hprod2 : (∏ j : Fin d,
        (1 - (Function.update (1 : Fin d → unitInterval) i t j : ℝ) ^ (1 / (n : ℝ)))) = 0 := by
      let j₀ : Fin d :=
        if i = ⟨0, NeZero.pos d⟩ then ⟨1, Nat.AtLeastTwo.one_lt⟩ else ⟨0, NeZero.pos d⟩
      have hj₀ : j₀ ≠ i := by
        dsimp only [j₀]; split_ifs with h
        · exact Fin.ne_of_val_ne (by simp [h])
        · exact Ne.symm h
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [h1 j₀ hj₀, Real.one_rpow, sub_self])
    rw [fischerKockFun_apply, hprod1, hprod2, mul_zero, add_zero, Real.one_rpow, mul_one]
  hyperrectVol_nonneg' a b hab := by
    let C₀ : MultivariateCopula d := MultivariateCopula.fgm (d := d) α hα
    let P : Measure (Fin n → Fin d → ℝ) := Measure.pi (fun _ : Fin n ↦ C₀.measure)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let Y : Fin d → (Fin n → Fin d → ℝ) → ℝ :=
      fun i ω ↦ (Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ ω k i) ^ n
    have hY : ∀ i : Fin d, Measurable (Y i) := fun i ↦ by
      have heq : Y i = fun ω ↦ (⨆ k : Fin n, ω k i) ^ n := funext fun ω ↦ by
        simp [Y, Finset.sup'_univ_eq_ciSup]
      rw [heq]
      exact (Measurable.iSup fun k ↦
        (measurable_pi_apply i).comp (measurable_pi_apply k)).pow_const n
    have hS0 : MeasurableSet {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
      rw [show {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} =
          ⋂ i : Fin d, (fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Icc 0 1 by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage (measurable_pi_apply i)
    have hae : ∀ᵐ ω ∂P, ∀ k : Fin n, ∀ i : Fin d, ω k i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro k
      rw [ae_iff]
      have hmap : P.map (Function.eval k) = C₀.measure := by
        change (Measure.pi fun _ : Fin n ↦ C₀.measure).map (Function.eval k) = C₀.measure
        rw [Measure.pi_map_eval, Finset.prod_eq_one (fun _ _ ↦ measure_univ), one_smul]
      have hpre : {ω : Fin n → Fin d → ℝ | ¬ ∀ i : Fin d, ω k i ∈ Set.Icc (0 : ℝ) 1} =
          Function.eval k ⁻¹' {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}ᶜ := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hS0.compl, hmap]
      exact ae_iff.mp C₀.ae_mem_Icc_measure
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsublevel (u : Fin d → unitInterval) :
        P.real {ω | ∀ i : Fin d, Y i ω ≤ (u i : ℝ)} = fischerKockFun α (n : ℝ) u := by
      let u' : Fin d → unitInterval := fun i ↦
        ⟨(u i : ℝ) ^ (1 / (n : ℝ)),
          Real.rpow_nonneg (unitInterval.nonneg (u i)) _,
          Real.rpow_le_one (unitInterval.nonneg (u i)) (unitInterval.le_one (u i))
            (div_nonneg zero_le_one hn_pos.le)⟩
      have hae_set :
          ({ω : Fin n → Fin d → ℝ | ∀ i : Fin d, Y i ω ≤ (u i : ℝ)}) =ᵐ[P]
            Set.univ.pi (fun _ : Fin n ↦ {x : Fin d → ℝ | ∀ i : Fin d, x i ≤ (u' i : ℝ)}) := by
        filter_upwards [hae] with ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Y]
        rw [forall_comm]
        refine forall_congr' fun i ↦ ?_
        set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ ω k i
        have hM_nn : 0 ≤ M := (hω ⟨0, hn⟩ i).1.trans
          (Finset.le_sup' (fun k : Fin n ↦ ω k i) (Finset.mem_univ ⟨0, hn⟩))
        have hu'_eq : (u' i : ℝ) = (u i : ℝ) ^ (1 / (n : ℝ)) := rfl
        have hM_le : (∀ a : Fin n, ω a i ≤ (u' i : ℝ)) ↔ M ≤ (u' i : ℝ) := by
          simp [M]
        rw [hM_le, hu'_eq]
        change M ^ n ≤ (u i : ℝ) ↔ M ≤ (u i : ℝ) ^ (1 / (n : ℝ))
        constructor
        · intro hMn
          have hM_eq : M = (M ^ n) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn, mul_one_div_cancel hn_pos.ne',
              Real.rpow_one]
          rw [hM_eq]
          exact Real.rpow_le_rpow (pow_nonneg hM_nn n) hMn (div_nonneg zero_le_one hn_pos.le)
        · intro hMu
          calc M ^ n ≤ ((u i : ℝ) ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ hM_nn hMu n
            _ = (u i : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (unitInterval.nonneg (u i)),
                one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      rw [measureReal_congr hae_set]
      simp only [P, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hC0 : (C₀.measure {x : Fin d → ℝ | ∀ i : Fin d, x i ≤ (u' i : ℝ)}).toReal = C₀ u' := by
        simpa [measureReal_def] using C₀.measureReal_forall_le u'
      simp_rw [hC0, Finset.prod_const, Finset.card_fin]
      rw [MultivariateCopula.fgm_apply, mul_pow, ← Finset.prod_pow]
      have hprod_u : (∏ i : Fin d, (u' i : ℝ) ^ n) = ∏ i : Fin d, (u i : ℝ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change ((u i : ℝ) ^ (1 / (n : ℝ))) ^ n = (u i : ℝ)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (unitInterval.nonneg (u i)),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one]
      rw [hprod_u, ← Real.rpow_natCast, fischerKockFun_apply]
    have hfun : (fun u : Fin d → unitInterval ↦ fischerKockFun α (n : ℝ) u) =
        fun u ↦ P.real {ω | ∀ i : Fin d, Y i ω ≤ (u i : ℝ)} :=
      funext fun u ↦ (hsublevel u).symm
    rw [hfun, hyperrectVol_measureReal_sublevel P Y hY hab]
    exact measureReal_nonneg

/-- Definitional unfolding of `fischerKockNatCopula`. -/
theorem fischerKockNatCopula_def {d : ℕ} [d.AtLeastTwo] (n : ℕ) (hn : 1 ≤ n)
    (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (u : Fin d → unitInterval) :
    fischerKockNatCopula n hn α hα u =
      (∏ i : Fin d, (u i : ℝ)) *
        (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / (n : ℝ)))) ^ (n : ℝ) := by
  rw [← MultivariateCopula.toFun_eq_coe]
  rfl

/-- Pointwise evaluation of `fischerKockNatCopula`. -/
@[simp, grind =]
theorem fischerKockNatCopula_apply {d : ℕ} [d.AtLeastTwo] (n : ℕ) (hn : 1 ≤ n)
    (α : ℝ) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (u : Fin d → unitInterval) :
    fischerKockNatCopula n hn α hα u =
      (∏ i : Fin d, (u i : ℝ)) *
        (1 + α * ∏ i : Fin d, (1 - (u i : ℝ) ^ (1 / (n : ℝ)))) ^ (n : ℝ) :=
  fischerKockNatCopula_def n hn α hα u

/-- General **Theorem 3.3(i)** on `fischerKockFun` (`α ∈ [0, 1]`, `r ≥ 1`, `d ≥ 1`):
`M.parallelCopulaRatio` is nonincreasing, giving `T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_3_i_fischerKockFun_nonneg {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hα0 : 0 ≤ α) (hr : 1 ≤ r) (hc : ∀ u, M.copula u = fischerKockFun α r u) :
    AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw := by
  have hanti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
    rw [show M.parallelCopulaRatio = fun t ↦
        fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t from
      funext fun t ↦ by rw [DependentComponentModel.parallelCopulaRatio_def, hc]]
    exact fischerKockFun_ratio_antitoneOn M hα hα0 hr
  exact ⟨hanti, theorem_2_2_parallel_rhr_decr M hanti⟩

/-- General **Theorem 3.3(i)** on `fischerKockFun` (`α ∈ [-1, 0]`, `r ≥ 1`, `d ≥ 1`):
`M.parallelCopulaRatio` is nondecreasing, giving `T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_3_i_fischerKockFun_nonpos {d : ℕ} [NeZero d]
    (M : DependentComponentModel d) {α r : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1)
    (hα0 : α ≤ 0) (hr : 1 ≤ r) (hc : ∀ u, M.copula u = fischerKockFun α r u) :
    MonotoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} ∧
      RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw := by
  have hmono : MonotoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin d, cdf (M.marginal i) t} := by
    rw [show M.parallelCopulaRatio = fun t ↦
        fischerKockFun α r (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin d, cdf (M.marginal i) t from
      funext fun t ↦ by rw [DependentComponentModel.parallelCopulaRatio_def, hc]]
    exact fischerKockFun_ratio_monotoneOn M hα hα0 hr
  exact ⟨hmono, theorem_2_2_parallel_rhr_incr M hmono⟩

/-- Multivariate **Theorem 3.3(i)** (`r = n ≥ 1`, `α ∈ [0, 1]`, `d ≥ 2`): under
`fischerKockNatCopula n hn α hα`, `T_P^D ≤_rhr T_P^I` and `T_P^D ≤_st T_P^I`. -/
theorem theorem_3_3_i_fischerKockNat_nonneg {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : 0 ≤ α)
    (hc : M.copula = fischerKockNatCopula n hn α hα) :
    RevHazardRateLe M.parallelLaw M.parallelIndepLaw ∧
      StochOrderLe M.parallelLaw M.parallelIndepLaw :=
  (theorem_3_3_i_fischerKockFun_nonneg M hα hα0 (Nat.one_le_cast.mpr hn)
    fun u ↦ by rw [hc, fischerKockNatCopula_apply, fischerKockFun_apply]).2

/-- Multivariate **Theorem 3.3(i)** (`r = n ≥ 1`, `α ∈ [-1, 0]`, `d ≥ 2`): under
`fischerKockNatCopula n hn α hα`, `T_P^I ≤_rhr T_P^D` and `T_P^I ≤_st T_P^D`. -/
theorem theorem_3_3_i_fischerKockNat_nonpos {d : ℕ} [d.AtLeastTwo]
    (M : DependentComponentModel d) {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (hα0 : α ≤ 0)
    (hc : M.copula = fischerKockNatCopula n hn α hα) :
    RevHazardRateLe M.parallelIndepLaw M.parallelLaw ∧
      StochOrderLe M.parallelIndepLaw M.parallelLaw :=
  (theorem_3_3_i_fischerKockFun_nonpos M hα hα0 (Nat.one_le_cast.mpr hn)
    fun u ↦ by rw [hc, fischerKockNatCopula_apply, fischerKockFun_apply]).2

end FischerKockNatAndFun

/-! ### 3. Section 3.3 (Formalization Notes #5) Counterexamples -/

section Errata4Counterexamples

private lemma expMeasure_Iio_zero_local (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
    (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

private lemma cdf_expMeasure_of_nonneg_local {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    cdf (expMeasure lam) t = 1 - Real.exp (-lam * t) := by
  have hs := survivalFun_expMeasure_of_nonneg hlam ht
  rw [survivalFun_def] at hs; linarith

private lemma lintegral_ofReal_id_eq_survivalFun_local {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ t) := by
  rw [lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max x 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1; ext x; simp only [mem_Ioi, mem_ofPred_eq, lt_max_iff, hs.not_gt, or_false]

private lemma integrable_id_of_stochOrderLe_local {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ0 : μ (Set.Iio 0) = 0)
    (hst : StochOrderLe μ ν) (hν : Integrable id ν) : Integrable id μ := by
  have hmax_lt_top : ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂μ < ⊤ := by
    rw [lintegral_ofReal_id_eq_survivalFun_local]
    have hle : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ t) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun ν t) :=
      setLIntegral_mono' measurableSet_Ioi fun t _ ↦
        ENNReal.ofReal_le_ofReal (stochOrderLe_iff.mp hst t)
    have hfin : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (survivalFun ν t) < ⊤ :=
      ((lintegral_ofReal_ne_top_iff_integrable
        (measurable_survivalFun ν).aestronglyMeasurable
        (ae_of_all _ fun t ↦ survivalFun_nonneg ν t)).mpr
          (integrableOn_survivalFun_Ioi_zero hν)).lt_top
    exact hle.trans_lt hfin
  have hmax_int : Integrable (fun x : ℝ ↦ max x 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun _ ↦ le_max_right _ _)).mp hmax_lt_top.ne
  have hae_nn : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; convert hμ0 using 2; ext x; simp
  exact hmax_int.congr (hae_nn.mono fun _ hx ↦ max_eq_left hx)

private lemma rpow_half_nine_div_25 : (9 / 25 : ℝ) ^ (1 / 2 : ℝ) = 3 / 5 := by
  rw [show (9 / 25 : ℝ) = (3 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

private lemma rpow_half_sixteen_div_25 : (16 / 25 : ℝ) ^ (1 / 2 : ℝ) = 4 / 5 := by
  rw [show (16 / 25 : ℝ) = (4 / 5 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]

/-- **Counterexample to radial symmetry of `C_3` (Formalization Notes #5, `main.tex:277–278`)**:
for `C := fischerKockCopula 1 2`, at `u = v = 9/25`, `C(9/25, 9/25) = 68121/390625 ≠
63681/390625 = C.survival(9/25, 9/25)`, so `C.survival ≠ C`, `¬ C.IsRadiallySymmetric`, and
`¬ IsRadiallySymmetric (MultivariateCopula.equivBivariate.symm C)`. -/
theorem fischerKockCopula_not_radiallySymmetric :
    let C := fischerKockCopula 1 2 (by norm_num) (by norm_num)
    C.survival ≠ C ∧ ¬ C.IsRadiallySymmetric ∧
      ¬ IsRadiallySymmetric (MultivariateCopula.equivBivariate.symm C) := by
  intro C
  let u : unitInterval := ⟨9 / 25, by norm_num, by norm_num⟩
  have hC : C u u = 68121 / 390625 := by
    simp only [C, fischerKockCopula_apply, u, rpow_half_nine_div_25]
    norm_num
  have hS : C.survival u u = 63681 / 390625 := by
    rw [Copula.survival_apply]
    simp only [C, fischerKockCopula_apply, unitInterval.coe_symm_eq, u]
    rw [show (1 - (9 / 25 : ℝ)) = 16 / 25 by norm_num, rpow_half_sixteen_div_25]
    norm_num
  have hne : C.survival ≠ C := fun h ↦ by
    have hev := congrArg (fun D : Copula ↦ D u u) h
    rw [hS, hC] at hev
    norm_num at hev
  have hnot_biv : ¬ C.IsRadiallySymmetric := fun h ↦ hne (Copula.isRadiallySymmetric_iff.mp h)
  have hnot_mv : ¬ IsRadiallySymmetric (MultivariateCopula.equivBivariate.symm C) := fun h ↦ by
    have hbiv := (isRadiallySymmetric_equivBivariate_iff _).mpr h
    rw [MultivariateCopula.equivBivariate.apply_symm_apply] at hbiv
    exact hnot_biv hbiv
  exact ⟨hne, hnot_biv, hnot_mv⟩

/-- **Counterexample to Table 1's `T_S^D ≤_rhr T_S^I` / `≤_hr` / `≤_st` for Fischer–Köck with
`α > 0` (Notes #5, `main.tex:600–601`)**: on `M : DependentComponentModel 2` with
`expMeasure 1` marginals and `fischerKockCopula 1 2`, at `t = log (25 / 16)` one has
`S_S^D(t) = 177496/390625 > 160000/390625 = S_S^I(t)`, refuting `AntitoneOn` of
`seriesSurvivalCopulaRatio`, `RevHazardRateLe M.seriesLaw M.seriesIndepLaw`,
`StochOrderLe M.seriesLaw M.seriesIndepLaw`, and `HazardRateLe M.seriesLaw M.seriesIndepLaw`. -/
theorem not_table1_fischerKock_series_rhr_pos :
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let hsupp : expMeasure (1 : ℝ) (Set.Iio 0) = 0 :=
      measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
        (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
    let M : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ inferInstance, fun _ ↦ hsupp,
        MultivariateCopula.equivBivariate.symm
          (fischerKockCopula 1 2 (by norm_num) (by norm_num))⟩
    ¬ AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      ¬ RevHazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ¬ StochOrderLe M.seriesLaw M.seriesIndepLaw ∧
      ¬ HazardRateLe M.seriesLaw M.seriesIndepLaw := by
  intro hprob hsupp M
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := hprob
  let t : ℝ := Real.log (25 / 16)
  have ht0 : 0 ≤ t := Real.log_nonneg (by norm_num)
  have hs0 : survivalFun (expMeasure 1) 0 = 1 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos le_rfl]; norm_num
  have hc0 : cdf (expMeasure 1) 0 = 0 := by
    rw [cdf_expMeasure_of_nonneg_local one_pos le_rfl]; norm_num
  have hst : survivalFun (expMeasure 1) t = 16 / 25 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos ht0, neg_one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hct : cdf (expMeasure 1) t = 9 / 25 := by
    have := hst; rw [survivalFun_def] at this; linarith
  have hsurv_mv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm
        (fischerKockCopula 1 2 (by norm_num) (by norm_num)).survival := by
    apply MultivariateCopula.equivBivariate.injective
    simp [M, MultivariateCopula.equivBivariate_survival]
  have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
    rw [M.survivalFun_seriesIndepLaw]; simp [M, hs0]
  have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
    rw [M.survivalFun_seriesLaw, hsurv_mv, MultivariateCopula.equivBivariate_symm_apply,
      Copula.survival_apply]
    simp only [M, unitInterval.coe_symm_eq, unitInterval.symm_symm, coe_cdfUnit, hc0,
      fischerKockCopula_apply]
    norm_num
  have hSIt : survivalFun M.seriesIndepLaw t = 160000 / 390625 := by
    rw [M.survivalFun_seriesIndepLaw]; simp [M, hst]; norm_num
  have hSDt : survivalFun M.seriesLaw t = 177496 / 390625 := by
    rw [M.survivalFun_seriesLaw, hsurv_mv, MultivariateCopula.equivBivariate_symm_apply,
      Copula.survival_apply]
    simp only [M, unitInterval.coe_symm_eq, unitInterval.symm_symm, coe_cdfUnit, hct,
      fischerKockCopula_apply]
    rw [rpow_half_nine_div_25]
    norm_num
  have hnot_st : ¬ StochOrderLe M.seriesLaw M.seriesIndepLaw := fun hst_ord ↦ by
    have hle := stochOrderLe_iff.mp hst_ord t
    rw [hSDt, hSIt] at hle
    norm_num at hle
  have hnot_rhr : ¬ RevHazardRateLe M.seriesLaw M.seriesIndepLaw := fun hrhr ↦
    hnot_st (stochOrderLe_of_revHazardRateLe hrhr)
  have hnot_hr : ¬ HazardRateLe M.seriesLaw M.seriesIndepLaw := fun hhr ↦ by
    have hle := hazardRateLe_iff.mp hhr le_rfl ht0
    rw [hSDt, hSI0, hSD0, hSIt] at hle
    norm_num at hle
  have hnot_anti : ¬ AntitoneOn M.seriesSurvivalCopulaRatio
      {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) x} := fun hanti ↦ by
    have hmem0 : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) x} :=
      ⟨le_rfl, by simp [M, hs0]⟩
    have hmemt : t ∈ {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) x} :=
      ⟨ht0, by simp [M, hst]⟩
    have hle := hanti hmem0 hmemt ht0
    have hR0 : M.seriesSurvivalCopulaRatio 0 = 1 := by
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply,
        ← M.survivalFun_seriesLaw, ← M.survivalFun_seriesIndepLaw, hSD0, hSI0]
      norm_num
    have hRt : M.seriesSurvivalCopulaRatio t = 177496 / 160000 := by
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply,
        ← M.survivalFun_seriesLaw, ← M.survivalFun_seriesIndepLaw, hSDt, hSIt]
      norm_num
    rw [hR0, hRt] at hle
    norm_num at hle
  exact ⟨hnot_anti, hnot_rhr, hnot_st, hnot_hr⟩

/-- **Counterexample to Table 2's `UA` in SF and MRL for Fischer–Köck with `α < 0`
(Formalization Notes #5, `main.tex:647`)**: on `M : DependentComponentModel 2` with `expMeasure 1`
marginals and `fischerKockCopula (-1) 2`, one has `T_S^D ≤_hr T_S^I` (`HazardRateLe`), whereas
`StochOrderLe M.seriesIndepLaw M.seriesLaw` fails at `t = log (25 / 16)` and
`MrlOrderLe M.seriesIndepLaw M.seriesLaw` fails at `t = 0` (`m_{S}^D(0) < m_S^I(0)`). -/
theorem not_table2_fischerKock_series_ua_neg :
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let hsupp : expMeasure (1 : ℝ) (Set.Iio 0) = 0 :=
      measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
        (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
    let M : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ inferInstance, fun _ ↦ hsupp,
        MultivariateCopula.equivBivariate.symm
          (fischerKockCopula (-1) 2 (by norm_num) (by norm_num))⟩
    HazardRateLe M.seriesLaw M.seriesIndepLaw ∧
      ¬ StochOrderLe M.seriesIndepLaw M.seriesLaw ∧
      ¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw := by
  intro hprob hsupp M
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := hprob
  let _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) := isProbabilityMeasure_expMeasure two_pos
  have hord := theorem_3_3_ii_biv_nonpos M (α := -1) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) rfl
  have hhr : HazardRateLe M.seriesLaw M.seriesIndepLaw := hord.1
  have hc0 : ∀ i : Fin 2, cdf (M.marginal i) 0 = 0 := fun _ ↦ by
    rw [cdf_expMeasure_of_nonneg_local one_pos le_rfl]; norm_num
  have hst_rev : StochOrderLe M.seriesLaw M.seriesIndepLaw := hord.2.1 hc0
  have hsurv_mv : M.copula.survival =
      MultivariateCopula.equivBivariate.symm
        (fischerKockCopula (-1) 2 (by norm_num) (by norm_num)).survival := by
    apply MultivariateCopula.equivBivariate.injective
    simp [M, MultivariateCopula.equivBivariate_survival]
  have hindep_eq : M.seriesIndepLaw = expMeasure 2 := by
    refine (survivalFun_eq_iff M.seriesIndepLaw (expMeasure 2)).mp fun x ↦ ?_
    rw [M.survivalFun_seriesIndepLaw]
    rcases le_or_gt 0 x with hx | hx
    · simp only [M, Fin.prod_univ_two, survivalFun_expMeasure_of_nonneg one_pos hx,
        survivalFun_expMeasure_of_nonneg two_pos hx, ← Real.exp_add]
      congr 1; ring
    · simp only [M, Fin.prod_univ_two, survivalFun_expMeasure_of_neg one_pos hx,
        survivalFun_expMeasure_of_neg two_pos hx, mul_one]
  have hnot_st : ¬ StochOrderLe M.seriesIndepLaw M.seriesLaw := fun hst ↦ by
    let t : ℝ := Real.log (25 / 16)
    have ht0 : 0 ≤ t := Real.log_nonneg (by norm_num)
    have hst_exp : survivalFun (expMeasure 1) t = 16 / 25 := by
      rw [survivalFun_expMeasure_of_nonneg one_pos ht0, neg_one_mul, Real.exp_neg,
        Real.exp_log (by norm_num)]; norm_num
    have hct_exp : cdf (expMeasure 1) t = 9 / 25 := by
      have := hst_exp; rw [survivalFun_def] at this; linarith
    have hSIt : survivalFun M.seriesIndepLaw t = 160000 / 390625 := by
      rw [M.survivalFun_seriesIndepLaw]; simp [M, hst_exp]; norm_num
    have hSDt : survivalFun M.seriesLaw t = 145096 / 390625 := by
      rw [M.survivalFun_seriesLaw, hsurv_mv, MultivariateCopula.equivBivariate_symm_apply,
        Copula.survival_apply]
      simp only [M, unitInterval.coe_symm_eq, unitInterval.symm_symm, coe_cdfUnit, hct_exp,
        fischerKockCopula_apply]
      rw [rpow_half_nine_div_25]
      norm_num
    have hle := stochOrderLe_iff.mp hst t
    rw [hSIt, hSDt] at hle
    norm_num at hle
  have hnot_mrl : ¬ MrlOrderLe M.seriesIndepLaw M.seriesLaw := fun hmrl ↦ by
    have hint_I : Integrable id M.seriesIndepLaw := by
      rw [hindep_eq]
      exact (TauCeti.Probability.integrable_pow_expMeasure two_pos 1).congr
        (ae_of_all _ fun x ↦ pow_one x)
    have hint_D : Integrable id M.seriesLaw :=
      integrable_id_of_stochOrderLe_local M.seriesLaw_Iio_zero hst_rev hint_I
    have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
      rw [hindep_eq, survivalFun_expMeasure_of_nonneg two_pos le_rfl]; norm_num
    have hc0_exp : cdf (expMeasure 1) 0 = 0 := hc0 0
    have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
      rw [M.survivalFun_seriesLaw, hsurv_mv, MultivariateCopula.equivBivariate_symm_apply,
        Copula.survival_apply]
      simp only [M, unitInterval.coe_symm_eq, unitInterval.symm_symm, coe_cdfUnit, hc0_exp,
        fischerKockCopula_apply]
      norm_num
    have hmrl0 := (mrlOrderLe_iff.mp hmrl 0 le_rfl (hSI0 ▸ one_pos)).2
    rw [meanResidualLife_def, hSI0, div_one, meanResidualLife_def, hSD0, div_one] at hmrl0
    have hint_on_I : IntegrableOn (survivalFun M.seriesIndepLaw) (Set.Ioi 0) :=
      integrableOn_survivalFun_Ioi_zero hint_I
    have hint_on_D : IntegrableOn (survivalFun M.seriesLaw) (Set.Ioi 0) :=
      integrableOn_survivalFun_Ioi_zero hint_D
    let g : ℝ → ℝ := fun x ↦ survivalFun M.seriesIndepLaw x - survivalFun M.seriesLaw x
    have hg_int : IntegrableOn g (Set.Ioi 0) := hint_on_I.sub hint_on_D
    have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (stochOrderLe_iff.mp hst_rev x)
    let a : ℝ := Real.log (3 / 2)
    let b : ℝ := Real.log 2
    let J : Set ℝ := Set.Ioc a b
    have ha_pos : 0 < a := Real.log_pos (by norm_num)
    have hab : a < b := Real.log_lt_log (by norm_num) (by norm_num)
    have hJ_sub : J ⊆ Set.Ioi 0 := fun x hx ↦ ha_pos.trans hx.1
    have hg_lower : ∀ x ∈ J, (31 / 2304 : ℝ) ≤ g x := fun x hx ↦ by
      have hx0 : 0 ≤ x := (hJ_sub hx).le
      let s : ℝ := Real.exp (-x)
      let u : ℝ := 1 - s
      have hs_lo : 1 / 2 ≤ s := by
        have hle := Real.exp_le_exp.mpr (neg_le_neg hx.2)
        have hb_eq : Real.exp (-b) = 1 / 2 := by
          dsimp only [b]; rw [Real.exp_neg, Real.exp_log two_pos, one_div]
        exact hb_eq ▸ hle
      have hs_hi : s < 2 / 3 := by
        have hlt := Real.exp_lt_exp.mpr (neg_lt_neg hx.1)
        have ha_eq : Real.exp (-a) = 2 / 3 := by
          dsimp only [a]; rw [Real.exp_neg, Real.exp_log (by norm_num), inv_div]
        exact hlt.trans_eq ha_eq
      have hu_lo : 1 / 3 < u := by dsimp only [u]; linarith
      have hu_hi : u ≤ 1 / 2 := by dsimp only [u]; linarith
      have hu_nn : 0 ≤ u := by linarith
      have hsq_lt : u ^ (1 / 2 : ℝ) < 3 / 4 := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
      have hsq_nn : 0 ≤ u ^ (1 / 2 : ℝ) := Real.rpow_nonneg hu_nn _
      have hfac_gt : 1 / 4 < 1 - u ^ (1 / 2 : ℝ) := by linarith
      have hfac_sq : 1 / 16 < (1 - u ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith
      have hfac_le : (1 - u ^ (1 / 2 : ℝ)) ^ 2 ≤ 1 := by nlinarith [hfac_gt]
      have hbase_hi : 1 - (1 - u ^ (1 / 2 : ℝ)) ^ 2 < 15 / 16 := by linarith
      have hbase_nn : 0 ≤ 1 - (1 - u ^ (1 / 2 : ℝ)) ^ 2 := by linarith
      have hpow2 : (1 - (1 - u ^ (1 / 2 : ℝ)) ^ 2) ^ 2 < 225 / 256 := by nlinarith
      have hdiff_gt : 31 / 256 < 1 - (1 - (1 - u ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by linarith
      have hu2_gt : 1 / 9 < u ^ 2 := by nlinarith
      have hSI_eq : survivalFun M.seriesIndepLaw x = s ^ 2 := by
        rw [M.survivalFun_seriesIndepLaw]
        simp only [M, Fin.prod_univ_two, survivalFun_expMeasure_of_nonneg one_pos hx0,
          neg_one_mul, s, sq]
      have hSD_eq : survivalFun M.seriesLaw x =
          1 - 2 * u + u ^ 2 * (1 - (1 - u ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by
        rw [M.survivalFun_seriesLaw, hsurv_mv, MultivariateCopula.equivBivariate_symm_apply,
          Copula.survival_apply]
        simp only [M, unitInterval.coe_symm_eq, unitInterval.symm_symm, coe_cdfUnit,
          cdf_expMeasure_of_nonneg_local one_pos hx0, neg_one_mul, fischerKockCopula_apply]
        have hu_eq : 1 - Real.exp (-x) = u := rfl
        rw [hu_eq, Real.rpow_two]
        ring
      have hg_eq : g x = u ^ 2 * (1 - (1 - (1 - u ^ (1 / 2 : ℝ)) ^ 2) ^ 2) := by
        dsimp only [g]
        rw [hSI_eq, hSD_eq]
        have hs_eq : s = 1 - u := by dsimp only [u]; ring
        rw [hs_eq]
        ring
      rw [hg_eq]
      nlinarith
    have hconst_le_J : ∫ _ in J, (31 / 2304 : ℝ) ≤ ∫ x in J, g x :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hg_int.mono_set hJ_sub) measurableSet_Ioc hg_lower
    have hJ_le_Ioi : ∫ x in J, g x ≤ ∫ x in Set.Ioi 0, g x :=
      setIntegral_mono_set hg_int (ae_of_all _ hg_nn) (Eventually.of_forall hJ_sub)
    have hconst_pos : 0 < ∫ _ in J, (31 / 2304 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le]
      exact mul_pos (sub_pos.mpr hab) (by norm_num)
    have hg_pos : 0 < ∫ x in Set.Ioi 0, g x :=
      hconst_pos.trans_le (hconst_le_J.trans hJ_le_Ioi)
    rw [integral_sub hint_on_I hint_on_D] at hg_pos
    linarith
  exact ⟨hhr, hnot_st, hnot_mrl⟩

/-- **Strengthened `d = 3, r = 2, α = 1/3` Fischer–Köck erratum witness (Formalization Notes #5)**:
the `expMeasure 1` model with `M.copula = fischerKockTwoCopula (1 / 3)` violates radial symmetry,
series survival-ratio monotonicity, and `HazardRateLe M.seriesIndepLaw M.seriesLaw`. -/
theorem exists_fischerKockTwo_three_series_erratum :
    ∃ (M : DependentComponentModel 3),
      M.copula = fischerKockTwoCopula (1 / 3) (by norm_num) ∧
        ¬ IsRadiallySymmetric M.copula ∧
        ¬ MonotoneOn M.seriesSurvivalCopulaRatio
          {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t} ∧
        ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let C : MultivariateCopula 3 := fischerKockTwoCopula (1 / 3) (by norm_num)
  let M : DependentComponentModel 3 :=
    { marginal := fun _ ↦ expMeasure 1
      isProbability := fun _ ↦ inferInstance
      nonneg_support := fun _ ↦ expMeasure_Iio_zero_local 1
      copula := C }
  have hnot_rad : ¬ IsRadiallySymmetric M.copula := fun hrad ↦ by
    let u : Fin 3 → unitInterval := fun _ ↦ ⟨9 / 25, by norm_num, by norm_num⟩
    have heq := congrArg (fun D : MultivariateCopula 3 ↦ D u) (isRadiallySymmetric_iff.mp hrad)
    dsimp only [M, C] at heq
    rw [survival_fischerKockTwoCopula, fischerKockTwoCopula_apply] at heq
    simp only [Finset.prod_const, Finset.card_fin, u, rpow_half_nine_div_25,
      show (1 - (9 / 25 : ℝ)) = 16 / 25 by norm_num, rpow_half_sixteen_div_25] at heq
    norm_num at heq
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
  have hsqrt_14 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hSI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
    rw [M.survivalFun_seriesIndepLaw]; simp [M, hsurv_0]
  have hSD0 : survivalFun M.seriesLaw 0 = 1 := by
    rw [M.survivalFun_seriesLaw]
    dsimp only [M, C]
    rw [survival_fischerKockTwoCopula (d := 3)]
    simp only [Fin.prod_univ_three, unitInterval.coe_symm_eq, coe_cdfUnit, hcdf_0]
    norm_num
  have hSIt : survivalFun M.seriesIndepLaw t = 27 / 64 := by
    rw [M.survivalFun_seriesIndepLaw]; simp [M, hsurv_t]; norm_num
  have hSDt_lt : survivalFun M.seriesLaw t < 27 / 64 := by
    rw [M.survivalFun_seriesLaw]
    dsimp only [M, C]
    rw [survival_fischerKockTwoCopula (d := 3)]
    simp only [Fin.prod_univ_three, unitInterval.coe_symm_eq, coe_cdfUnit, hcdf_t]
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num,
      hsqrt_14]
    norm_num
  have hnot_mono : ¬ MonotoneOn M.seriesSurvivalCopulaRatio
      {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) x} := fun hmono ↦ by
    have hmem0 : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) x} :=
      ⟨le_rfl, by simp [M, hsurv_0]⟩
    have hmemt : t ∈ {x : ℝ | 0 ≤ x ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) x} :=
      ⟨ht0, by simp [M, hsurv_t]⟩
    have hle := hmono hmem0 hmemt ht0
    have hR0 : M.seriesSurvivalCopulaRatio 0 = 1 := by
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply,
        ← M.survivalFun_seriesLaw, ← M.survivalFun_seriesIndepLaw, hSD0, hSI0]
      norm_num
    have hRt : M.seriesSurvivalCopulaRatio t < 1 := by
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply,
        ← M.survivalFun_seriesLaw, ← M.survivalFun_seriesIndepLaw, hSIt]
      linarith
    linarith
  have hnot_hr : ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw := fun hhr ↦ by
    have hle := hazardRateLe_iff.mp hhr le_rfl ht0
    rw [hSI0, hSD0, hSIt] at hle
    linarith
  exact ⟨M, rfl, hnot_rad, hnot_mono, hnot_hr⟩

end Errata4Counterexamples

end Papers.arxiv_2503_21286
