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
public import Papers.arxiv_2503_21286.CopulaFamiliesA
public import Papers.arxiv_2503_21286.CopulaFamiliesA2
public import Papers.arxiv_2503_21286.CopulaFamiliesB
public import Papers.arxiv_2503_21286.CopulaFamiliesC
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Genuine-Carrier Counterexamples for Repaired Statements in `arXiv:2503.21286v1`

This module formalizes complete, `sorry`-free counterexamples on canonical shared carriers
(`DependentComponentModel`, `MultivariateCopula`, `Copula`, `expMeasure`, and smooth
positive-density pushforward laws on `[0, ∞)`) justifying mathematical repairs across
`Foundations`, `CopulaFamiliesA`, `CopulaFamiliesA2`, `CopulaFamiliesB`, and
`CopulaFamiliesC`:

1. **Proposition 2.1 ordered-pair overcounting (`not_proposition_2_1_ordered_pairs`,
   `main.tex` lines 142–146)**: on `M : DependentComponentModel 2` with `expMeasure 1` marginals
   and `MultivariateCopula.indep 2` at `t = (log 2, log 2)`, the literal ordered-pair sum gives
   `1 - S_1 + S_2^{\mathrm{ord}} = 1/2 ≠ 1/4 = P(X_1 > t_1, X_2 > t_2)`, whereas unordered
   `powersetCard 2` gives `1/4`.
2. **Theorem 2.4 non-identical marginals failure (`not_theorem_2_4_nonidentical_exp`,
   `main.tex` lines 221–223)**: on `M : DependentComponentModel 2` with exponential marginals
   `expMeasure 1`, `expMeasure 3` and radially symmetric copula `C = (4/5) M + (1/5) W`.
3. **Theorem 3.2 odd-`d` survival sign & non-identical smooth marginals
   (`not_theorem_3_2_fgm_odd_three`, `not_theorem_3_2_fgm_nonidentical`)** and **Theorem 3.4
   non-identical smooth marginals (`not_theorem_3_4_fischerKock_nonidentical`)**.
4. **Section 3.9 `fischerHinzmannFun` `m ≠ 1` non-copula & misplaced-paste refutations
   (`fischerHinzmannFun_not_copula_of_ne_one`, `not_fischerHinzmannOne_const_ratio`)**.
5. **Section 3.7 Marshall–Olkin positive-exponent & ordering counterexamples
   (`marshallOlkinPosExp_not_copula`, `not_marshallOlkin_source_directions`)**.
6. **Section 1 aging intensity `L(t)` integral-limit divergence (`agingIntensity_expMeasure_eq_one`,
   `not_integrableOn_hazardRate_Ici_expMeasure`, `main.tex` line 58)**: for `expMeasure r`
   (`r > 0`), `agingIntensity (expMeasure r) t = 1` via `∫₀^t r(u) du = r t`, whereas the
   printed upper-tail integral `∫_t^∞ r(u) du` diverges (`¬ IntegrableOn ... (Ici t)`).
7. **Section 3.10 (`C_{11}`) errata (`not_theorem_3_10_series_odd_sign`, `not_theorem_3_10_typo_ki`,
   `rodriguezLallena_dist_div_prod_survival_monotoneOn`, `main.tex` lines 523–528, 622–623)**:
   `d = 3` survival-ratio parity sign flip, `k_i = (a_1 - 1)/(a_i + b_i - 1)` index discrepancy,
   and strict monotonicity of literal `C_{11}(u(t)) / Ĉ_1(û(t))`.

## Main declarations

- `Papers.«arxiv-2503.21286».not_proposition_2_1_ordered_pairs`
- `Papers.«arxiv-2503.21286».not_theorem_2_4_nonidentical_exp`
- `Papers.«arxiv-2503.21286».not_theorem_3_2_fgm_odd_three`
- `Papers.«arxiv-2503.21286».errataBurrLaw1`, `errataBurrLaw2`,
  `errataBurrLaw1_hasPosDensityOn_Ioi`, `errataBurrLaw2_hasPosDensityOn_Ioi`
- `Papers.«arxiv-2503.21286».not_theorem_3_2_fgm_nonidentical`
- `Papers.«arxiv-2503.21286».not_theorem_3_4_fischerKock_nonidentical`
- `Papers.«arxiv-2503.21286».fischerHinzmannFun_not_copula_of_ne_one`,
  `not_fischerHinzmannOne_const_ratio`
- `Papers.«arxiv-2503.21286».marshallOlkinPosExp_not_copula`,
  `not_marshallOlkin_source_directions`
- `Papers.«arxiv-2503.21286».agingIntensity_expMeasure_eq_one`,
  `not_integrableOn_hazardRate_Ici_expMeasure`
- `Papers.«arxiv-2503.21286».not_theorem_3_10_series_odd_sign`,
  `not_theorem_3_10_typo_ki`, `rodriguezLallena_dist_div_prod_survival_monotoneOn`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2503_21286

/-! ### 0. Shared Exponential & Two-Component Helpers -/

section SharedHelpers

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
    (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure r))

private lemma cdf_expMeasure_of_nonneg {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    cdf (expMeasure lam) t = 1 - Real.exp (-lam * t) := by
  have hs := survivalFun_expMeasure_of_nonneg hlam ht
  rw [survivalFun_def] at hs; linarith

private lemma univ_inf'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) :=
  le_antisymm
    (le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1)))
    ((Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun i _ ↦ by
      fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _])

end SharedHelpers

/-! ### 1. Proposition 2.1 Ordered-Pair Overcounting Counterexample (`main.tex` lines 142–146) -/

section Proposition21Counterexample

/-- **Counterexample to the literal ordered-pair sum in Proposition 2.1 (`main.tex` lines
142–146)**: on `M : DependentComponentModel 2` with `expMeasure 1` marginals and
`MultivariateCopula.indep 2` at `t = (log 2, log 2)`, both in copula-slice form and under the
joint law `P = Measure.pi M.marginal`:
- true joint survival `P(X_1 > log 2, X_2 > log 2) = 1 / 4`;
- `S_1 = ∑_{i=1}^2 P(X_i ≤ log 2) = 1`;
- literal ordered-pair sum `S_2^{\mathrm{ord}} = ∑_i ∑_{j ≠ i} P(X_i ≤ log 2, X_j ≤ log 2) = 1/2`,
  giving `1 - S_1 + S_2^{\mathrm{ord}} = 1/2 ≠ 1/4`;
- unordered `powersetCard 2` sum gives `1 - S_1 + S_2^{\mathrm{unord}} = 1/4`. -/
theorem not_proposition_2_1_ordered_pairs :
    let M : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ by exact isProbabilityMeasure_expMeasure one_pos,
        fun _ ↦ by exact expMeasure_Iio_zero 1, MultivariateCopula.indep 2⟩
    let P : Measure (Fin 2 → ℝ) := Measure.pi M.marginal
    let t : Fin 2 → ℝ := fun _ ↦ Real.log 2
    let u : Fin 2 → unitInterval := fun i ↦ cdfUnit (M.marginal i) (t i)
    let S1_prob := ∑ i : Fin 2, P.real {x | x i ≤ t i}
    let S2_ord_prob := ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, P.real {x | x i ≤ t i ∧ x j ≤ t j}
    let S2_unord_prob := ∑ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2,
      P.real (⋂ i ∈ S, {x : Fin 2 → ℝ | x i ≤ t i})
    let S1_cop := ∑ i : Fin 2, M.copula.marginalSlice {i} u
    let S2_ord_cop := ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, M.copula.marginalSlice {i, j} u
    P.real {x | ∀ i, t i < x i} = 1 / 4 ∧
      survivalFun M.seriesLaw (Real.log 2) = 1 / 4 ∧
      1 - S1_prob + S2_ord_prob = 1 / 2 ∧
      1 - S1_prob + S2_ord_prob ≠ P.real {x | ∀ i, t i < x i} ∧
      1 - S1_cop + S2_ord_cop = 1 / 2 ∧
      1 - S1_cop + S2_ord_cop ≠ M.copula.survival (fun i ↦ unitInterval.symm (u i)) ∧
      1 - S1_prob + S2_unord_prob = P.real {x | ∀ i, t i < x i} := by
  intro M P t u S1_prob S2_ord_prob S2_unord_prob S1_cop S2_ord_cop
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsurv_log2 : survivalFun (expMeasure 1) (Real.log 2) = 1 / 2 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos hlog2_nn, neg_one_mul, Real.exp_neg,
      Real.exp_log two_pos]; norm_num
  have hcdf_log2 : cdf (expMeasure 1) (Real.log 2) = 1 / 2 := by
    rw [cdf_expMeasure_of_nonneg one_pos hlog2_nn, neg_one_mul, Real.exp_neg,
      Real.exp_log two_pos]; norm_num
  have hIic : (expMeasure (1 : ℝ)).real (Set.Iic (Real.log 2)) = 1 / 2 :=
    (cdf_eq_real _ _).symm.trans hcdf_log2
  have hIoi : (expMeasure (1 : ℝ)).real (Set.Ioi (Real.log 2)) = 1 / 2 :=
    (survivalFun_eq_measureReal_Ioi _ _).symm.trans hsurv_log2
  have hpi_real : ∀ s : Fin 2 → Set ℝ,
      P.real (Set.univ.pi s) = ∏ i : Fin 2, (expMeasure (1 : ℝ)).real (s i) := fun s ↦ by
    simp only [P, M, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hgt_prob : P.real {x | ∀ i, t i < x i} = 1 / 4 := by
    rw [show {x : Fin 2 → ℝ | ∀ i, t i < x i} = Set.univ.pi fun _ ↦ Set.Ioi (Real.log 2) by
      ext x; simp [t], hpi_real, Fin.prod_univ_two, hIoi]; norm_num
  have hle_single : ∀ i : Fin 2, P.real {x | x i ≤ t i} = 1 / 2 := fun i ↦ by
    rw [show {x : Fin 2 → ℝ | x i ≤ t i} =
        Set.univ.pi (Function.update (fun _ ↦ Set.univ) i (Set.Iic (Real.log 2))) by
      ext x; fin_cases i <;> simp [t], hpi_real, Fin.prod_univ_two]
    fin_cases i <;> simp [hIic, probReal_univ]
  have hle_both : P.real {x : Fin 2 → ℝ | x 0 ≤ t 0 ∧ x 1 ≤ t 1} = 1 / 4 := by
    rw [show {x : Fin 2 → ℝ | x 0 ≤ t 0 ∧ x 1 ≤ t 1} =
        Set.univ.pi fun _ ↦ Set.Iic (Real.log 2) by
      ext x; simp [t, Pi.le_def, Fin.forall_fin_two],
      hpi_real, Fin.prod_univ_two, hIic]; norm_num
  have hS1_prob : S1_prob = 1 := by
    dsimp only [S1_prob]; rw [Fin.sum_univ_two, hle_single 0, hle_single 1]; norm_num
  have hS2_ord_prob : S2_ord_prob = 1 / 2 := by
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hswap : {x : Fin 2 → ℝ | x 1 ≤ t 1 ∧ x 0 ≤ t 0} =
        {x : Fin 2 → ℝ | x 0 ≤ t 0 ∧ x 1 ≤ t 1} := by ext x; exact and_comm
    dsimp only [S2_ord_prob]
    rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton, hswap, hle_both]
    norm_num
  have hS2_unord_prob : S2_unord_prob = 1 / 4 := by
    have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    dsimp only [S2_unord_prob]; rw [hpc, Finset.sum_singleton]
    rw [show (⋂ i ∈ (Finset.univ : Finset (Fin 2)), {x : Fin 2 → ℝ | x i ≤ t i}) =
        {x : Fin 2 → ℝ | x 0 ≤ t 0 ∧ x 1 ≤ t 1} by ext x; simp [Fin.forall_fin_two], hle_both]
  have hsurv_cop : M.copula.survival (fun i ↦ unitInterval.symm (u i)) = 1 / 4 := by
    simp only [M, MultivariateCopula.survival_indep, MultivariateCopula.indep_apply,
      Fin.prod_univ_two, u, t, unitInterval.coe_symm_eq, coe_cdfUnit, hcdf_log2]; norm_num
  have hS1_cop : S1_cop = 1 := by
    dsimp only [S1_cop]
    rw [Fin.sum_univ_two, MultivariateCopula.marginalSlice_singleton,
      MultivariateCopula.marginalSlice_singleton]
    simp only [u, M, t, coe_cdfUnit, hcdf_log2]; norm_num
  have hS2_ord_cop : S2_ord_cop = 1 / 2 := by
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hu01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    have hu10 : ({1, 0} : Finset (Fin 2)) = Finset.univ := by decide
    dsimp only [S2_ord_cop]
    rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton, hu01, hu10,
      MultivariateCopula.marginalSlice_univ]
    simp only [M, MultivariateCopula.indep_apply, Fin.prod_univ_two, u, t, coe_cdfUnit, hcdf_log2]
    norm_num
  exact ⟨hgt_prob, M.survivalFun_seriesLaw _ ▸ hsurv_cop,
    by rw [hS1_prob, hS2_ord_prob]; norm_num,
    by rw [hS1_prob, hS2_ord_prob, hgt_prob]; norm_num,
    by rw [hS1_cop, hS2_ord_cop]; norm_num,
    by rw [hS1_cop, hS2_ord_cop, hsurv_cop]; norm_num,
    by rw [hS1_prob, hS2_unord_prob, hgt_prob]; norm_num⟩

end Proposition21Counterexample

/-! ### 2. Theorem 2.4 Non-Identical Marginals Counterexample (`main.tex` lines 221–223) -/

section Theorem24Counterexample

private def thm24Branch1 (x : ℝ) : ℝ := (4 / 5) / (1 - x ^ 3)

private def thm24Branch2 (x : ℝ) : ℝ :=
  (5 - 5 * x - x ^ 3) / (5 * (1 - x) * (1 - x ^ 3))

private lemma thm24Branch1_monotoneOn : MonotoneOn thm24Branch1 (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  have hx3 : x ^ 3 < 1 := pow_lt_one₀ hx.1.le hx.2 (by decide)
  have hy3 : y ^ 3 < 1 := pow_lt_one₀ hy.1.le hy.2 (by decide)
  have hxy3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx.1.le hxy 3
  exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hy3) (sub_le_sub_left hxy3 1)

private lemma thm24Branch2_monotoneOn_low :
    MonotoneOn thm24Branch2 (Set.Ioc 0 (69 / 100)) := by
  have hden_pos : ∀ x ∈ Set.Ioc (0 : ℝ) (69 / 100), 0 < 5 * (1 - x) * (1 - x ^ 3) := fun x hx ↦ by
    have hx1 : x < 1 := hx.2.trans_lt (by norm_num)
    have hx3 : x ^ 3 < 1 := pow_lt_one₀ hx.1.le hx1 (by decide)
    positivity
  have hcont : ContinuousOn thm24Branch2 (Set.Ioc 0 (69 / 100)) := by
    refine ContinuousOn.div ?_ ?_ fun x hx ↦ (hden_pos x hx).ne'
    · fun_prop
    · fun_prop
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (69 / 100),
      HasDerivAt thm24Branch2
        ((5 * x ^ 2 * (1 - x) * (12 - 16 * x - x ^ 2 - x ^ 3)) /
          (5 * (1 - x) * (1 - x ^ 3)) ^ 2) x := fun x hx ↦ by
    have hN : HasDerivAt (fun s : ℝ ↦ 5 - 5 * s - s ^ 3) (-5 - 3 * x ^ 2) x := by
      have hd := (((hasDerivAt_const x (5 : ℝ)).sub ((hasDerivAt_id x).const_mul 5)).sub
        ((hasDerivAt_id x).pow 3))
      exact hd.congr_deriv (by simp only [Nat.cast_ofNat, id_eq]; ring)
    have hD_eq : (fun s : ℝ ↦ 5 * (1 - s) * (1 - s ^ 3)) =
        fun s : ℝ ↦ 5 - 5 * s - 5 * s ^ 3 + 5 * s ^ 4 := by ext s; ring
    have hD : HasDerivAt (fun s : ℝ ↦ 5 * (1 - s) * (1 - s ^ 3))
        (-5 - 15 * x ^ 2 + 20 * x ^ 3) x := by
      rw [hD_eq]
      have hd := ((((hasDerivAt_const x (5 : ℝ)).sub ((hasDerivAt_id x).const_mul 5)).sub
        (((hasDerivAt_id x).pow 3).const_mul 5)).add (((hasDerivAt_id x).pow 4).const_mul 5))
      exact hd.congr_deriv (by simp only [Nat.cast_ofNat, id_eq]; ring)
    have hq := hN.div hD (hden_pos x ⟨hx.1, hx.2.le⟩).ne'
    exact hq.congr_deriv (by congr 1; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (69 / 100)) hcont
    (fun x hx ↦ by
      rw [interior_Ioc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ioc] at hx
  rw [(hderiv x hx).deriv]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hx2_le : x ^ 2 ≤ (69 / 100) ^ 2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
  have hx3_le : x ^ 3 ≤ (69 / 100) ^ 3 := pow_le_pow_left₀ hx.1.le hx.2.le 3
  have hpoly : 0 < 12 - 16 * x - x ^ 2 - x ^ 3 := by linarith [hx.2]
  exact div_nonneg (by positivity) (sq_nonneg _)

private lemma thm24Branch2_sub_branch1 {x : ℝ} (hx1 : x < 1) (hx3 : x ^ 3 < 1) :
    thm24Branch2 x - thm24Branch1 x = (1 - x - x ^ 3) / (5 * (1 - x) * (1 - x ^ 3)) := by
  dsimp only [thm24Branch1, thm24Branch2]
  field_simp [(sub_pos.mpr hx1).ne', (sub_pos.mpr hx3).ne']; ring

private lemma thm24Branch2_le_branch1_high {x : ℝ} (hx0 : 69 / 100 ≤ x) (hx1 : x < 1) :
    thm24Branch2 x ≤ thm24Branch1 x := by
  have hx_pos : 0 < x := by linarith
  have hx3 : x ^ 3 < 1 := pow_lt_one₀ hx_pos.le hx1 (by decide)
  have hx3_ge : (69 / 100 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx0 3
  have hden : 0 < 5 * (1 - x) * (1 - x ^ 3) := by positivity
  linarith [thm24Branch2_sub_branch1 hx1 hx3,
    div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - x - x ^ 3 ≤ 0) hden.le]

private lemma thm24Max_monotoneOn :
    MonotoneOn (fun x ↦ max (thm24Branch1 x) (thm24Branch2 x)) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  dsimp only
  by_cases hy_hi : y ≤ 69 / 100
  · exact max_le_max (thm24Branch1_monotoneOn hx hy hxy)
      (thm24Branch2_monotoneOn_low ⟨hx.1, hxy.trans hy_hi⟩ ⟨hy.1, hy_hi⟩ hxy)
  · push Not at hy_hi
    rw [max_eq_left (thm24Branch2_le_branch1_high hy_hi.le hy.2)]
    by_cases hx_hi : 69 / 100 ≤ x
    · rw [max_eq_left (thm24Branch2_le_branch1_high hx_hi hx.2)]
      exact thm24Branch1_monotoneOn hx hy hxy
    · push Not at hx_hi
      let m : ℝ := 69 / 100
      have hm_Ioo : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h1 : max (thm24Branch1 x) (thm24Branch2 x) ≤ max (thm24Branch1 m) (thm24Branch2 m) :=
        max_le_max (thm24Branch1_monotoneOn hx hm_Ioo hx_hi.le)
          (thm24Branch2_monotoneOn_low ⟨hx.1, hx_hi.le⟩ ⟨by norm_num, le_rfl⟩ hx_hi.le)
      rw [max_eq_left (thm24Branch2_le_branch1_high le_rfl hm_Ioo.2)] at h1
      exact h1.trans (thm24Branch1_monotoneOn hm_Ioo hy hy_hi.le)

/-- **Counterexample to Theorem 2.4 under non-identical marginals (`main.tex` lines 221–223)**:
on `M : DependentComponentModel 2` with exponential marginals `expMeasure 1`, `expMeasure 3` and
radially symmetric convex-combination copula `C = (4/5) M + (1/5) W`:
1. `IsRadiallySymmetric M.copula` holds;
2. `M.parallelCopulaRatio` is `AntitoneOn` `{t ≥ 0 | 0 < ∏ i, cdf (M.marginal i) t}`;
3. `M.seriesSurvivalCopulaRatio` is **neither** `MonotoneOn` **nor** `AntitoneOn` on
   `{t ≥ 0 | 0 < ∏ i, survivalFun (M.marginal i) t}`. -/
theorem not_theorem_2_4_nonidentical_exp :
    let M : DependentComponentModel 2 :=
      { marginal := ![expMeasure 1, expMeasure 3]
        isProbability := fun i ↦ by
          fin_cases i <;> [exact isProbabilityMeasure_expMeasure one_pos;
            exact isProbabilityMeasure_expMeasure (by norm_num)]
        nonneg_support := fun i ↦ by fin_cases i <;> exact expMeasure_Iio_zero _
        copula := MultivariateCopula.mix ⟨1 / 5, by norm_num, by norm_num⟩
          (MultivariateCopula.frechetUpper 2)
          (MultivariateCopula.equivBivariate.symm Copula.frechetLower) }
    IsRadiallySymmetric M.copula ∧
      AntitoneOn M.parallelCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} ∧
      ¬ MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} ∧
      ¬ AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) t} := by
  intro M
  have hW_rad : (MultivariateCopula.equivBivariate.symm Copula.frechetLower).survival =
      MultivariateCopula.equivBivariate.symm Copula.frechetLower := by
    apply MultivariateCopula.equivBivariate.injective
    rw [MultivariateCopula.equivBivariate_survival, OrderIso.apply_symm_apply,
      Copula.isRadiallySymmetric_iff.mp Copula.isRadiallySymmetric_frechetLower]
  have hrad : IsRadiallySymmetric M.copula := by
    rw [isRadiallySymmetric_iff]; dsimp only [M]
    rw [MultivariateCopula.survival_mix, MultivariateCopula.survival_frechetUpper, hW_rad]
  have hexp3 : ∀ t : ℝ, Real.exp (-3 * t) = Real.exp (-t) ^ 3 := fun t ↦ by
    rw [show -3 * t = (3 : ℕ) * (-t) by norm_num, Real.exp_nat_mul]
  have hpar_eval : ∀ {t : ℝ}, 0 ≤ t → 0 < ∏ i : Fin 2, cdf (M.marginal i) t →
      Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 ∧
        M.parallelCopulaRatio t =
          max (thm24Branch1 (Real.exp (-t))) (thm24Branch2 (Real.exp (-t))) :=
    fun {t} ht hprod ↦ by
      have ht_pos : 0 < t := by
        rcases ht.eq_or_lt with rfl | hpos
        · simp only [M, Fin.prod_univ_two, Matrix.cons_val_zero,
            cdf_expMeasure_of_nonneg one_pos le_rfl, mul_zero, Real.exp_zero, sub_self,
            zero_mul] at hprod
          exact False.elim (lt_irrefl 0 hprod)
        · exact hpos
      set x := Real.exp (-t)
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
      have hx3_lt : x ^ 3 < x := by nlinarith [hx.1, hx.2, sq_nonneg x]
      have hx3_lt1 : x ^ 3 < 1 := hx3_lt.trans hx.2
      refine ⟨hx, ?_⟩
      rw [DependentComponentModel.parallelCopulaRatio_apply]
      simp only [M, MultivariateCopula.mix_apply, MultivariateCopula.frechetUpper_apply,
        MultivariateCopula.equivBivariate_symm_apply, Copula.frechetLower_apply,
        univ_inf'_fin_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        coe_cdfUnit, cdf_expMeasure_of_nonneg one_pos ht,
        cdf_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 3) ht, neg_one_mul, hexp3]
      change ((1 - (1 / 5 : ℝ)) * min (1 - x) (1 - x ^ 3) +
          (1 / 5 : ℝ) * max ((1 - x) + (1 - x ^ 3) - 1) 0) / ((1 - x) * (1 - x ^ 3)) =
        max (thm24Branch1 x) (thm24Branch2 x)
      rw [min_eq_left (by linarith : 1 - x ≤ 1 - x ^ 3)]
      have h5den_nn : 0 ≤ 5 * (1 - x) * (1 - x ^ 3) :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.le))
          (sub_nonneg.mpr hx3_lt1.le)
      rcases le_total ((1 - x) + (1 - x ^ 3) - 1) 0 with hle | hge
      · have hb2_le : thm24Branch2 x ≤ thm24Branch1 x := by
          linarith [thm24Branch2_sub_branch1 hx.2 hx3_lt1,
            div_nonpos_of_nonpos_of_nonneg (by linarith : 1 - x - x ^ 3 ≤ 0) h5den_nn]
        rw [max_eq_right hle, max_eq_left hb2_le]; dsimp only [thm24Branch1]
        field_simp [(sub_pos.mpr hx.2).ne', (sub_pos.mpr hx3_lt1).ne']; ring
      · have hb1_le : thm24Branch1 x ≤ thm24Branch2 x := by
          linarith [thm24Branch2_sub_branch1 hx.2 hx3_lt1,
            div_nonneg (by linarith : 0 ≤ 1 - x - x ^ 3) h5den_nn]
        rw [max_eq_left hge, max_eq_right hb1_le]; dsimp only [thm24Branch2]
        field_simp [(sub_pos.mpr hx.2).ne', (sub_pos.mpr hx3_lt1).ne']; ring
  have hpar_anti : AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t} := fun s hs t ht hst ↦ by
    obtain ⟨hxs, heqs⟩ := hpar_eval hs.1 hs.2
    obtain ⟨hxt, heqt⟩ := hpar_eval ht.1 ht.2
    rw [heqs, heqt]
    exact thm24Max_monotoneOn hxt hxs (Real.exp_le_exp.mpr (by linarith))
  have hser_eval : ∀ {t s : ℝ}, 0 ≤ t → Real.exp (-t) = s →
      t ∈ {u : ℝ | 0 ≤ u ∧ 0 < ∏ i : Fin 2, survivalFun (M.marginal i) u} ∧
        M.seriesSurvivalCopulaRatio t =
          ((4 / 5 : ℝ) * s ^ 3 + (1 / 5 : ℝ) * max (s + s ^ 3 - 1) 0) / s ^ 4 :=
    fun {t s} ht hts ↦ by
      have hs_pos : 0 < s := hts ▸ Real.exp_pos _
      have hs_le1 : s ≤ 1 := hts ▸ Real.exp_le_one_iff.mpr (by linarith)
      have hs3_le : s ^ 3 ≤ s := by nlinarith [hs_pos, hs_le1, sq_nonneg s]
      have hprod_eq : ∏ i : Fin 2, survivalFun (M.marginal i) t = s ^ 4 := by
        simp only [M, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          survivalFun_expMeasure_of_nonneg one_pos ht,
          survivalFun_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 3) ht,
          neg_one_mul, hexp3, hts]; ring
      refine ⟨⟨ht, hprod_eq ▸ pow_pos hs_pos 4⟩, ?_⟩
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply,
        isRadiallySymmetric_iff.mp hrad, hprod_eq]
      simp only [M, MultivariateCopula.mix_apply, MultivariateCopula.frechetUpper_apply,
        MultivariateCopula.equivBivariate_symm_apply, Copula.frechetLower_apply,
        univ_inf'_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        unitInterval.coe_symm_eq, coe_cdfUnit, ← survivalFun_def,
        survivalFun_expMeasure_of_nonneg one_pos ht,
        survivalFun_expMeasure_of_nonneg (by norm_num : (0 : ℝ) < 3) ht,
        neg_one_mul, hexp3, hts]
      rw [min_eq_right hs3_le]; ring
  obtain ⟨h0_mem, h0_val⟩ := hser_eval (t := 0) (s := 1) le_rfl (by simp)
  let t1 : ℝ := Real.log (10 / 7)
  let t2 : ℝ := Real.log (100 / 69)
  have ht1_nn : 0 ≤ t1 := Real.log_nonneg (by norm_num)
  have ht12 : t1 ≤ t2 := Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨h1_mem, h1_val⟩ := hser_eval (t := t1) (s := 7 / 10) ht1_nn
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  obtain ⟨h2_mem, h2_val⟩ := hser_eval (t := t2) (s := 69 / 100) (ht1_nn.trans ht12)
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  refine ⟨hrad, hpar_anti, fun hm ↦ ?_, fun ha ↦ ?_⟩
  · have hle := hm h1_mem h2_mem ht12; rw [h1_val, h2_val] at hle; norm_num at hle
  · have hle := ha h0_mem h1_mem ht1_nn; rw [h0_val, h1_val] at hle; norm_num at hle

end Theorem24Counterexample

/-! ### 3. Theorems 3.2 & 3.4 Counterexamples: Odd `d = 3` and Smooth Burr/Lomax Marginals -/

section Theorem32And34Counterexamples

/-- **Odd-dimension (`d = 3, α = 1`) FGM survival-sign and ratio counterexample (`main.tex` lines
242–259)**: on `M : DependentComponentModel 3` with `expMeasure 1` marginals and
`MultivariateCopula.fgm 1`:
1. `(MultivariateCopula.fgm 1).survival = MultivariateCopula.fgm (-1)` (sign flip `(-1)^3 = -1`);
2. at `t = log 2`, the true ratio `C_2(u(t)) / Ĉ_2(û(t))` equals `9 / 7`, refuting the paper's
   un-alternated displayed formula `(∏ u_i)(1 + α ∏ û_i) / ((∏ û_i)(1 + α ∏ u_i)) = 1`;
3. `¬ HazardRateLe M.seriesIndepLaw M.seriesLaw`, refuting the un-alternated odd-`d` series claim
   in Theorem 3.1(ii). -/
theorem not_theorem_3_2_fgm_odd_three :
    let hα1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hαm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let M : DependentComponentModel 3 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ by exact isProbabilityMeasure_expMeasure one_pos,
        fun _ ↦ by exact expMeasure_Iio_zero 1, MultivariateCopula.fgm 1 hα1⟩
    let t := Real.log 2
    (MultivariateCopula.fgm (d := 3) 1 hα1).survival = MultivariateCopula.fgm (-1) hαm1 ∧
      M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
          M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) = 9 / 7 ∧
      M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
          M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) ≠
        ((∏ i : Fin 3, cdf (M.marginal i) t) *
            (1 + 1 * ∏ i : Fin 3, survivalFun (M.marginal i) t)) /
          ((∏ i : Fin 3, survivalFun (M.marginal i) t) *
            (1 + 1 * ∏ i : Fin 3, cdf (M.marginal i) t)) ∧
      ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw := by
  intro hα1 hαm1 M t
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hsurv_fgm : (MultivariateCopula.fgm (d := 3) 1 hα1).survival =
      MultivariateCopula.fgm (-1) hαm1 := by
    ext u
    rw [MultivariateCopula.survival_fgm, MultivariateCopula.fgm_apply,
      MultivariateCopula.fgm_apply]; norm_num
  have ht_nn : 0 ≤ t := Real.log_nonneg (by norm_num)
  have hs_t : survivalFun (expMeasure 1) t = 1 / 2 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos ht_nn, neg_one_mul, Real.exp_neg,
      Real.exp_log two_pos]; norm_num
  have hc_t : cdf (expMeasure 1) t = 1 / 2 := by
    rw [cdf_expMeasure_of_nonneg one_pos ht_nn, neg_one_mul, Real.exp_neg,
      Real.exp_log two_pos]; norm_num
  have hratio : M.copula (fun i ↦ cdfUnit (M.marginal i) t) /
      M.copula.survival (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) = 9 / 7 := by
    dsimp only [M]; rw [hsurv_fgm, MultivariateCopula.fgm_apply, MultivariateCopula.fgm_apply]
    simp only [Finset.prod_const, Finset.card_fin, unitInterval.coe_symm_eq, coe_cdfUnit, hc_t]
    norm_num
  have hpaper_rhs :
      ((∏ i : Fin 3, cdf (M.marginal i) t) *
          (1 + 1 * ∏ i : Fin 3, survivalFun (M.marginal i) t)) /
        ((∏ i : Fin 3, survivalFun (M.marginal i) t) *
          (1 + 1 * ∏ i : Fin 3, cdf (M.marginal i) t)) = 1 := by
    simp only [M, Finset.prod_const, Finset.card_fin, hs_t, hc_t]; norm_num
  have hnot_hr : ¬ HazardRateLe M.seriesIndepLaw M.seriesLaw := fun hhr ↦ by
    have hle := (hazardRateLe_iff.mp hhr) le_rfl ht_nn
    have hI0 : survivalFun M.seriesIndepLaw 0 = 1 := by
      rw [M.survivalFun_seriesIndepLaw]; simp [M, survivalFun_expMeasure_of_nonneg one_pos le_rfl]
    have hIt : survivalFun M.seriesIndepLaw t = 1 / 8 := by
      rw [M.survivalFun_seriesIndepLaw]; simp only [M, Finset.prod_const, Finset.card_fin, hs_t]
      norm_num
    have hD0 : survivalFun M.seriesLaw 0 = 1 := by
      rw [M.survivalFun_seriesLaw]
      have h0 : cdf (expMeasure 1) 0 = 0 := by
        rw [cdf_expMeasure_of_nonneg one_pos le_rfl]; norm_num
      dsimp only [M]; rw [hsurv_fgm, MultivariateCopula.fgm_apply]
      simp [unitInterval.coe_symm_eq, coe_cdfUnit, h0]
    have hDt : survivalFun M.seriesLaw t = 7 / 64 := by
      rw [M.survivalFun_seriesLaw]; dsimp only [M]; rw [hsurv_fgm, MultivariateCopula.fgm_apply]
      simp only [Finset.prod_const, Finset.card_fin, unitInterval.coe_symm_eq, coe_cdfUnit, hc_t]
      norm_num
    rw [hI0, hIt, hD0, hDt] at hle; norm_num at hle
  exact ⟨hsurv_fgm, hratio, by rw [hratio, hpaper_rhs]; norm_num, hnot_hr⟩

/-- First smooth positive-density Burr/Lomax-type probability law on `[0, ∞)`, defined as the
pushforward `(expMeasure 1).map (fun x ↦ √(exp(max x 0) - 1))`, with exact survival function
`survivalFun errataBurrLaw1 t = (1 + t^2)⁻¹` for `t ≥ 0`. -/
def errataBurrLaw1 : Measure ℝ :=
  (expMeasure 1).map (fun x : ℝ ↦ Real.sqrt (Real.exp (max x 0) - 1))

/-- Explicit pushforward definition of `errataBurrLaw1`. -/
theorem errataBurrLaw1_def :
    errataBurrLaw1 = (expMeasure 1).map (fun x : ℝ ↦ Real.sqrt (Real.exp (max x 0) - 1)) := by
  rfl

/-- Second smooth positive-density Burr/Lomax-type probability law on `[0, ∞)`, defined as the
pushforward `(expMeasure 1).map (fun x ↦ ((exp(max x 0) - 1) / 100)^8)`, with exact survival
function `survivalFun errataBurrLaw2 t = (1 + 100 t^{1/8})⁻¹` for `t ≥ 0`. -/
def errataBurrLaw2 : Measure ℝ :=
  (expMeasure 1).map (fun x : ℝ ↦ ((Real.exp (max x 0) - 1) / 100) ^ 8)

/-- Explicit pushforward definition of `errataBurrLaw2`. -/
theorem errataBurrLaw2_def :
    errataBurrLaw2 = (expMeasure 1).map (fun x : ℝ ↦ ((Real.exp (max x 0) - 1) / 100) ^ 8) := by
  rfl

private lemma measurable_errataBurrMap1 :
    Measurable (fun x : ℝ ↦ Real.sqrt (Real.exp (max x 0) - 1)) := by fun_prop

private lemma measurable_errataBurrMap2 :
    Measurable (fun x : ℝ ↦ ((Real.exp (max x 0) - 1) / 100) ^ 8) := by fun_prop

/-- `errataBurrLaw1` is a probability measure. -/
instance instIsProbabilityMeasureErrataBurrLaw1 : IsProbabilityMeasure errataBurrLaw1 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  exact (Measure.isProbabilityMeasure_map_iff measurable_errataBurrMap1.aemeasurable).mpr
    inferInstance

/-- `errataBurrLaw2` is a probability measure. -/
instance instIsProbabilityMeasureErrataBurrLaw2 : IsProbabilityMeasure errataBurrLaw2 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  exact (Measure.isProbabilityMeasure_map_iff measurable_errataBurrMap2.aemeasurable).mpr
    inferInstance

private lemma errataBurrLaw1_Iio_zero : errataBurrLaw1 (Set.Iio 0) = 0 := by
  rw [errataBurrLaw1, Measure.map_apply measurable_errataBurrMap1 measurableSet_Iio]
  have hemp : (fun x : ℝ ↦ Real.sqrt (Real.exp (max x 0) - 1)) ⁻¹' Set.Iio 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (Real.sqrt_nonneg _).not_gt hx
  simp [hemp]

private lemma errataBurrLaw2_Iio_zero : errataBurrLaw2 (Set.Iio 0) = 0 := by
  rw [errataBurrLaw2, Measure.map_apply measurable_errataBurrMap2 measurableSet_Iio]
  have hemp : (fun x : ℝ ↦ ((Real.exp (max x 0) - 1) / 100) ^ 8) ⁻¹' Set.Iio 0 = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (Even.pow_nonneg (by decide) _).not_gt hx
  simp [hemp]

private lemma survivalFun_errataBurrLaw1 {t : ℝ} (ht : 0 ≤ t) :
    survivalFun errataBurrLaw1 t = 1 / (1 + t ^ 2) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [survivalFun_eq_measureReal_Ioi, errataBurrLaw1,
    map_measureReal_apply measurable_errataBurrMap1 measurableSet_Ioi]
  have hae : ((fun x : ℝ ↦ Real.sqrt (Real.exp (max x 0) - 1)) ⁻¹' Set.Ioi t : Set ℝ) =ᵐ[
      expMeasure 1] Set.Ioi (Real.log (1 + t ^ 2)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    simp only [Set.mem_preimage, Set.mem_Ioi, max_eq_left hx.le]
    rw [Real.lt_sqrt ht, lt_sub_iff_add_lt, add_comm, ← Real.log_lt_iff_lt_exp (by positivity)]
  have hlog_nn : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by nlinarith)
  rw [measureReal_congr hae, ← survivalFun_eq_measureReal_Ioi,
    survivalFun_expMeasure_of_nonneg one_pos hlog_nn, neg_one_mul, Real.exp_neg,
    Real.exp_log (by positivity), one_div]

private lemma survivalFun_errataBurrLaw2_pow8 {q : ℝ} (hq : 0 ≤ q) :
    survivalFun errataBurrLaw2 (q ^ 8) = 1 / (1 + 100 * q) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [survivalFun_eq_measureReal_Ioi, errataBurrLaw2,
    map_measureReal_apply measurable_errataBurrMap2 measurableSet_Ioi]
  have hae : ((fun x : ℝ ↦ ((Real.exp (max x 0) - 1) / 100) ^ 8) ⁻¹' Set.Ioi (q ^ 8) : Set ℝ) =ᵐ[
      expMeasure 1] Set.Ioi (Real.log (1 + 100 * q)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    simp only [Set.mem_preimage, Set.mem_Ioi, max_eq_left hx.le]
    have hy_nn : 0 ≤ (Real.exp x - 1) / 100 :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp hx.le)) (by norm_num)
    have hpow_iff : q ^ 8 < ((Real.exp x - 1) / 100) ^ 8 ↔ q < (Real.exp x - 1) / 100 :=
      ⟨fun h ↦ lt_of_not_ge fun hge ↦ h.not_ge (pow_le_pow_left₀ hy_nn hge 8),
        fun h ↦ pow_lt_pow_left₀ h hq (by decide)⟩
    refine hpow_iff.trans ?_
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 100), lt_sub_iff_add_lt, add_comm, mul_comm q 100,
      ← Real.log_lt_iff_lt_exp (by positivity)]
  have hlog_nn : 0 ≤ Real.log (1 + 100 * q) := Real.log_nonneg (by linarith)
  rw [measureReal_congr hae, ← survivalFun_eq_measureReal_Ioi,
    survivalFun_expMeasure_of_nonneg one_pos hlog_nn, neg_one_mul, Real.exp_neg,
    Real.exp_log (by positivity), one_div]

private lemma survivalFun_errataBurrLaw2 {t : ℝ} (ht : 0 ≤ t) :
    survivalFun errataBurrLaw2 t = 1 / (1 + 100 * t ^ (1 / 8 : ℝ)) := by
  have hq : (t ^ (1 / 8 : ℝ)) ^ 8 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht,
      show (1 / 8 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one]
  conv_lhs => rw [← hq]
  exact survivalFun_errataBurrLaw2_pow8 (Real.rpow_nonneg ht _)

/-- `errataBurrLaw1` is a genuine probability measure on `[0, ∞)` whose CDF has strictly positive
derivative `2 t / (1 + t^2)^2 > 0` at every `t > 0`. -/
theorem errataBurrLaw1_hasPosDensityOn_Ioi :
    IsProbabilityMeasure errataBurrLaw1 ∧
      errataBurrLaw1 (Set.Iio 0) = 0 ∧
      ∀ t > 0, 0 < 2 * t / (1 + t ^ 2) ^ 2 ∧
        HasDerivAt (cdf errataBurrLaw1) (2 * t / (1 + t ^ 2) ^ 2) t := by
  refine ⟨inferInstance, errataBurrLaw1_Iio_zero, fun t ht ↦ ⟨by positivity, ?_⟩⟩
  have hcdf : ∀ s ≥ 0, cdf errataBurrLaw1 s = 1 - 1 / (1 + s ^ 2) := fun s hs ↦ by
    have h := survivalFun_errataBurrLaw1 hs
    rw [survivalFun_def] at h; linarith
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - 1 / (1 + s ^ 2)) (2 * t / (1 + t ^ 2) ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
      ((hasDerivAt_id t).pow 2).const_add 1 |>.congr_deriv (by simp)
    have hq := (hasDerivAt_const t (1 : ℝ)).div h1 (by positivity)
    exact ((hasDerivAt_const t (1 : ℝ)).sub hq).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ hcdf s (Set.mem_Ioi.mp hs).le)

/-- `errataBurrLaw2` is a genuine probability measure on `[0, ∞)` whose CDF has strictly positive
derivative `(25 / 2) t^{-7/8} / (1 + 100 t^{1/8})^2 > 0` at every `t > 0`. -/
theorem errataBurrLaw2_hasPosDensityOn_Ioi :
    IsProbabilityMeasure errataBurrLaw2 ∧
      errataBurrLaw2 (Set.Iio 0) = 0 ∧
      ∀ t > 0, 0 < (25 / 2 : ℝ) * t ^ (-7 / 8 : ℝ) / (1 + 100 * t ^ (1 / 8 : ℝ)) ^ 2 ∧
        HasDerivAt (cdf errataBurrLaw2)
          ((25 / 2 : ℝ) * t ^ (-7 / 8 : ℝ) / (1 + 100 * t ^ (1 / 8 : ℝ)) ^ 2) t := by
  refine ⟨inferInstance, errataBurrLaw2_Iio_zero, fun t ht ↦ ?_⟩
  have hpos : 0 < (25 / 2 : ℝ) * t ^ (-7 / 8 : ℝ) / (1 + 100 * t ^ (1 / 8 : ℝ)) ^ 2 :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _))
      (sq_pos_of_pos (add_pos one_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _))))
  refine ⟨hpos, ?_⟩
  have hcdf : ∀ s ≥ 0, cdf errataBurrLaw2 s = 1 - 1 / (1 + 100 * s ^ (1 / 8 : ℝ)) := fun s hs ↦ by
    have h := survivalFun_errataBurrLaw2 hs
    rw [survivalFun_def] at h; linarith
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - 1 / (1 + 100 * s ^ (1 / 8 : ℝ)))
      ((25 / 2 : ℝ) * t ^ (-7 / 8 : ℝ) / (1 + 100 * t ^ (1 / 8 : ℝ)) ^ 2) t := by
    have hrp : HasDerivAt (fun s : ℝ ↦ s ^ (1 / 8 : ℝ)) ((1 / 8 : ℝ) * t ^ (-7 / 8 : ℝ)) t :=
      (Real.hasDerivAt_rpow_const (p := 1 / 8) (Or.inl ht.ne')).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + 100 * s ^ (1 / 8 : ℝ))
        ((25 / 2 : ℝ) * t ^ (-7 / 8 : ℝ)) t :=
      ((hrp.const_mul 100).const_add 1).congr_deriv (by ring)
    have hden_pos : 0 < 1 + 100 * t ^ (1 / 8 : ℝ) :=
      add_pos one_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _))
    have hq := (hasDerivAt_const t (1 : ℝ)).div hden hden_pos.ne'
    exact ((hasDerivAt_const t (1 : ℝ)).sub hq).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ hcdf s (Set.mem_Ioi.mp hs).le)

/-- **Counterexample to Theorem 3.2 for bivariate non-identical smooth marginals (`main.tex` lines
248–259)**: on `M : DependentComponentModel 2` with `M.marginal 0 = errataBurrLaw1`,
`M.marginal 1 = errataBurrLaw2`, and `M.copula = MultivariateCopula.fgm 1`:
`survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ > 78 > 68 >
survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1` at `t₁ = (9/10)^8 < 1`, hence
`¬ HazardRateLe M.seriesLaw M.parallelLaw`. -/
theorem not_theorem_3_2_fgm_nonidentical :
    let hα : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let M : DependentComponentModel 2 :=
      { marginal := ![errataBurrLaw1, errataBurrLaw2]
        isProbability := fun i ↦ by
          fin_cases i <;>
            [exact instIsProbabilityMeasureErrataBurrLaw1;
              exact instIsProbabilityMeasureErrataBurrLaw2]
        nonneg_support := fun i ↦ by
          fin_cases i <;> [exact errataBurrLaw1_Iio_zero; exact errataBurrLaw2_Iio_zero]
        copula := MultivariateCopula.fgm 1 hα }
    let t₁ : ℝ := (9 / 10 : ℝ) ^ 8
    0 < t₁ ∧ t₁ < 1 ∧
      78 < survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ ∧
      survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1 < 68 ∧
      ¬ HazardRateLe M.seriesLaw M.parallelLaw := by
  intro hα M t₁
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; norm_num
  have ht₁_lt1 : t₁ < 1 := by dsimp only [t₁]; norm_num
  have hs1_t1 : survivalFun errataBurrLaw1 t₁ = 1 / (1 + ((9 / 10 : ℝ) ^ 8) ^ 2) :=
    survivalFun_errataBurrLaw1 ht₁_pos.le
  have hc1_t1 : cdf errataBurrLaw1 t₁ = 1 - 1 / (1 + ((9 / 10 : ℝ) ^ 8) ^ 2) := by
    have h := hs1_t1; rw [survivalFun_def] at h; linarith
  have hs2_t1 : survivalFun errataBurrLaw2 t₁ = 1 / 91 := by
    rw [survivalFun_errataBurrLaw2_pow8 (by norm_num : (0 : ℝ) ≤ 9 / 10)]; norm_num
  have hc2_t1 : cdf errataBurrLaw2 t₁ = 90 / 91 := by
    have h := hs2_t1; rw [survivalFun_def] at h; linarith
  have hs1_1 : survivalFun errataBurrLaw1 1 = 1 / 2 := by
    rw [survivalFun_errataBurrLaw1 zero_le_one]; norm_num
  have hc1_1 : cdf errataBurrLaw1 1 = 1 / 2 := by
    have h := hs1_1; rw [survivalFun_def] at h; linarith
  have hs2_1 : survivalFun errataBurrLaw2 1 = 1 / 101 := by
    rw [show (1 : ℝ) = 1 ^ 8 by norm_num, survivalFun_errataBurrLaw2_pow8 zero_le_one]; norm_num
  have hc2_1 : cdf errataBurrLaw2 1 = 100 / 101 := by
    have h := hs2_1; rw [survivalFun_def] at h; linarith
  have hpar : ∀ s : ℝ, survivalFun M.parallelLaw s =
      1 - cdf errataBurrLaw1 s * cdf errataBurrLaw2 s *
        (1 + (1 - cdf errataBurrLaw1 s) * (1 - cdf errataBurrLaw2 s)) := fun s ↦ by
    rw [M.survivalFun_parallelLaw]
    simp only [M, MultivariateCopula.fgm_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, coe_cdfUnit]
    ring
  have hser : ∀ s : ℝ, survivalFun M.seriesLaw s =
      survivalFun errataBurrLaw1 s * survivalFun errataBurrLaw2 s *
        (1 + cdf errataBurrLaw1 s * cdf errataBurrLaw2 s) := fun s ↦ by
    rw [M.survivalFun_seriesLaw]
    simp only [M, MultivariateCopula.survival_fgm, MultivariateCopula.fgm_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, unitInterval.coe_symm_eq, coe_cdfUnit]
    rw [survivalFun_def, survivalFun_def]; ring
  have hgt78 : 78 < survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ := by
    rw [hpar t₁, hser t₁, hs1_t1, hc1_t1, hs2_t1, hc2_t1]; norm_num
  have hlt68 : survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1 < 68 := by
    rw [hpar 1, hser 1, hs1_1, hc1_1, hs2_1, hc2_1]; norm_num
  have hS_t1_pos : 0 < survivalFun M.seriesLaw t₁ := by
    rw [hser t₁, hs1_t1, hc1_t1, hs2_t1, hc2_t1]; norm_num
  have hS_1_pos : 0 < survivalFun M.seriesLaw 1 := by
    rw [hser 1, hs1_1, hc1_1, hs2_1, hc2_1]; norm_num
  refine ⟨ht₁_pos, ht₁_lt1, hgt78, hlt68, fun hhr ↦ ?_⟩
  have hle := (hazardRateLe_iff.mp hhr) ht₁_pos.le ht₁_lt1.le
  have hdiv : survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ ≤
      survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1 :=
    (div_le_div_iff₀ hS_t1_pos hS_1_pos).mpr (by linarith)
  linarith

/-- **Counterexample to Theorem 3.4 for bivariate non-identical smooth marginals (`main.tex` lines
284–307)**: on `M : DependentComponentModel 2` with `M.marginal 0 = errataBurrLaw1`,
`M.marginal 1 = errataBurrLaw2`, and `M.copula = equivBivariate.symm (fischerKockCopula 1 2)`:
`survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ > 81 > 79 >
survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1` at `t₁ = (9/10)^8 < 1`, hence
`¬ HazardRateLe M.seriesLaw M.parallelLaw`. -/
theorem not_theorem_3_4_fischerKock_nonidentical :
    let hα : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hr : (1 : ℝ) ≤ 2 := by norm_num
    let M : DependentComponentModel 2 :=
      { marginal := ![errataBurrLaw1, errataBurrLaw2]
        isProbability := fun i ↦ by
          fin_cases i <;>
            [exact instIsProbabilityMeasureErrataBurrLaw1;
              exact instIsProbabilityMeasureErrataBurrLaw2]
        nonneg_support := fun i ↦ by
          fin_cases i <;> [exact errataBurrLaw1_Iio_zero; exact errataBurrLaw2_Iio_zero]
        copula := MultivariateCopula.equivBivariate.symm (fischerKockCopula 1 2 hα hr) }
    let t₁ : ℝ := (9 / 10 : ℝ) ^ 8
    0 < t₁ ∧ t₁ < 1 ∧
      81 < survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ ∧
      survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1 < 79 ∧
      ¬ HazardRateLe M.seriesLaw M.parallelLaw := by
  intro hα hr M t₁
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; norm_num
  have ht₁_lt1 : t₁ < 1 := by dsimp only [t₁]; norm_num
  have hc1_t1 : cdf errataBurrLaw1 t₁ = 1 - 1 / (1 + ((9 / 10 : ℝ) ^ 8) ^ 2) := by
    have h := survivalFun_errataBurrLaw1 ht₁_pos.le
    rw [survivalFun_def] at h; linarith
  have hc2_t1 : cdf errataBurrLaw2 t₁ = 90 / 91 := by
    have h := survivalFun_errataBurrLaw2_pow8 (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [survivalFun_def] at h; norm_num at h; linarith
  have hc1_1 : cdf errataBurrLaw1 1 = 1 / 2 := by
    have h := survivalFun_errataBurrLaw1 (t := 1) zero_le_one
    rw [survivalFun_def] at h; norm_num at h; linarith
  have hc2_1 : cdf errataBurrLaw2 1 = 100 / 101 := by
    have h := survivalFun_errataBurrLaw2_pow8 (q := 1) zero_le_one
    rw [survivalFun_def] at h; norm_num at h; linarith
  have hfk_simp : ∀ u v : ℝ, fischerKockBivFun 1 2 u v =
      u * v * (1 + (1 - Real.sqrt u) * (1 - Real.sqrt v)) ^ 2 := fun u v ↦ by
    rw [fischerKockBivFun_apply, Real.rpow_two, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, one_mul]
  have hpar : ∀ s : ℝ, survivalFun M.parallelLaw s =
      1 - fischerKockBivFun 1 2 (cdf errataBurrLaw1 s) (cdf errataBurrLaw2 s) := fun s ↦ by
    rw [M.survivalFun_parallelLaw]
    simp [M, MultivariateCopula.equivBivariate_symm_apply, fischerKockCopula_apply,
      fischerKockBivFun_apply, coe_cdfUnit]
  have hser : ∀ s : ℝ, survivalFun M.seriesLaw s =
      1 - cdf errataBurrLaw1 s - cdf errataBurrLaw2 s +
        fischerKockBivFun 1 2 (cdf errataBurrLaw1 s) (cdf errataBurrLaw2 s) := fun s ↦ by
    rw [M.survivalFun_seriesLaw]
    have hsurv : M.copula.survival =
        MultivariateCopula.equivBivariate.symm (fischerKockCopula 1 2 hα hr).survival := by
      apply MultivariateCopula.equivBivariate.injective
      simp [M, MultivariateCopula.equivBivariate_survival]
    rw [hsurv, MultivariateCopula.equivBivariate_symm_apply, Copula.survival_apply]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, unitInterval.coe_symm_eq,
      unitInterval.symm_symm, fischerKockCopula_apply, coe_cdfUnit, fischerKockBivFun_apply]
    ring
  -- Tight lower bounds on square roots at t₁ give an upper bound on C(t₁)
  have hsq1_t1 : (3953 / 10000 : ℝ) ≤ Real.sqrt (cdf errataBurrLaw1 t₁) := by
    rw [Real.le_sqrt (by norm_num) (cdf_nonneg _ _), hc1_t1]; norm_num
  have hsq2_t1 : (9944 / 10000 : ℝ) ≤ Real.sqrt (cdf errataBurrLaw2 t₁) := by
    rw [Real.le_sqrt (by norm_num) (cdf_nonneg _ _), hc2_t1]; norm_num
  have hsq1_t1_le1 : Real.sqrt (cdf errataBurrLaw1 t₁) ≤ 1 :=
    Real.sqrt_le_one.mpr (cdf_le_one _ _)
  have hsq2_t1_le1 : Real.sqrt (cdf errataBurrLaw2 t₁) ≤ 1 :=
    Real.sqrt_le_one.mpr (cdf_le_one _ _)
  let B₁ : ℝ := cdf errataBurrLaw1 t₁ * cdf errataBurrLaw2 t₁ *
    (1 + (1 - 3953 / 10000) * (1 - 9944 / 10000)) ^ 2
  have hC_t1_hi : fischerKockBivFun 1 2 (cdf errataBurrLaw1 t₁) (cdf errataBurrLaw2 t₁) ≤ B₁ := by
    dsimp only [B₁]; rw [hfk_simp]
    have hprod_le : (1 - Real.sqrt (cdf errataBurrLaw1 t₁)) *
          (1 - Real.sqrt (cdf errataBurrLaw2 t₁)) ≤
        (1 - 3953 / 10000) * (1 - 9944 / 10000) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hbase_nn : 0 ≤ 1 + (1 - Real.sqrt (cdf errataBurrLaw1 t₁)) *
        (1 - Real.sqrt (cdf errataBurrLaw2 t₁)) :=
      add_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hbase_nn (by linarith) 2)
      (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))
  -- Also lower-bound C(t₁) ≥ u₁(t₁) u₂(t₁) so survivalFun M.seriesLaw t₁ > 0
  have hC_t1_lo : cdf errataBurrLaw1 t₁ * cdf errataBurrLaw2 t₁ ≤
      fischerKockBivFun 1 2 (cdf errataBurrLaw1 t₁) (cdf errataBurrLaw2 t₁) := by
    rw [hfk_simp]
    have hge1 : 1 ≤ (1 + (1 - Real.sqrt (cdf errataBurrLaw1 t₁)) *
        (1 - Real.sqrt (cdf errataBurrLaw2 t₁))) ^ 2 := by
      have hnn : 0 ≤ (1 - Real.sqrt (cdf errataBurrLaw1 t₁)) *
          (1 - Real.sqrt (cdf errataBurrLaw2 t₁)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    exact le_mul_of_one_le_right (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)) hge1
  have hS_t1_pos : 0 < survivalFun M.seriesLaw t₁ := by
    have hlo : 1 - cdf errataBurrLaw1 t₁ - cdf errataBurrLaw2 t₁ +
          cdf errataBurrLaw1 t₁ * cdf errataBurrLaw2 t₁ ≤ survivalFun M.seriesLaw t₁ := by
      rw [hser t₁]; linarith
    have hpos : 0 < 1 - cdf errataBurrLaw1 t₁ - cdf errataBurrLaw2 t₁ +
        cdf errataBurrLaw1 t₁ * cdf errataBurrLaw2 t₁ := by
      rw [hc1_t1, hc2_t1]; norm_num
    exact hpos.trans_le hlo
  have hgt81 : 81 < survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ := by
    rw [lt_div_iff₀ hS_t1_pos, hpar t₁, hser t₁]
    have hstep : 81 * (1 - cdf errataBurrLaw1 t₁ - cdf errataBurrLaw2 t₁ + B₁) < 1 - B₁ := by
      dsimp only [B₁]; rw [hc1_t1, hc2_t1]; norm_num
    linarith [hC_t1_hi, hstep]
  -- Tight upper bounds on square roots at t = 1 give a lower bound on C(1)
  have hsq1_1 : Real.sqrt (cdf errataBurrLaw1 1) ≤ 70711 / 100000 := by
    rw [Real.sqrt_le_iff, hc1_1]; norm_num
  have hsq2_1 : Real.sqrt (cdf errataBurrLaw2 1) ≤ 99504 / 100000 := by
    rw [Real.sqrt_le_iff, hc2_1]; norm_num
  let B₂ : ℝ := cdf errataBurrLaw1 1 * cdf errataBurrLaw2 1 *
    (1 + (1 - 70711 / 100000) * (1 - 99504 / 100000)) ^ 2
  have hC_1_lo : B₂ ≤ fischerKockBivFun 1 2 (cdf errataBurrLaw1 1) (cdf errataBurrLaw2 1) := by
    dsimp only [B₂]; rw [hfk_simp]
    have hprod_ge : (1 - 70711 / 100000) * (1 - 99504 / 100000) ≤
        (1 - Real.sqrt (cdf errataBurrLaw1 1)) * (1 - Real.sqrt (cdf errataBurrLaw2 1)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num)
        (by linarith [Real.sqrt_le_one.mpr (cdf_le_one errataBurrLaw1 1)])
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      (mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))
  have hS_1_pos : 0 < survivalFun M.seriesLaw 1 := by
    have hlo : 1 - cdf errataBurrLaw1 1 - cdf errataBurrLaw2 1 + B₂ ≤
        survivalFun M.seriesLaw 1 := by rw [hser 1]; linarith
    have hpos : 0 < 1 - cdf errataBurrLaw1 1 - cdf errataBurrLaw2 1 + B₂ := by
      dsimp only [B₂]; rw [hc1_1, hc2_1]; norm_num
    exact hpos.trans_le hlo
  have hlt79 : survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1 < 79 := by
    rw [div_lt_iff₀ hS_1_pos, hpar 1, hser 1]
    have hstep : 1 - B₂ < 79 * (1 - cdf errataBurrLaw1 1 - cdf errataBurrLaw2 1 + B₂) := by
      dsimp only [B₂]; rw [hc1_1, hc2_1]; norm_num
    linarith [hC_1_lo, hstep]
  refine ⟨ht₁_pos, ht₁_lt1, hgt81, hlt79, fun hhr ↦ ?_⟩
  have hle := (hazardRateLe_iff.mp hhr) ht₁_pos.le ht₁_lt1.le
  have hdiv : survivalFun M.parallelLaw t₁ / survivalFun M.seriesLaw t₁ ≤
      survivalFun M.parallelLaw 1 / survivalFun M.seriesLaw 1 :=
    (div_le_div_iff₀ hS_t1_pos hS_1_pos).mpr (by linarith)
  linarith

end Theorem32And34Counterexamples

/-! ### 4. Section 3.9 `fischerHinzmannFun` `m ≠ 1` Non-Copula & Misplaced-Theorem Refutations -/

section Section39Counterexamples

/-- **Section 3.9 `m ≠ 1` non-copula theorem (`main.tex` line 497)**: for every dimension
`d ≥ 1`, mixing weight `α ∈ (0, 1)`, and power `m > 0` with `m ≠ 1` (in particular
`d = 2, α = 1/2, m = 2` and `d = 2, α = 1/2, m = 1/2`), `fischerHinzmannFun d α m` is **not** a
`d`-copula because it violates the uniform one-dimensional marginal axiom at `1 / 2`. -/
theorem fischerHinzmannFun_not_copula_of_ne_one :
    (∀ (d : ℕ) [NeZero d] {α m : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → 0 < m → m ≠ 1 →
      ¬ IsMultivariateCopula d (fischerHinzmannFun d α m)) ∧
    ¬ IsMultivariateCopula 2 (fischerHinzmannFun 2 (1 / 2) 2) ∧
    ¬ IsMultivariateCopula 2 (fischerHinzmannFun 2 (1 / 2) (1 / 2)) := by
  have hgen : ∀ (d : ℕ) [NeZero d] {α m : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → 0 < m → m ≠ 1 →
      ¬ IsMultivariateCopula d (fischerHinzmannFun d α m) :=
    fun d _ {α m} hα hm hne hcop ↦ by
      let i₀ : Fin d := ⟨0, NeZero.pos d⟩
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      let u : Fin d → unitInterval := Function.update 1 i₀ half
      have hm_marg := (isMultivariateCopula_iff.mp hcop).2.1 i₀ half
      change fischerHinzmannFun d α m u = (1 / 2 : ℝ) at hm_marg
      have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) = 1 / 2 := by
        refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
        · exact (Finset.inf'_le (fun i ↦ (u i : ℝ)) (Finset.mem_univ i₀)).trans_eq
            (by simp [u, half])
        · rcases eq_or_ne i i₀ with rfl | hi
          · simp [u, half]
          · simp only [u, Function.update_of_ne hi, Pi.one_apply, Set.Icc.coe_one]; norm_num
      have hprod : (∏ i : Fin d, (u i : ℝ)) = 1 / 2 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (u i : ℝ)) (Finset.mem_univ i₀)]
        have herase : ∏ i ∈ Finset.univ.erase i₀, (u i : ℝ) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [herase, mul_one]; simp [u, half]
      rw [fischerHinzmannFun_apply, hinf, hprod] at hm_marg
      have h1ma : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
      have hfac : ((α * (1 / 2)) ^ m + ((1 - α) * (1 / 2)) ^ m) ^ (1 / m) =
          (1 / 2 : ℝ) * (α ^ m + (1 - α) ^ m) ^ (1 / m) := by
        rw [Real.mul_rpow hα.1.le (by norm_num), Real.mul_rpow h1ma.1.le (by norm_num),
          ← add_mul, mul_comm _ ((1 / 2 : ℝ) ^ m),
          Real.mul_rpow (by positivity)
            (add_nonneg (Real.rpow_nonneg hα.1.le m) (Real.rpow_nonneg h1ma.1.le m)),
          ← Real.rpow_mul (by norm_num), mul_one_div_cancel hm.ne', Real.rpow_one]
      rw [hfac] at hm_marg
      have hrpow_eq1 : (α ^ m + (1 - α) ^ m) ^ (1 / m) = 1 := by linarith
      have hsum_nn : 0 ≤ α ^ m + (1 - α) ^ m :=
        add_nonneg (Real.rpow_nonneg hα.1.le m) (Real.rpow_nonneg h1ma.1.le m)
      have hsum_eq1 : α ^ m + (1 - α) ^ m = 1 := by
        calc α ^ m + (1 - α) ^ m
            = ((α ^ m + (1 - α) ^ m) ^ (1 / m)) ^ m := by
                rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hm.ne', Real.rpow_one]
          _ = 1 := by rw [hrpow_eq1, Real.one_rpow]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : α < α ^ m := by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hα.1 hα.2 hlt
        have h2 : 1 - α < (1 - α) ^ m := by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt h1ma.1 h1ma.2 hlt
        linarith
      · have h1 : α ^ m < α := by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hα.1 hα.2 hgt
        have h2 : (1 - α) ^ m < 1 - α := by
          simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt h1ma.1 h1ma.2 hgt
        linarith
  exact ⟨hgen, hgen 2 ⟨by norm_num, by norm_num⟩ two_pos (by norm_num),
    hgen 2 ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)⟩

/-- **Refutation of the misplaced theorem paste in Section 3.9 (`main.tex` lines 498–502)**:
for `M : DependentComponentModel 2` with `expMeasure 1` marginals and
`fischerHinzmannOneCopula 2 (1/2)`:
1. at `t₁ = log(4/3)` where `u₁(t₁) + u₂(t₁) = 1/2 < 1`, `M.parallelCopulaRatio t₁ = 5/2` and
   `M.parallelCopulaRatio 0 = 0 < 5/2` (strictly non-constant on `u₁ + u₂ < 1`, refuting PRHR);
2. on `u₁ + u₂ > 1` (`t₂ = log 3 < log 4 = t₃`), `M.parallelCopulaRatio t₂ = 5/4 > 7/6 =
   M.parallelCopulaRatio t₃` (strictly decreasing, not `↑`), and
   `M.seriesSurvivalCopulaRatio t₂ = 2 ≠ 1` (refuting constancy on `u₁ + u₂ > 1`);
3. on `u₁ + u₂ < 1` (`0 < t₁ = log(4/3)`), `M.seriesSurvivalCopulaRatio 0 = 1 < 7/6 =
   M.seriesSurvivalCopulaRatio t₁` (strictly increasing, neither `↓` nor constant). -/
theorem not_fischerHinzmannOne_const_ratio :
    let hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let α₀ : unitInterval := ⟨1 / 2, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
    let M : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ by exact expMeasure_Iio_zero 1,
        fischerHinzmannOneCopula 2 α₀⟩
    let t₁ := Real.log (4 / 3)
    let t₂ := Real.log 3
    let t₃ := Real.log 4
    (cdf (M.marginal 0) t₁ + cdf (M.marginal 1) t₁ < 1 ∧
      M.parallelCopulaRatio t₁ = 5 / 2 ∧
      M.seriesSurvivalCopulaRatio 0 < M.seriesSurvivalCopulaRatio t₁) ∧
    (1 < cdf (M.marginal 0) t₂ + cdf (M.marginal 1) t₂ ∧
      t₂ < t₃ ∧
      M.parallelCopulaRatio t₃ < M.parallelCopulaRatio t₂ ∧
      M.seriesSurvivalCopulaRatio t₂ = 2) := by
  intro hprob α₀ M t₁ t₂ t₃
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := hprob
  have hcdf_eval : ∀ {t s : ℝ}, 0 ≤ t → Real.exp (-t) = s →
      cdf (expMeasure 1) t = 1 - s ∧ survivalFun (expMeasure 1) t = s := fun {t s} ht hs ↦
    ⟨by rw [cdf_expMeasure_of_nonneg one_pos ht, neg_one_mul, hs],
     by rw [survivalFun_expMeasure_of_nonneg one_pos ht, neg_one_mul, hs]⟩
  obtain ⟨hc0, hs0⟩ := hcdf_eval (t := 0) (s := 1) le_rfl (by simp)
  obtain ⟨hc1, hs1⟩ := hcdf_eval (t := t₁) (s := 3 / 4) (Real.log_nonneg (by norm_num))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  obtain ⟨hc2, hs2⟩ := hcdf_eval (t := t₂) (s := 1 / 3) (Real.log_nonneg (by norm_num))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  obtain ⟨hc3, hs3⟩ := hcdf_eval (t := t₃) (s := 1 / 4) (Real.log_nonneg (by norm_num))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
  have hpar_diag : ∀ {t u : ℝ}, cdf (expMeasure 1) t = u →
      M.parallelCopulaRatio t = ((1 / 2 : ℝ) * u + (1 / 2 : ℝ) * u ^ 2) / u ^ 2 :=
    fun {t u} hu ↦ by
      rw [DependentComponentModel.parallelCopulaRatio_apply]
      simp only [M, α₀, fischerHinzmannOneCopula_apply, univ_inf'_fin_two, Fin.prod_univ_two,
        coe_cdfUnit, hu, min_self]
      ring
  have hser_diag : ∀ {t s : ℝ}, survivalFun (expMeasure 1) t = s →
      M.seriesSurvivalCopulaRatio t = ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) * s ^ 2) / s ^ 2 :=
    fun {t s} hs ↦ by
      rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply]
      have hsurv : M.copula.survival = fischerHinzmannOneCopula 2 α₀ :=
        isRadiallySymmetric_iff.mp (isRadiallySymmetric_fischerHinzmannOneCopula 2 α₀)
      rw [hsurv, fischerHinzmannOneCopula_apply, univ_inf'_fin_two]
      simp only [M, α₀, Fin.prod_univ_two, unitInterval.coe_symm_eq, coe_cdfUnit,
        ← survivalFun_def, hs, min_self]
      ring
  refine ⟨⟨by simp only [M, hc1]; norm_num, ?_, ?_⟩,
    ⟨by simp only [M, hc2]; norm_num, Real.log_lt_log (by norm_num) (by norm_num), ?_, ?_⟩⟩
  · rw [hpar_diag hc1]; norm_num
  · rw [hser_diag hs0, hser_diag hs1]; norm_num
  · rw [hpar_diag hc3, hpar_diag hc2]; norm_num
  · rw [hser_diag hs2]; norm_num

end Section39Counterexamples

/-! ### 5. Section 3.7 Marshall–Olkin Positive-Exponent & Ordering Counterexamples -/

section Section37Counterexamples

/-- **Counterexample to the literal positive-exponent Marshall–Olkin formula (`main.tex` line
394)**: for any `d ≥ 1` and `α : Fin d → ℝ` with `0 < α i₀` (i.e., `marshallOlkinFun d (-α)`),
`(∏ i, u_i) * min_i u_i^{α_i}` violates the uniform one-dimensional marginal axiom at `1 / 2`. -/
theorem marshallOlkinPosExp_not_copula {d : ℕ} [NeZero d] {α : Fin d → ℝ}
    {i₀ : Fin d} (hα : 0 < α i₀) :
    ¬ IsMultivariateCopula d (marshallOlkinFun d (-α)) := by
  intro hcop
  have hunif := (isMultivariateCopula_iff.mp hcop).2.1
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := hunif i₀ half
  rw [marshallOlkinFun_apply] at hval
  have hprod :
      (∏ i : Fin d, (Function.update (1 : Fin d → unitInterval) i₀ half i : ℝ)) = 1 / 2 := by
    rw [Finset.prod_eq_single i₀
      (fun j _ hne ↦ by simp [Function.update_of_ne hne])
      (fun hi ↦ (hi (Finset.mem_univ i₀)).elim)]
    simp [half]
  have hinf_lt :
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin d ↦
        (Function.update (1 : Fin d → unitInterval) i₀ half i : ℝ) ^ (-(-α) i)) < 1 := by
    refine (Finset.inf'_le _ (Finset.mem_univ i₀)).trans_lt ?_
    simp only [Pi.neg_apply, neg_neg, Function.update_self, half]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hhalf_val : (half : ℝ) = 1 / 2 := rfl
  rw [hprod, hhalf_val] at hval
  nlinarith

/-- **Counterexample to the reversed Marshall–Olkin parallel/series directions (`main.tex` lines
460–472, 613–614)**: on i.i.d. unit exponential marginals (`expMeasure 1`) with genuine bivariate
Marshall–Olkin copula `marshallOlkinCopula (1/2) (1/2)` (and when `marshallOlkinCopula (1/2) (1/2)`
is the survival copula), `T_P^I ≤_rhr T_P^D` and `T_S^D ≤_hr T_S^I` both fail. -/
theorem not_marshallOlkin_source_directions :
    let hprob : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let hsupp : expMeasure (1 : ℝ) (Set.Iio 0) = 0 :=
      measure_mono_null (fun _ hx ↦ not_lt.mpr (le_of_lt hx))
        (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
    let C₀ : Copula := marshallOlkinCopula (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    let M_par : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
        MultivariateCopula.equivBivariate.symm C₀⟩
    let M_ser : DependentComponentModel 2 :=
      ⟨fun _ ↦ expMeasure 1, fun _ ↦ hprob, fun _ ↦ hsupp,
        (MultivariateCopula.equivBivariate.symm C₀).survival⟩
    ¬ RevHazardRateLe M_par.parallelIndepLaw M_par.parallelLaw ∧
      ¬ HazardRateLe M_ser.seriesLaw M_ser.seriesIndepLaw := by
  intro hprob hsupp C₀ M_par M_ser
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := hprob
  let t₁ : ℝ := Real.log (4 / 3)
  let t₂ : ℝ := Real.log 4
  have ht₁ : 0 ≤ t₁ := Real.log_nonneg (by norm_num)
  have ht₂ : 0 ≤ t₂ := Real.log_nonneg (by norm_num)
  have ht₁₂ : t₁ ≤ t₂ := Real.log_le_log (by norm_num) (by norm_num)
  have hs₁ : survivalFun (expMeasure 1) t₁ = 3 / 4 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos ht₁, neg_one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hs₂ : survivalFun (expMeasure 1) t₂ = 1 / 4 := by
    rw [survivalFun_expMeasure_of_nonneg one_pos ht₂, neg_one_mul, Real.exp_neg,
      Real.exp_log (by norm_num)]; norm_num
  have hc₁ : cdf (expMeasure 1) t₁ = 1 / 4 := by
    have := hs₁; rw [survivalFun_def] at this; linarith
  have hc₂ : cdf (expMeasure 1) t₂ = 3 / 4 := by
    have := hs₂; rw [survivalFun_def] at this; linarith
  have hpow14 : (1 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow34_gt : (1 / 2 : ℝ) < (3 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hpow34_lt : (3 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) < 7 / 8 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨fun hrhr ↦ ?_, fun hhr ↦ ?_⟩
  · have h := revHazardRateLe_iff.mp hrhr ht₁₂
    rw [M_par.cdf_parallelIndepLaw, M_par.cdf_parallelIndepLaw,
      M_par.cdf_parallelLaw, M_par.cdf_parallelLaw] at h
    simp only [M_par, C₀, MultivariateCopula.equivBivariate_symm_apply, marshallOlkinCopula_apply,
      Fin.prod_univ_two, coe_cdfUnit, hc₁, hc₂] at h
    rw [hpow14, mul_comm (1 / 4 : ℝ) (1 / 2), min_self,
      mul_comm (3 / 4 : ℝ) ((3 / 4 : ℝ) ^ (1 - 1 / 2)), min_self] at h
    nlinarith
  · have h := hazardRateLe_iff.mp hhr ht₁ ht₁₂
    rw [M_ser.survivalFun_seriesLaw, M_ser.survivalFun_seriesLaw,
      M_ser.survivalFun_seriesIndepLaw, M_ser.survivalFun_seriesIndepLaw] at h
    simp only [M_ser, C₀, MultivariateCopula.survival_survival,
      MultivariateCopula.equivBivariate_symm_apply, marshallOlkinCopula_apply,
      Fin.prod_univ_two, unitInterval.coe_symm_eq, coe_cdfUnit, hc₁, hc₂, hs₁, hs₂] at h
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
      hpow14, mul_comm (1 / 4 : ℝ) (1 / 2), min_self,
      mul_comm (3 / 4 : ℝ) ((3 / 4 : ℝ) ^ (1 - 1 / 2)), min_self] at h
    nlinarith

end Section37Counterexamples

/-! ### 6. Section 1 Aging Intensity (`L(t)`) Integral-Limit Erratum (`main.tex` line 58) -/

section Section1AgingIntensityErrata

/-- On `expMeasure r` (`r > 0`), `ProbabilityTheory.agingIntensity (expMeasure r) t = 1` for every
`t ≥ 0` via the finite lower-tail cumulative hazard integral `∫₀^t r(u) du = r t`. -/
theorem agingIntensity_expMeasure_eq_one {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    agingIntensity (expMeasure r) t = 1 :=
  agingIntensity_expMeasure hr ht

/-- **Counterexample to the divergent upper-tail integral in Section 1 (`main.tex` line 58)**:
for `expMeasure r` (`r > 0`), `hazardRate (expMeasure r) u = r` on `[0, ∞)`, so the printed
denominator integral `∫_t^∞ r(u) du` diverges (`¬ IntegrableOn ... (Set.Ici t) volume`) for
every `t : ℝ`, and `∫ u in t..b, r(u) du = r * (b - t)` grows unboundedly as `b → ∞`. -/
theorem not_integrableOn_hazardRate_Ici_expMeasure {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ¬ IntegrableOn (hazardRate (expMeasure r)) (Set.Ici t) volume ∧
      (0 ≤ t → ∀ M : ℝ, ∃ b ≥ t, M < ∫ u in t..b, hazardRate (expMeasure r) u) := by
  refine ⟨fun hint ↦ ?_, fun ht M ↦ ?_⟩
  · let t₀ : ℝ := max t 0
    have hint0 : IntegrableOn (hazardRate (expMeasure r)) (Set.Ici t₀) volume :=
      hint.mono_set (Set.Ici_subset_Ici.mpr (le_max_left t 0))
    have hconst : IntegrableOn (fun _ : ℝ ↦ r) (Set.Ici t₀) volume :=
      (integrableOn_congr_fun
        (fun u hu ↦ hazardRate_expMeasure hr ((le_max_right t 0).trans hu))
        measurableSet_Ici).mp hint0
    rcases (integrableOn_const_iff).mp hconst with hr0 | hvol
    · exact hr.ne' (eNorm_eq_zero.mp hr0)
    · rw [Real.volume_Ici] at hvol
      exact lt_irrefl _ hvol
  · let b : ℝ := t + (max M 0 + 1) / r
    have hpos : 0 < (max M 0 + 1) / r := div_pos (by positivity) hr
    have htb : t ≤ b := by dsimp only [b]; linarith
    have hcongr : Set.EqOn (hazardRate (expMeasure r)) (fun _ ↦ r) (Set.uIcc t b) :=
      fun u hu ↦ hazardRate_expMeasure hr (ht.trans ((Set.uIcc_of_le htb ▸ hu).1))
    refine ⟨b, htb, ?_⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have hval : (b - t) * r = max M 0 + 1 := by
      dsimp only [b]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hr.ne']
    linarith [le_max_left M 0]

end Section1AgingIntensityErrata

/-! ### 7. Section 3.10 (`C_{11}`) Errata Counterexamples (`main.tex` lines 523–528, 622–623) -/

section Section310Counterexamples

/-- **Odd-dimension `(-1)^d` reversal for `C_{11}` (Notes #12, `main.tex:527–528`)**:
on `M : DependentComponentModel 3` with `expMeasure 1` marginals and `rodriguezLallenaCopula` at
`α = 1`, `a = b = 2` (so `l_i = (b_i - 1)/(a_i + b_i - 1) = 1/3`):
1. on `{t ≥ 0 | ∀ i, 1/3 ≤ û_i(t)}`, `M.seriesSurvivalCopulaRatio` drops from `1` at `t = 0` to
   `511 / 512` at `t = log 2`, refuting the un-flipped even-`d` `MonotoneOn` claim;
2. on `{t ≥ 0 | ∀ i, û_i(t) ≤ 1/3}`, `M.seriesSurvivalCopulaRatio` rises from `1 - 64 / 19683`
   at `t = log 3` to `1 - 729 / 262144` at `t = log 4`, refuting the un-flipped even-`d`
   `AntitoneOn` claim. -/
theorem not_theorem_3_10_series_odd_sign :
    let hα : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let h2 : ∀ _ : Fin 3, (1 : ℝ) ≤ 2 := fun _ ↦ by norm_num
    let M : DependentComponentModel 3 :=
      { marginal := fun _ ↦ expMeasure 1
        isProbability := fun _ ↦ isProbabilityMeasure_expMeasure one_pos
        nonneg_support := fun _ ↦ by exact expMeasure_Iio_zero 1
        copula := rodriguezLallenaCopula 3 1 hα (fun _ ↦ 2) (fun _ ↦ 2) h2 h2 }
    let l : Fin 3 → ℝ := fun i ↦ ((2 : ℝ) - 1) / ((2 : ℝ) + 2 - 1)
    ¬ MonotoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t ∧
          ∀ i, l i ≤ survivalFun (M.marginal i) t} ∧
      ¬ AntitoneOn M.seriesSurvivalCopulaRatio
        {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t ∧
          ∀ i, survivalFun (M.marginal i) t ≤ l i} := by
  intro hα h2 M l
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hl : ∀ i, l i = 1 / 3 := fun _ ↦ by dsimp [l]; norm_num
  have hsurv_eval : ∀ {t s : ℝ}, 0 ≤ t → Real.exp (-t) = s → 0 < s →
      survivalFun (expMeasure 1) t = s ∧
        M.seriesSurvivalCopulaRatio t = 1 - (s * (1 - s) ^ 2) ^ 3 := fun {t s} ht hs hs_pos ↦ by
    have hS : survivalFun (expMeasure 1) t = s := by
      rw [survivalFun_expMeasure_of_nonneg one_pos ht, neg_one_mul, hs]
    refine ⟨hS, ?_⟩
    rw [DependentComponentModel.seriesSurvivalCopulaRatio_apply]
    change (rodriguezLallenaCopula 3 1 hα (fun _ ↦ 2) (fun _ ↦ 2) h2 h2).survival
        (fun i ↦ unitInterval.symm (cdfUnit (M.marginal i) t)) /
        ∏ i : Fin 3, survivalFun (M.marginal i) t = _
    have hmem (i : Fin 3) :
        ((unitInterval.symm (cdfUnit (M.marginal i) t) : unitInterval) : ℝ) = s := by
      rw [M.coe_symm_cdfUnit]; simpa [M] using hS
    rw [survival_rodriguezLallenaCopula]
    simp_rw [hmem]
    simp only [M, hS, Fin.prod_univ_three, Real.rpow_two]
    norm_num
    have hs3 : s * s * s ≠ 0 := by positivity
    field_simp [hs3]
    ring
  obtain ⟨hS0, hR0⟩ := hsurv_eval (t := 0) (s := 1) le_rfl (by simp) one_pos
  obtain ⟨hS2, hR2⟩ := hsurv_eval (t := Real.log 2) (s := 1 / 2) (Real.log_nonneg (by norm_num))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num)
  obtain ⟨hS3, hR3⟩ := hsurv_eval (t := Real.log 3) (s := 1 / 3) (Real.log_nonneg (by norm_num))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num)
  obtain ⟨hS4, hR4⟩ := hsurv_eval (t := Real.log 4) (s := 1 / 4) (Real.log_nonneg (by norm_num))
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num)
  refine ⟨fun hmono ↦ ?_, fun hanti ↦ ?_⟩
  · have hmem0 : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t ∧
        ∀ i, l i ≤ survivalFun (M.marginal i) t} :=
      ⟨le_rfl, by simp [M, hS0], fun i ↦ by simp [M, hS0, hl i]; norm_num⟩
    have hmem2 : Real.log 2 ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t ∧
        ∀ i, l i ≤ survivalFun (M.marginal i) t} :=
      ⟨Real.log_nonneg (by norm_num), by simp [M, hS2], fun i ↦ by simp [M, hS2, hl i]; norm_num⟩
    have hle := hmono hmem0 hmem2 (Real.log_nonneg (by norm_num))
    rw [hR0, hR2] at hle; norm_num at hle
  · have hmem3 : Real.log 3 ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t ∧
        ∀ i, survivalFun (M.marginal i) t ≤ l i} :=
      ⟨Real.log_nonneg (by norm_num), by simp [M, hS3], fun i ↦ by simp [M, hS3, hl i]⟩
    have hmem4 : Real.log 4 ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 3, survivalFun (M.marginal i) t ∧
        ∀ i, survivalFun (M.marginal i) t ≤ l i} :=
      ⟨Real.log_nonneg (by norm_num), by simp [M, hS4], fun i ↦ by simp [M, hS4, hl i]; norm_num⟩
    have hle := hanti hmem3 hmem4 (Real.log_le_log (by norm_num) (by norm_num))
    rw [hR3, hR4] at hle; norm_num at hle

/-- **Index typo `k_i = (a_1 - 1)/(a_i + b_i - 1)` counterexample for `C_{11}` (Notes #12,
`main.tex` lines 526, 528)**: with `d = 2`, `α = 1`, `a = ![2, 4]`, `b = ![2, 2]`, and `Exp(1)`
marginals, the source's misprinted threshold `k'_i = (a_0 - 1)/(a_i + b_i - 1)` gives
`k'_0 = 1/3`, `k'_1 = 1/5` (`max k' = 1/3`), yet `M.parallelCopulaRatio` strictly increases from
`6577 / 6561` (`u = 1/3`) to `257 / 256` (`u = 1/2`), refuting `AntitoneOn` above `max k'`. -/
theorem not_theorem_3_10_typo_ki :
    let hα : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let a : Fin 2 → ℝ := ![2, 4]
    let b : Fin 2 → ℝ := ![2, 2]
    let ha : ∀ i, 1 ≤ a i := fun i ↦ by fin_cases i <;> dsimp [a] <;> norm_num
    let hb : ∀ i, 1 ≤ b i := fun i ↦ by fin_cases i <;> dsimp [b] <;> norm_num
    let M : DependentComponentModel 2 :=
      { marginal := fun _ ↦ expMeasure 1
        isProbability := fun _ ↦ isProbabilityMeasure_expMeasure one_pos
        nonneg_support := fun _ ↦ by exact expMeasure_Iio_zero 1
        copula := rodriguezLallenaCopula 2 1 hα a b ha hb }
    let kTypo : Fin 2 → ℝ := fun i ↦ (a 0 - 1) / (a i + b i - 1)
    ¬ AntitoneOn M.parallelCopulaRatio
      {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t ∧
        ∀ i, kTypo i ≤ cdf (M.marginal i) t} := by
  intro hα a b ha hb M kTypo hanti
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hk0 : kTypo 0 = 1 / 3 := by dsimp [kTypo, a, b]; norm_num
  have hk1 : kTypo 1 = 1 / 5 := by dsimp [kTypo, a, b]; norm_num
  have hpar_eval : ∀ {t u : ℝ}, 0 ≤ t → Real.exp (-t) = 1 - u → 0 < u →
      cdf (expMeasure 1) t = u ∧
        M.parallelCopulaRatio t = 1 + (u * (1 - u) ^ 2) * (u ^ 3 * (1 - u) ^ 2) :=
    fun {t u} ht hsu hu ↦ by
      have hC : cdf (expMeasure 1) t = u := by
        rw [cdf_expMeasure_of_nonneg one_pos ht, neg_one_mul, hsu]; ring
      refine ⟨hC, ?_⟩
      rw [DependentComponentModel.parallelCopulaRatio_apply]
      change rodriguezLallenaCopula 2 1 hα a b ha hb (fun i ↦ cdfUnit (M.marginal i) t) /
          ∏ i : Fin 2, cdf (M.marginal i) t = _
      rw [rodriguezLallenaCopula_apply]
      simp only [M, coe_cdfUnit, hC, Fin.prod_univ_two, a, b, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.rpow_two, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      have hu2 : u * u ≠ 0 := (mul_pos hu hu).ne'
      field_simp [hu2]
  let t₁ : ℝ := Real.log (3 / 2)
  let t₂ : ℝ := Real.log 2
  have ht₁ : 0 ≤ t₁ := Real.log_nonneg (by norm_num)
  have ht₁₂ : t₁ ≤ t₂ := Real.log_le_log (by norm_num) (by norm_num)
  obtain ⟨hC1, hR1⟩ := hpar_eval (t := t₁) (u := 1 / 3) ht₁
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num)
  obtain ⟨hC2, hR2⟩ := hpar_eval (t := t₂) (u := 1 / 2) (ht₁.trans ht₁₂)
    (by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num) (by norm_num)
  have hmem1 : t₁ ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t ∧
      ∀ i, kTypo i ≤ cdf (M.marginal i) t} := by
    refine ⟨ht₁, by simp [M, hC1], fun i ↦ ?_⟩
    fin_cases i <;> [simp [M, hC1, hk0]; (simp [M, hC1, hk1]; norm_num)]
  have hmem2 : t₂ ∈ {t : ℝ | 0 ≤ t ∧ 0 < ∏ i : Fin 2, cdf (M.marginal i) t ∧
      ∀ i, kTypo i ≤ cdf (M.marginal i) t} := by
    refine ⟨ht₁.trans ht₁₂, by simp [M, hC2], fun i ↦ ?_⟩
    fin_cases i <;> [ (simp [M, hC2, hk0]; norm_num); (simp [M, hC2, hk1]; norm_num) ]
  have hle := hanti hmem1 hmem2 ht₁₂
  rw [hR1, hR2] at hle
  norm_num at hle

/-- **Literal `C_{11}(u(t)) / Ĉ_1(û(t))` counterexample (Notes #12, `main.tex:523`)**:
for `M : DependentComponentModel 2` with `expMeasure 1` marginals and `rodriguezLallenaCopula` at
`α = 1`, `a = b = 2`, the literal ratio `C_{11}(u(t)) / ∏ û_i(t)` printed in Theorem 3.13
(Section 3.10) is nondecreasing (`MonotoneOn`) on `[0, ∞)` and strictly increases from `0` at
`t = 0` to `17 / 16` at `t = log 2`, refuting non-monotonicity. -/
theorem rodriguezLallena_dist_div_prod_survival_monotoneOn :
    let hα : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let h2 : ∀ _ : Fin 2, (1 : ℝ) ≤ 2 := fun _ ↦ by norm_num
    let M : DependentComponentModel 2 :=
      { marginal := fun _ ↦ expMeasure 1
        isProbability := fun _ ↦ isProbabilityMeasure_expMeasure one_pos
        nonneg_support := fun _ ↦ by exact expMeasure_Iio_zero 1
        copula := rodriguezLallenaCopula 2 1 hα (fun _ ↦ 2) (fun _ ↦ 2) h2 h2 }
    let Q : ℝ → ℝ := fun t ↦
      M.copula (fun i ↦ cdfUnit (M.marginal i) t) / ∏ i : Fin 2, survivalFun (M.marginal i) t
    MonotoneOn Q (Set.Ici 0) ∧ Q 0 < Q (Real.log 2) := by
  intro hα h2 M Q
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let g : ℝ → ℝ := fun s ↦ ((1 - s) ^ 2 + (1 - s) ^ 4 * s ^ 4) / s ^ 2
  have hderiv : ∀ s ∈ interior (Set.Ioc (0 : ℝ) 1),
      HasDerivAt g (2 * (s - 1) * (s ^ 5 * (3 * (s - 7 / 6) ^ 2 + 11 / 12) + (1 - s ^ 4)) /
        s ^ 3) s := fun s hs ↦ by
    rw [interior_Ioc] at hs
    have hnum : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2 + (1 - x) ^ 4 * x ^ 4)
        (-2 * (1 - s) - 4 * (1 - s) ^ 3 * s ^ 4 + 4 * (1 - s) ^ 4 * s ^ 3) s := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - s)) s :=
        ((hasDerivAt_pow 2 (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)).congr_deriv
          (by norm_num)
      have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 4) (-4 * (1 - s) ^ 3) s :=
        ((hasDerivAt_pow 4 (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)).congr_deriv
          (by norm_num)
      have hd3 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * s ^ 3) s := by
        simpa using hasDerivAt_pow 4 s
      exact (hd1.add (hd2.mul hd3)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    refine (hnum.div hden (pow_ne_zero 2 hs.1.ne')).congr_deriv ?_
    field_simp [hs.1.ne']
    ring
  have hg_anti : AntitoneOn g (Set.Ioc 0 1) := by
    have hcont : ContinuousOn g (Set.Ioc 0 1) :=
      ContinuousOn.div
        (((continuousOn_const.sub continuousOn_id).pow 2).add
          (((continuousOn_const.sub continuousOn_id).pow 4).mul (continuousOn_id.pow 4)))
        (continuousOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 hs.1.ne'
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hcont
      (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hderiv s hs).deriv]
    rw [interior_Ioc] at hs
    have hpoly : 0 ≤ s ^ 5 * (3 * (s - 7 / 6) ^ 2 + 11 / 12) + (1 - s ^ 4) := by
      have h1 : 0 ≤ s ^ 5 := pow_nonneg hs.1.le 5
      have h2 : 0 ≤ 3 * (s - 7 / 6) ^ 2 + 11 / 12 := by positivity
      have h3 : 0 ≤ 1 - s ^ 4 := sub_nonneg.mpr (pow_le_one₀ hs.1.le hs.2.le)
      positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hpoly) (pow_nonneg hs.1.le 3)
  have hQ_eq : ∀ {t : ℝ}, 0 ≤ t → Q t = g (Real.exp (-t)) := fun {t} ht ↦ by
    have hS : survivalFun (expMeasure 1) t = Real.exp (-t) := by
      rw [survivalFun_expMeasure_of_nonneg one_pos ht, neg_one_mul]
    have hC : cdf (expMeasure 1) t = 1 - Real.exp (-t) := by rw [← hS, survivalFun_def]; ring
    dsimp only [Q, g]
    change rodriguezLallenaCopula 2 1 hα (fun _ ↦ 2) (fun _ ↦ 2) h2 h2
        (fun i ↦ cdfUnit (M.marginal i) t) /
        ∏ i : Fin 2, survivalFun (M.marginal i) t = _
    rw [rodriguezLallenaCopula_apply]
    simp only [M, coe_cdfUnit, hC, hS, Fin.prod_univ_two, Real.rpow_two]
    ring
  refine ⟨fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_, ?_⟩
  · have ht₁' : 0 ≤ t₁ := Set.mem_Ici.mp ht₁
    have ht₂' : 0 ≤ t₂ := Set.mem_Ici.mp ht₂
    rw [hQ_eq ht₁', hQ_eq ht₂']
    refine hg_anti ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₂')⟩
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht₁')⟩
      (Real.exp_le_exp.mpr (by linarith))
  · rw [hQ_eq le_rfl, hQ_eq (Real.log_nonneg (by norm_num))]
    simp only [g, neg_zero, Real.exp_zero, Real.exp_neg, Real.exp_log two_pos]
    norm_num

end Section310Counterexamples

end Papers.arxiv_2503_21286
