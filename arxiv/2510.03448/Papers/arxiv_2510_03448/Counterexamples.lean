module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, "Cooling Under Convexity: An Inventory Control Perspective
on Industrial Refrigeration", arXiv:2510.03448 (v1), https://arxiv.org/abs/2510.03448.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_03448.Stochastic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Counterexamples and Non-Vacuity Witnesses (`arXiv:2510.03448v1`)

Concrete intended-domain witnesses and compiling counterexamples to the compiled-source
discrepancies recorded in `Papers/arxiv_2510_03448/README.md`.

## Main declarations

- **Canonical quadratic cost witness (`G(x) = x²`)**:
  - `Papers.arxiv_2510_03448.sqCost_isConvexOrderCost`: verifies Assumption 1
    (`IsConvexOrderCost`).
  - `Papers.arxiv_2510_03448.sqCost_contDiffOn`,
    `Papers.arxiv_2510_03448.sqCost_iteratedDeriv_two`: verifies `G ∈ C²((0, ∞))` and
    `G''(x) = 2` everywhere on `(0, ∞)`.
- **Counterexample (Algorithm 2 vs `LoadShift(μ, Δ, 0)` spread mismatch in Theorem 3)**:
  - `Papers.arxiv_2510_03448.thm3MismatchDemand`: genuine `N = 2` demand model (`μ = (2, 4)`,
    `Δ = 0`, `μ_k - Δ ≥ 2 > 0`).
  - `Papers.arxiv_2510_03448.thm3MismatchOptimalPolicy`,
    `Papers.arxiv_2510_03448.thm3MismatchOptimalPolicy_isOptimal`: optimal policy achieving `18`.
  - `Papers.arxiv_2510_03448.lshPolicy_refutes_theorem3_with_loadShiftSpread`,
    `Papers.arxiv_2510_03448.theorem3_as_stated_false`,
    `Papers.arxiv_2510_03448.theorem3_as_stated_false_of_isOptimal`: proves that for
    `G(x) = x²` (`L = 2`), Algorithm 2 (`lshPolicy`) achieves cost `2² + 4² = 20`, giving
    `J_{π^h}(0) - J_{π*}(0) = 2 > 0 = (L / 2) * (S_u + σ₀²)`, refuting the literal Theorem 3
    bound when `π^h` denotes Algorithm 2.
- **Counterexample (Appendix C intermediate inequality, `acc_draft.tex`, line 733)**:
  - `Papers.arxiv_2510_03448.appCDemand`, `Papers.arxiv_2510_03448.appCOptimalPolicy`,
    `Papers.arxiv_2510_03448.appCOptimalPolicy_isOptimal`,
    `Papers.arxiv_2510_03448.appC_refutes_intermediate_lower_bound`: proves that on `N = 2`,
    `μ = (3, 10)`, `Δ = 2`, `w₀ = 3` deterministic, `w₁ ∈ {8, 12}` uniform, `G(x) = x²`,
    the optimal policy achieves `J*(0) = 225 / 2 < 229 / 2 = 2 · 𝔼[((μ₀ + Δ + w₁) / 2)²]`,
    refuting the intermediate inequality while `feasiblePolicy_expectedCost_ge` establishes the
    target lower bound `J*(0) ≥ 2 · G(M) = 169 / 2`.
- **Intended-domain non-vacuity witnesses for Theorems 1, 2, and repaired Theorem 3**:
  - `Papers.arxiv_2510_03448.thm1_nontrivial_witness`: `N = 2`, `μ = (2, 4)`, `G(x) = x²`:
    `LoadShift(μ, 0, 0) = (3, 3)` achieves strictly lower cost `18 < 20` than `(2, 4)`.
  - `Papers.arxiv_2510_03448.thm2WitnessDemand`,
    `Papers.arxiv_2510_03448.thm2WitnessOptimalPolicy`,
    `Papers.arxiv_2510_03448.thm2WitnessOptimalPolicy_isOptimal`,
    `Papers.arxiv_2510_03448.thm2_nontrivial_witness`,
    `Papers.arxiv_2510_03448.thm3_repaired_nontrivial_witness`: unconditional witnesses on a
    genuine `N = 2` stochastic system with `μ = (2, 6)`, `Δ = 1`, `w₀ ∈ {1, 3}` uniform
    (`σ₀² = 1`), `w₁ = 6` constant (`G(x) = x²`, `l = L = 2`), explicitly constructing an optimal
    policy achieving `83 / 2` and verifying both the Theorem 2 lower bound `9 / 2 ≤ 46 - 83 / 2`
    and the repaired Theorem 3 upper bound `83 / 2 - 83 / 2 ≤ 1`.

## Source correspondence

- `acc_draft.tex`:
  - Section V-C, Algorithm 2 and Theorem 3:
    `lshPolicy_refutes_theorem3_with_loadShiftSpread`, `theorem3_as_stated_false`,
    `theorem3_as_stated_false_of_isOptimal`.
  - Appendix C (`\label{sec:ub_heuristic_proof}`, lines 728–733):
    `appC_refutes_intermediate_lower_bound`.
  - Section IV-B, Theorem 1, Section V-B, Theorem 2, and repaired Theorem 3:
    `thm1_nontrivial_witness`,
    `thm2_nontrivial_witness`, `thm3_repaired_nontrivial_witness`.

## Formalization notes

Provides the compiling counterexamples accompanying `Papers/arxiv_2510_03448/README.md`
(`## Refuted Key Results` and `## Formalization Notes`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_03448

/-! ### 1. Canonical Quadratic Ordering Cost `G(x) = x²` -/

/-- The canonical quadratic ordering cost `G(x) = x²` is strictly convex and monotone on `[0, ∞)`
with `G 0 = 0`. -/
theorem sqCost_isConvexOrderCost : IsConvexOrderCost (fun x : ℝ ↦ x ^ 2) where
  strictConvexOn := by
    refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hident : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc
        a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    have hpos : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    simp only [smul_eq_mul]
    linarith
  monotoneOn _ hx _ _ hxy := pow_le_pow_left₀ hx hxy 2
  map_zero := by norm_num

/-- `x ↦ x²` is `C²` on `(0, ∞)`. -/
theorem sqCost_contDiffOn : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2) (Ioi (0 : ℝ)) :=
  (contDiff_id.pow 2).contDiffOn

/-- The second derivative of `x ↦ x²` is identically `2`. -/
theorem sqCost_iteratedDeriv_two (z : ℝ) : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) z = 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    funext x
    have h := (hasDerivAt_pow 2 x).deriv
    rw [h]
    ring
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
  exact h2.deriv

/-! ### 2. Helpers for Explicit `Fin 2` Evaluations -/

/-- Uniform probability measure on `Bool` (`1/2` weight on `false` and `true`). -/
def boolUnifMeasure : Measure Bool :=
  ((1 / 2 : ENNReal) • Measure.dirac false) + ((1 / 2 : ENNReal) • Measure.dirac true)

/-- The uniform measure on `Bool` is a probability measure. -/
instance instIsProbabilityMeasureBoolUnifMeasure : IsProbabilityMeasure boolUnifMeasure := by
  constructor
  rw [boolUnifMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul]
  exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

private lemma integral_boolUnifMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂boolUnifMeasure = (f false + f true) / 2 := by
  have hfin1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := by
    constructor
    rw [FunLike.coe_smul, Pi.smul_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  have hfin2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := by
    constructor
    rw [FunLike.coe_smul, Pi.smul_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)
  rw [boolUnifMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ENNReal).toReal = (1 / 2 : ℝ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [hhalf, smul_eq_mul, smul_eq_mul]
  ring

private lemma loadShift_fin2_eq {w : Fin 2 → ℝ} (hw : w 0 < w 1) :
    loadShift w 0 0 = fun _ : Fin 2 ↦ (w 0 + w 1) / 2 := by
  have h02 : (0 : ℕ) < 2 := by norm_num
  have hv : validEnds 2 0 = {1, 2} := by
    rw [validEnds_def]
    decide
  have havg1 : blockAvg w 0 0 1 = w 0 := by
    rw [blockAvg_def, rangeSum_def, sub_zero]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ i.val ∧ i.val < 1) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.sum_singleton]
    norm_num
  have havg2 : blockAvg w 0 0 2 = (w 0 + w 1) / 2 := by
    rw [blockAvg_def, rangeSum_def, sub_zero]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ 0 ≤ i.val ∧ i.val < 2) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hf, Finset.sum_pair (by decide)]
    norm_num
  have hmax : maxBlockAvg w 0 0 h02 = (w 0 + w 1) / 2 := by
    rw [maxBlockAvg_def]
    have himg : (validEnds 2 0).image (blockAvg w 0 0) = {w 0, (w 0 + w 1) / 2} := by
      rw [hv, Finset.image_insert, Finset.image_singleton, havg1, havg2]
    have hmax' : ((validEnds 2 0).image (blockAvg w 0 0)).max' ((validEnds_nonempty h02).image _) =
        ({w 0, (w 0 + w 1) / 2} : Finset ℝ).max' (by simp) := by
      congr 1
    rw [hmax']
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> linarith
    · exact Finset.le_max' _ _ (by simp)
  have hbest : bestEnd w 0 0 h02 = 2 := by
    apply le_antisymm (bestEnd_le w 0 h02)
    exact le_bestEnd_of_eq_maxBlockAvg w 0 h02 (by rw [hv]; simp) (by rw [havg2, hmax])
  ext i
  rw [loadShift_def, shiftDemand_zero_delta,
    loadShiftFrom_eq_on_first_batch w h02 (Nat.zero_le _) (by rw [hbest]; exact i.isLt),
    hbest, havg2]

/-! ### 3. Counterexample: Heuristic Spread Mismatch in `lshPolicy` -/

/-- Genuine `N = 2` deterministic demand model (`μ = (2, 4)`, `Δ = 0`) with `μ_k - Δ ≥ 2 > 0`. -/
def thm3MismatchDemand : DemandModel 2 Unit (Measure.dirac ()) where
  demand k _ := if k.val = 0 then 2 else 4
  mean k := if k.val = 0 then 2 else 4
  delta := 0
  measurable_demand _ := measurable_const
  delta_nonneg := le_rfl
  mean_sub_delta_pos k := by fin_cases k <;> norm_num
  integral_demand k := by simp
  demand_mem_Icc k _ := by fin_cases k <;> norm_num

/-- Policy matching the deterministic optimum `(3, 3)` on `thm3MismatchDemand`. -/
def thm3MismatchOptimalPolicy : Policy 2 where
  act _ _ := 3
  measurable_act _ := measurable_const
  nonneg_of_nonneg _ _ _ := by norm_num

/-- `thm3MismatchOptimalPolicy` is optimal on `thm3MismatchDemand` for `G(x) = x²`, achieving
expected cost `18`. -/
theorem thm3MismatchOptimalPolicy_isOptimal :
    thm3MismatchOptimalPolicy.IsOptimal (fun x ↦ x ^ 2) thm3MismatchDemand 0 := by
  rw [Policy.isOptimal_iff]
  refine ⟨?_, fun k ↦ Integrable.of_finite, fun π hfeas _ ↦ ?_⟩
  · rw [Policy.isFeasible_iff]
    intro w hw m
    have hw0 := ((thm3MismatchDemand.mem_supportBox_iff w).mp hw 0).2
    have hw1 := ((thm3MismatchDemand.mem_supportBox_iff w).mp hw 1).2
    simp only [thm3MismatchDemand] at hw0 hw1
    norm_num at hw0 hw1
    have hst0 : thm3MismatchOptimalPolicy.state 0 w (0 : Fin 2).castSucc = 0 :=
      Policy.state_zero _ _ _
    have hst1 : thm3MismatchOptimalPolicy.state 0 w (0 : Fin 2).succ = 3 - w 0 := by
      rw [Policy.state_succ, hst0, thm3MismatchOptimalPolicy]; norm_num
    have hst2 : thm3MismatchOptimalPolicy.state 0 w (1 : Fin 2).succ = 6 - w 0 - w 1 := by
      have hcast : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [Policy.state_succ, hcast, hst1, thm3MismatchOptimalPolicy]
      dsimp only; ring
    fin_cases m
    · exact le_of_eq hst0.symm
    · change 0 ≤ thm3MismatchOptimalPolicy.state 0 w (0 : Fin 2).succ
      rw [hst1]; linarith
    · change 0 ≤ thm3MismatchOptimalPolicy.state 0 w (1 : Fin 2).succ
      rw [hst2]; linarith
  · have hopt_cost : thm3MismatchOptimalPolicy.expectedCost (fun x ↦ x ^ 2)
        thm3MismatchDemand 0 = 18 := by
      rw [Policy.expectedCost_def, Fin.sum_univ_two]
      have h0 : ∀ ω : Unit, (thm3MismatchOptimalPolicy.order 0
          (fun j ↦ thm3MismatchDemand.demand j ω) 0) ^ 2 = 9 := fun _ ↦ by
        rw [Policy.order_apply, thm3MismatchOptimalPolicy]; norm_num
      have h1 : ∀ ω : Unit, (thm3MismatchOptimalPolicy.order 0
          (fun j ↦ thm3MismatchDemand.demand j ω) 1) ^ 2 = 9 := fun _ ↦ by
        rw [Policy.order_apply, thm3MismatchOptimalPolicy]; norm_num
      simp_rw [h0, h1, integral_const, probReal_univ, one_smul]
      norm_num
    have hpi_cost : 18 ≤ π.expectedCost (fun x ↦ x ^ 2) thm3MismatchDemand 0 := by
      rw [Policy.expectedCost_def, Fin.sum_univ_two]
      have hpt : ∀ ω : Unit,
          18 ≤ (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ω) 0) ^ 2 +
            (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ω) 1) ^ 2 := fun ω ↦ by
        have hw := thm3MismatchDemand.samplePath_mem_supportBox ω
        have hsum := hfeas.sum_order_ge_sum_demand hw
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
        have hd0 : thm3MismatchDemand.demand 0 ω = 2 := by simp [thm3MismatchDemand]
        have hd1 : thm3MismatchDemand.demand 1 ω = 4 := by simp [thm3MismatchDemand]
        rw [hd0, hd1] at hsum
        nlinarith [sq_nonneg (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ω) 0 - 3),
          sq_nonneg (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ω) 1 - 3)]
      have h0 : (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ()) 0) ^ 2 =
          ∫ ω, (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ω) 0) ^ 2 ∂Measure.dirac () := by
        simp
      have h1 : (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ()) 1) ^ 2 =
          ∫ ω, (π.order 0 (fun j ↦ thm3MismatchDemand.demand j ω) 1) ^ 2 ∂Measure.dirac () := by
        simp
      rw [← h0, ← h1]
      exact hpt ()
    linarith

/-- On `thm3MismatchDemand` (`N = 2`, `μ = (2, 4)`, `Δ = 0`, `G(x) = x²`, `L = 2`),
`loadShift μ Δ 0 = (3, 3)` gives `loadShiftSpread = 0` and `sumVarInit = 0`, while `lshPolicy`
outputs `(2, 4)` with expected cost `20` and `optimalExpectedCost = 18`, giving
`20 - 18 = 2 > 0 = (L / 2) * (loadShiftSpread + sumVarInit)`. -/
theorem lshPolicy_refutes_theorem3_with_loadShiftSpread :
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    let D := thm3MismatchDemand
    IsConvexOrderCost G ∧
      ContDiffOn ℝ 2 G (Ioi (0 : ℝ)) ∧
      (∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ 2) ∧
      loadShiftSpread D.mean D.delta = 0 ∧
      D.sumVarInit = 0 ∧
      (lshPolicy D.mean D.delta).expectedCost G D 0 -
          optimalExpectedCost G D 0 = 2 ∧
      (2 : ℝ) / 2 * (loadShiftSpread D.mean D.delta + D.sumVarInit) <
        (lshPolicy D.mean D.delta).expectedCost G D 0 -
          optimalExpectedCost G D 0 := by
  have hLS : loadShift thm3MismatchDemand.mean thm3MismatchDemand.delta 0 = fun _ ↦ 3 := by
    have hmean : thm3MismatchDemand.mean 0 < thm3MismatchDemand.mean 1 := by
      simp [thm3MismatchDemand]
      norm_num
    rw [show thm3MismatchDemand.delta = 0 from rfl, loadShift_fin2_eq hmean]
    ext k; simp [thm3MismatchDemand]; norm_num
  have hM : avgDemand thm3MismatchDemand.mean thm3MismatchDemand.delta = 3 := by
    rw [avgDemand_def, Fin.sum_univ_two]
    simp [thm3MismatchDemand]; norm_num
  have hSu : loadShiftSpread thm3MismatchDemand.mean thm3MismatchDemand.delta = 0 := by
    rw [loadShiftSpread_def, hLS, hM, Fin.sum_univ_two]
    norm_num
  have hvar : thm3MismatchDemand.sumVarInit = 0 := by
    rw [DemandModel.sumVarInit_def]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ k.val + 1 < 2) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton, thm3MismatchDemand.var_eq_integral_sq_sub_mean]
    simp [thm3MismatchDemand]
  have hLSH : (lshPolicy thm3MismatchDemand.mean thm3MismatchDemand.delta).expectedCost
      (fun x ↦ x ^ 2) thm3MismatchDemand 0 = 20 := by
    have h1 : (0 : ℕ) < 2 := by norm_num
    rw [lshPolicy_expectedCost_eq h1]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ 0 < k.val) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton]
    have hb0 : thm3MismatchDemand.mean ⟨0, h1⟩ + thm3MismatchDemand.delta = 2 := by
      simp [thm3MismatchDemand]
    have hb1 : lshBatch thm3MismatchDemand.mean thm3MismatchDemand.delta 1 = 4 := by
      simp only [lshBatch_def]
      have hne : (1 : Fin 2).val ≠ 0 := by decide
      simp only [hne, ↓reduceDIte]
      have hsum1 := loadShift_sum_eq
        (fun j : Fin 1 ↦ thm3MismatchDemand.mean ⟨j.val + 1, by omega⟩)
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hsum1
      simpa [thm3MismatchDemand] using hsum1
    rw [hb0, hb1]
    simp [thm3MismatchDemand]
    norm_num
  have hopt_eq : optimalExpectedCost (fun x ↦ x ^ 2) thm3MismatchDemand 0 =
      thm3MismatchOptimalPolicy.expectedCost (fun x ↦ x ^ 2) thm3MismatchDemand 0 :=
    (thm3MismatchOptimalPolicy_isOptimal.expectedCost_eq sqCost_isConvexOrderCost).symm
  have hopt : thm3MismatchOptimalPolicy.expectedCost
      (fun x ↦ x ^ 2) thm3MismatchDemand 0 = 18 := by
    rw [Policy.expectedCost_def, Fin.sum_univ_two]
    have h0 : ∀ ω : Unit, (thm3MismatchOptimalPolicy.order 0
        (fun j ↦ thm3MismatchDemand.demand j ω) 0) ^ 2 = 9 := fun _ ↦ by
      rw [Policy.order_apply, thm3MismatchOptimalPolicy]; norm_num
    have h1 : ∀ ω : Unit, (thm3MismatchOptimalPolicy.order 0
        (fun j ↦ thm3MismatchDemand.demand j ω) 1) ^ 2 = 9 := fun _ ↦ by
      rw [Policy.order_apply, thm3MismatchOptimalPolicy]; norm_num
    simp_rw [h0, h1, integral_const, probReal_univ, one_smul]
    norm_num
  dsimp only
  rw [hopt_eq, hopt, hLSH]
  exact ⟨sqCost_isConvexOrderCost, sqCost_contDiffOn,
    fun z _ ↦ (sqCost_iteratedDeriv_two z).le, hSu, hvar, by norm_num, by linarith⟩

/-- Literal refutation of Theorem 3 paired with Algorithm 2
(`lshPolicy`) and the full-horizon spread `loadShiftSpread`: under all standing and theorem
hypotheses (`IsConvexOrderCost G`, `G ∈ C²((0, ∞))`, `G'' ≤ L`, and `DemandModel N Ω P`), the
claimed inequality `J_{π^h}(0) - J*(0) ≤ (L / 2) * (S_u + ∑ σ_k²)` is false. -/
theorem theorem3_as_stated_false :
    ¬ (∀ (N : ℕ), 0 < N →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (G : ℝ → ℝ) (L : ℝ),
          IsConvexOrderCost G → ContDiffOn ℝ 2 G (Ioi (0 : ℝ)) →
          (∀ z ∈ Ioi (0 : ℝ), iteratedDeriv 2 G z ≤ L) →
          ∀ (D : DemandModel N Ω P),
            (lshPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
              (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit)) := by
  intro h
  obtain ⟨hG, hC2, hL, _, _, _, hlt⟩ := lshPolicy_refutes_theorem3_with_loadShiftSpread
  have hle := h 2 (by norm_num) Unit (Measure.dirac ()) (fun x : ℝ ↦ x ^ 2) 2
    hG hC2 hL thm3MismatchDemand
  linarith

/-- Strong form of `theorem3_as_stated_false`: even when `1 < N`, `G` is globally `C²` on `ℝ`
with `0 < l ≤ G''(z) ≤ L` everywhere, and an explicit optimal policy `πstar.IsOptimal G D 0`
is given, literal Theorem 3 paired with Algorithm 2 (`lshPolicy`)
and `loadShiftSpread` is false. -/
theorem theorem3_as_stated_false_of_isOptimal :
    ¬ (∀ (N : ℕ), 1 < N →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (G : ℝ → ℝ) (l L : ℝ),
          0 < l →
          IsConvexOrderCost G → ContDiff ℝ 2 G →
          (∀ z : ℝ, l ≤ iteratedDeriv 2 G z ∧ iteratedDeriv 2 G z ≤ L) →
          ∀ (D : DemandModel N Ω P) (πstar : Policy N),
            πstar.IsOptimal G D 0 →
            (lshPolicy D.mean D.delta).expectedCost G D 0 - πstar.expectedCost G D 0 ≤
              (L / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit)) := by
  intro h
  obtain ⟨hG, _, _, _, _, _, hlt⟩ := lshPolicy_refutes_theorem3_with_loadShiftSpread
  have hC2_all : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hopt_eq : optimalExpectedCost (fun x : ℝ ↦ x ^ 2) thm3MismatchDemand 0 =
      thm3MismatchOptimalPolicy.expectedCost (fun x : ℝ ↦ x ^ 2) thm3MismatchDemand 0 :=
    (thm3MismatchOptimalPolicy_isOptimal.expectedCost_eq sqCost_isConvexOrderCost).symm
  have hle := h 2 (by norm_num) Unit (Measure.dirac ()) (fun x : ℝ ↦ x ^ 2) 2 2
    (by norm_num) hG hC2_all
    (fun z ↦ ⟨(sqCost_iteratedDeriv_two z).ge, (sqCost_iteratedDeriv_two z).le⟩)
    thm3MismatchDemand thm3MismatchOptimalPolicy thm3MismatchOptimalPolicy_isOptimal
  linarith

/-! ### 4. Counterexample: Intermediate Lower-Bound Inequality in Appendix C -/

/-- Genuine `N = 2` stochastic demand model (`μ = (3, 10)`, `Δ = 2`, `w₀ = 3` constant,
`w₁ ∈ {8, 12}` uniform) satisfying `μ_k - Δ ≥ 1 > 0`. -/
def appCDemand : DemandModel 2 Bool boolUnifMeasure where
  demand k ω := if k.val = 0 then 3 else (if ω then 12 else 8)
  mean k := if k.val = 0 then 3 else 10
  delta := 2
  measurable_demand _ := measurable_of_finite _
  delta_nonneg := by norm_num
  mean_sub_delta_pos k := by fin_cases k <;> norm_num
  integral_demand k := by
    rw [integral_boolUnifMeasure]
    fin_cases k <;> norm_num
  demand_mem_Icc k ω := by
    fin_cases k <;> cases ω <;> norm_num

/-- Optimal policy on `appCDemand` for `G(x) = x²`, ordering `15 / 2` in period `0` and
`max 0 (12 - x)` in period `1` (achieving cost `225 / 2`). -/
def appCOptimalPolicy : Policy 2 where
  act k x := if k.val = 0 then 15 / 2 else max 0 (12 - x)
  measurable_act k := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; exact measurable_const
    · simp only [hk, ↓reduceIte]; exact measurable_const.max (measurable_const.sub measurable_id)
  nonneg_of_nonneg k x _ := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; norm_num
    · simp only [hk, ↓reduceIte]; exact le_max_left 0 _

private lemma policy_fin2_order_zero {π : Policy 2} (w : Fin 2 → ℝ) :
    π.order 0 w 0 = π.act 0 0 := by
  have hcast0 : (0 : Fin 2).castSucc = 0 := rfl
  rw [Policy.order_apply, hcast0, Policy.state_zero]

private lemma policy_fin2_order_one_congr {π : Policy 2} {w w' : Fin 2 → ℝ} (h0 : w 0 = w' 0) :
    π.order 0 w 1 = π.order 0 w' 1 := by
  have hcast0 : (0 : Fin 2).castSucc = 0 := rfl
  have hcast1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  rw [Policy.order_apply, Policy.order_apply, hcast1, Policy.state_succ, Policy.state_succ,
    hcast0, Policy.state_zero, Policy.state_zero, h0]

private lemma appCOptimalPolicy_expectedCost_eq :
    appCOptimalPolicy.expectedCost (fun x ↦ x ^ 2) appCDemand 0 = 225 / 2 := by
  rw [Policy.expectedCost_def, Fin.sum_univ_two, integral_boolUnifMeasure,
    integral_boolUnifMeasure]
  have h0 : ∀ ω : Bool, appCOptimalPolicy.order 0 (fun j ↦ appCDemand.demand j ω) 0 =
      15 / 2 := fun _ ↦ by
    rw [policy_fin2_order_zero, appCOptimalPolicy]; norm_num
  have h1 : ∀ ω : Bool, appCOptimalPolicy.order 0 (fun j ↦ appCDemand.demand j ω) 1 =
      15 / 2 := fun ω ↦ by
    have hcast0 : (0 : Fin 2).castSucc = 0 := rfl
    have hcast1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
    rw [Policy.order_apply, hcast1, Policy.state_succ, hcast0, Policy.state_zero,
      appCOptimalPolicy]
    simp [appCDemand]; norm_num
  simp_rw [h0, h1]
  norm_num

/-- `appCOptimalPolicy` is optimal on `appCDemand` for `G(x) = x²`, with expected cost
`225 / 2`. -/
theorem appCOptimalPolicy_isOptimal :
    appCOptimalPolicy.IsOptimal (fun x ↦ x ^ 2) appCDemand 0 := by
  rw [Policy.isOptimal_iff]
  refine ⟨?_, fun k ↦ Integrable.of_finite, fun π hfeas _ ↦ ?_⟩
  · rw [Policy.isFeasible_iff]
    intro w hw m
    have hw0 := (appCDemand.mem_supportBox_iff w).mp hw 0
    have hw1 := (appCDemand.mem_supportBox_iff w).mp hw 1
    simp only [appCDemand] at hw0 hw1
    norm_num at hw0 hw1
    have hst0 : appCOptimalPolicy.state 0 w (0 : Fin 2).castSucc = 0 := Policy.state_zero _ _ _
    have hst1 : appCOptimalPolicy.state 0 w (0 : Fin 2).succ = 15 / 2 - w 0 := by
      rw [Policy.state_succ, hst0, appCOptimalPolicy]; norm_num
    have hst2 : appCOptimalPolicy.state 0 w (1 : Fin 2).succ =
        (15 / 2 - w 0) + max 0 (12 - (15 / 2 - w 0)) - w 1 := by
      have hcast : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [Policy.state_succ, hcast, hst1, appCOptimalPolicy]; rfl
    fin_cases m
    · exact le_of_eq hst0.symm
    · change 0 ≤ appCOptimalPolicy.state 0 w (0 : Fin 2).succ
      rw [hst1]; linarith
    · change 0 ≤ appCOptimalPolicy.state 0 w (1 : Fin 2).succ
      rw [hst2]
      linarith [le_max_right (0 : ℝ) (12 - (15 / 2 - w 0))]
  · have hopt_cost := appCOptimalPolicy_expectedCost_eq
    have hpi_cost : 225 / 2 ≤ π.expectedCost (fun x ↦ x ^ 2) appCDemand 0 := by
      rw [Policy.expectedCost_def, Fin.sum_univ_two, integral_boolUnifMeasure,
        integral_boolUnifMeasure]
      set u0 := π.order 0 (fun j ↦ appCDemand.demand j false) 0
      set u1f := π.order 0 (fun j ↦ appCDemand.demand j false) 1
      set u1t := π.order 0 (fun j ↦ appCDemand.demand j true) 1
      have h0_eq : π.order 0 (fun j ↦ appCDemand.demand j true) 0 = u0 := by
        simp only [u0, policy_fin2_order_zero]
      have hmax : (fun j : Fin 2 ↦ if j.val = 0 then (3 : ℝ) else 12) ∈
          appCDemand.supportBox := by
        rw [appCDemand.mem_supportBox_iff]
        intro j; fin_cases j <;> simp [appCDemand]; norm_num
      have hsum_max : 15 ≤ u0 + u1t := by
        have h := hfeas.sum_order_ge_sum_demand hmax
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
        have heq0 : π.order 0 (fun j : Fin 2 ↦ if j.val = 0 then (3 : ℝ) else 12) 0 = u0 := by
          simp only [u0, policy_fin2_order_zero]
        have heq1 : π.order 0 (fun j : Fin 2 ↦ if j.val = 0 then (3 : ℝ) else 12) 1 = u1t :=
          policy_fin2_order_one_congr (by simp [appCDemand])
        rw [heq0, heq1] at h
        norm_num at h
        exact h
      have h1f_eq : u1f = u1t := by
        dsimp only [u1f, u1t]
        exact policy_fin2_order_one_congr (by simp [appCDemand])
      rw [h0_eq, h1f_eq]
      nlinarith [sq_nonneg (u0 - 15 / 2), sq_nonneg (u1t - 15 / 2), sq_nonneg (u0 + u1t - 15)]
    linarith

/-- On `appCDemand` (`N = 2`, `μ = (3, 10)`, `Δ = 2`, `w₀ = 3`, `w₁ ∈ {8, 12}` uniform,
`G(x) = x²`), `optimalExpectedCost G appCDemand 0 = 225 / 2 < 229 / 2`, refuting the
pointwise Jensen intermediate bound `N · 𝔼[G((μ₀ + Δ + ∑_{k=1}^{N-1} w_k) / N)] ≤ J*(0)`. -/
theorem appC_refutes_intermediate_lower_bound :
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    optimalExpectedCost G appCDemand 0 = 225 / 2 ∧
      (2 : ℝ) * (∫ ω, G ((appCDemand.mean 0 + appCDemand.delta + appCDemand.demand 1 ω) / 2)
        ∂boolUnifMeasure) = 229 / 2 ∧
      optimalExpectedCost G appCDemand 0 <
        (2 : ℝ) * (∫ ω, G ((appCDemand.mean 0 + appCDemand.delta + appCDemand.demand 1 ω) / 2)
          ∂boolUnifMeasure) := by
  have hopt_eq : optimalExpectedCost (fun x ↦ x ^ 2) appCDemand 0 =
      appCOptimalPolicy.expectedCost (fun x ↦ x ^ 2) appCDemand 0 :=
    (appCOptimalPolicy_isOptimal.expectedCost_eq sqCost_isConvexOrderCost).symm
  have hrhs : (2 : ℝ) * (∫ ω,
      ((appCDemand.mean 0 + appCDemand.delta + appCDemand.demand 1 ω) / 2) ^ 2
        ∂boolUnifMeasure) = 229 / 2 := by
    rw [integral_boolUnifMeasure]
    simp [appCDemand]
    norm_num
  dsimp only
  rw [hopt_eq, appCOptimalPolicy_expectedCost_eq, hrhs]
  exact ⟨rfl, rfl, by norm_num⟩

/-! ### 5. Non-Vacuity Witnesses on Intended Domains -/

/-- Concrete `N = 2` deterministic witness (`μ = (2, 4)`, `G(x) = x²`): `loadShift μ 0 0 = (3, 3)`
is feasible, non-increasing, and achieves strictly lower cost than `(2, 4)` (`18 < 20`). -/
theorem thm1_nontrivial_witness :
    let μ : Fin 2 → ℝ := fun k ↦ if k.val = 0 then 2 else 4
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    IsFeasibleOrder μ (loadShift μ 0 0) ∧
      Antitone (loadShift μ 0 0) ∧
      totalOrderCost G (loadShift μ 0 0) = 18 ∧
      totalOrderCost G μ = 20 ∧
      totalOrderCost G (loadShift μ 0 0) < totalOrderCost G μ := by
  intro μ G
  have hopt := loadShift_optimal sqCost_isConvexOrderCost (μ := μ)
    (fun k ↦ by fin_cases k <;> simp [μ])
  have hLS : loadShift μ 0 0 = fun _ ↦ 3 := by
    rw [loadShift_fin2_eq (by simp [μ]; norm_num)]
    ext k; simp [μ]; norm_num
  have hc1 : totalOrderCost G (loadShift μ 0 0) = 18 := by
    rw [totalOrderCost_def, hLS, Fin.sum_univ_two]
    simp [G]; norm_num
  have hc2 : totalOrderCost G μ = 20 := by
    rw [totalOrderCost_def, Fin.sum_univ_two]
    simp [G, μ]; norm_num
  exact ⟨hopt.1, hopt.2.2.2, hc1, hc2, by linarith⟩

/-- Concrete `N = 2` stochastic demand model (`μ = (2, 6)`, `Δ = 1`, `w₀` uniform on `{1, 3}`,
`w₁ = 6` constant) with `σ₀² = 1 > 0` and `μ_k - Δ ≥ 1 > 0`. -/
def thm2WitnessDemand : DemandModel 2 Bool boolUnifMeasure where
  demand k ω := if k.val = 0 then (if ω then 3 else 1) else 6
  mean k := if k.val = 0 then 2 else 6
  delta := 1
  measurable_demand _ := measurable_of_finite _
  delta_nonneg := by norm_num
  mean_sub_delta_pos k := by fin_cases k <;> norm_num
  integral_demand k := by
    rw [integral_boolUnifMeasure]
    fin_cases k <;> norm_num
  demand_mem_Icc k ω := by
    fin_cases k <;> cases ω <;> norm_num

/-- Explicit optimal policy on `thm2WitnessDemand` for `G(x) = x²` (`act 0 _ := 9 / 2`,
`act 1 x := max 0 (7 - x)`), achieving expected cost `83 / 2`. -/
def thm2WitnessOptimalPolicy : Policy 2 where
  act k x := if k.val = 0 then 9 / 2 else max 0 (7 - x)
  measurable_act k := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; exact measurable_const
    · simp only [hk, ↓reduceIte]; exact measurable_const.max (measurable_const.sub measurable_id)
  nonneg_of_nonneg k x _ := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; norm_num
    · simp only [hk, ↓reduceIte]; exact le_max_left 0 _

private lemma thm2WitnessOptimalPolicy_expectedCost_eq :
    thm2WitnessOptimalPolicy.expectedCost (fun x ↦ x ^ 2) thm2WitnessDemand 0 = 83 / 2 := by
  rw [Policy.expectedCost_def, Fin.sum_univ_two, integral_boolUnifMeasure,
    integral_boolUnifMeasure]
  have hcast0 : (0 : Fin 2).castSucc = 0 := rfl
  have hcast1 : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
  have h0 : ∀ ω : Bool, thm2WitnessOptimalPolicy.order 0
      (fun j ↦ thm2WitnessDemand.demand j ω) 0 = 9 / 2 := fun _ ↦ by
    rw [policy_fin2_order_zero, thm2WitnessOptimalPolicy]; norm_num
  have h1f : thm2WitnessOptimalPolicy.order 0
      (fun j ↦ thm2WitnessDemand.demand j false) 1 = 7 / 2 := by
    rw [Policy.order_apply, hcast1, Policy.state_succ, hcast0, Policy.state_zero,
      thm2WitnessOptimalPolicy]
    simp [thm2WitnessDemand]; norm_num
  have h1t : thm2WitnessOptimalPolicy.order 0
      (fun j ↦ thm2WitnessDemand.demand j true) 1 = 11 / 2 := by
    rw [Policy.order_apply, hcast1, Policy.state_succ, hcast0, Policy.state_zero,
      thm2WitnessOptimalPolicy]
    simp [thm2WitnessDemand]; norm_num
  simp_rw [h0, h1f, h1t]
  norm_num

/-- `thm2WitnessOptimalPolicy` is optimal on `thm2WitnessDemand` for `G(x) = x²`, achieving
expected cost `83 / 2`. -/
theorem thm2WitnessOptimalPolicy_isOptimal :
    thm2WitnessOptimalPolicy.IsOptimal (fun x ↦ x ^ 2) thm2WitnessDemand 0 := by
  rw [Policy.isOptimal_iff]
  refine ⟨?_, fun k ↦ Integrable.of_finite, fun π hfeas _ ↦ ?_⟩
  · rw [Policy.isFeasible_iff]
    intro w hw m
    have hw0 := (thm2WitnessDemand.mem_supportBox_iff w).mp hw 0
    have hw1 := (thm2WitnessDemand.mem_supportBox_iff w).mp hw 1
    simp only [thm2WitnessDemand] at hw0 hw1
    norm_num at hw0 hw1
    have hst0 : thm2WitnessOptimalPolicy.state 0 w (0 : Fin 2).castSucc = 0 :=
      Policy.state_zero _ _ _
    have hst1 : thm2WitnessOptimalPolicy.state 0 w (0 : Fin 2).succ = 9 / 2 - w 0 := by
      rw [Policy.state_succ, hst0, thm2WitnessOptimalPolicy]; norm_num
    have hst2 : thm2WitnessOptimalPolicy.state 0 w (1 : Fin 2).succ =
        (9 / 2 - w 0) + max 0 (7 - (9 / 2 - w 0)) - w 1 := by
      have hcast : (1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [Policy.state_succ, hcast, hst1, thm2WitnessOptimalPolicy]; rfl
    fin_cases m
    · exact le_of_eq hst0.symm
    · change 0 ≤ thm2WitnessOptimalPolicy.state 0 w (0 : Fin 2).succ
      rw [hst1]; linarith
    · change 0 ≤ thm2WitnessOptimalPolicy.state 0 w (1 : Fin 2).succ
      rw [hst2]
      linarith [le_max_right (0 : ℝ) (7 - (9 / 2 - w 0))]
  · have hopt_cost := thm2WitnessOptimalPolicy_expectedCost_eq
    have hpi_cost : 83 / 2 ≤ π.expectedCost (fun x ↦ x ^ 2) thm2WitnessDemand 0 := by
      rw [Policy.expectedCost_def, Fin.sum_univ_two, integral_boolUnifMeasure,
        integral_boolUnifMeasure]
      set u0 := π.order 0 (fun j ↦ thm2WitnessDemand.demand j false) 0
      set u1f := π.order 0 (fun j ↦ thm2WitnessDemand.demand j false) 1
      set u1t := π.order 0 (fun j ↦ thm2WitnessDemand.demand j true) 1
      have h0_eq : π.order 0 (fun j ↦ thm2WitnessDemand.demand j true) 0 = u0 := by
        simp only [u0, policy_fin2_order_zero]
      have hmax : ∀ ω : Bool,
          (fun j : Fin 2 ↦ if j.val = 0 then thm2WitnessDemand.demand 0 ω else 7) ∈
            thm2WitnessDemand.supportBox := by
        intro ω
        rw [thm2WitnessDemand.mem_supportBox_iff]
        intro j; fin_cases j <;> cases ω <;> simp [thm2WitnessDemand] <;> norm_num
      have hsum_f : 8 ≤ u0 + u1f := by
        have h := hfeas.sum_order_ge_sum_demand (hmax false)
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
        have heq0 : π.order 0
            (fun j : Fin 2 ↦ if j.val = 0 then thm2WitnessDemand.demand 0 false else 7) 0 =
            u0 := by
          simp only [u0, policy_fin2_order_zero]
        have heq1 : π.order 0
            (fun j : Fin 2 ↦ if j.val = 0 then thm2WitnessDemand.demand 0 false else 7) 1 =
            u1f :=
          policy_fin2_order_one_congr (by simp [thm2WitnessDemand])
        rw [heq0, heq1] at h
        simp [thm2WitnessDemand] at h
        linarith
      have hsum_t : 10 ≤ u0 + u1t := by
        have h := hfeas.sum_order_ge_sum_demand (hmax true)
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
        have heq0 : π.order 0
            (fun j : Fin 2 ↦ if j.val = 0 then thm2WitnessDemand.demand 0 true else 7) 0 =
            u0 := by
          simp only [u0, policy_fin2_order_zero]
        have heq1 : π.order 0
            (fun j : Fin 2 ↦ if j.val = 0 then thm2WitnessDemand.demand 0 true else 7) 1 =
            u1t :=
          policy_fin2_order_one_congr (by simp [thm2WitnessDemand])
        rw [heq0, heq1] at h
        simp [thm2WitnessDemand] at h
        linarith
      rw [h0_eq]
      nlinarith [sq_nonneg (u0 - 9 / 2), sq_nonneg (u0 + u1f - 8), sq_nonneg (u0 + u1t - 10),
        sq_nonneg (2 * u0 + u1f + u1t - 18)]
    linarith

/-- Unconditional stochastic witness (`N = 2`, `μ = (2, 6)`, `Δ = 1`, `σ₀² = 1 > 0`,
`G(x) = x²`, `l = L = 2`): verifies all standing hypotheses together with
`(myopicPolicy D.mean D.delta).expectedCost G D 0 = 46`, `optimalExpectedCost G D 0 = 83 / 2`
(attained by `thm2WitnessOptimalPolicy`), and a strictly positive suboptimality gap
`9 / 2 ≤ 46 - 83 / 2`. -/
theorem thm2_nontrivial_witness :
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    let D := thm2WitnessDemand
    IsConvexOrderCost G ∧
      ContDiffOn ℝ 2 G (Ioi (0 : ℝ)) ∧
      (∀ z ∈ Ioi (0 : ℝ), 2 ≤ iteratedDeriv 2 G z ∧ iteratedDeriv 2 G z ≤ 2) ∧
      D.sumVarInit = 1 ∧
      (myopicPolicy D.mean D.delta).expectedCost G D 0 = 46 ∧
      optimalExpectedCost G D 0 = 83 / 2 ∧
      (9 : ℝ) / 2 ≤
        (myopicPolicy D.mean D.delta).expectedCost G D 0 -
          optimalExpectedCost G D 0 := by
  have h2 := myopicPolicy_suboptimality_ge (N := 2) (by norm_num) (G := fun x ↦ x ^ 2)
    (l := 2) (L := 2) sqCost_isConvexOrderCost sqCost_contDiffOn
    (fun z _ ↦ (sqCost_iteratedDeriv_two z).ge)
    (fun z _ ↦ (sqCost_iteratedDeriv_two z).le) thm2WitnessDemand
  have hLS : loadShift thm2WitnessDemand.mean thm2WitnessDemand.delta 0 = fun _ ↦ 9 / 2 := by
    have hlt : shiftDemand thm2WitnessDemand.mean thm2WitnessDemand.delta 0 <
        shiftDemand thm2WitnessDemand.mean thm2WitnessDemand.delta 1 := by
      simp [shiftDemand_def, thm2WitnessDemand]
      norm_num
    have hfin := loadShift_fin2_eq hlt
    rw [loadShift_def] at hfin ⊢
    rw [shiftDemand_zero_delta] at hfin
    rw [hfin]
    ext k
    simp [shiftDemand_def, thm2WitnessDemand]
    norm_num
  have hM : avgDemand thm2WitnessDemand.mean thm2WitnessDemand.delta = 9 / 2 := by
    rw [avgDemand_def, Fin.sum_univ_two]
    simp [thm2WitnessDemand]; norm_num
  have hSu : loadShiftSpread thm2WitnessDemand.mean thm2WitnessDemand.delta = 0 := by
    rw [loadShiftSpread_def, hLS, hM, Fin.sum_univ_two]
    norm_num
  have hSmu : meanSpread thm2WitnessDemand.mean thm2WitnessDemand.delta = 9 / 2 := by
    rw [meanSpread_eq (by norm_num)]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ 0 < k.val) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton, hM]
    simp [thm2WitnessDemand]
    norm_num
  have hvar : thm2WitnessDemand.sumVarInit = 1 := by
    rw [DemandModel.sumVarInit_def]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ k.val + 1 < 2) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton, thm2WitnessDemand.var_eq_integral_sq_sub_mean,
      integral_boolUnifMeasure]
    simp [thm2WitnessDemand]
    norm_num
  have hmy : (myopicPolicy thm2WitnessDemand.mean thm2WitnessDemand.delta).expectedCost
      (fun x ↦ x ^ 2) thm2WitnessDemand 0 = 46 := by
    rw [myopicPolicy_expectedCost_eq (by norm_num)]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ 0 < k.val) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton, integral_boolUnifMeasure]
    simp [thm2WitnessDemand]
    norm_num
  have hopt_eq : optimalExpectedCost (fun x ↦ x ^ 2) thm2WitnessDemand 0 =
      thm2WitnessOptimalPolicy.expectedCost (fun x ↦ x ^ 2) thm2WitnessDemand 0 :=
    (thm2WitnessOptimalPolicy_isOptimal.expectedCost_eq sqCost_isConvexOrderCost).symm
  rw [hSu, hSmu] at h2
  dsimp only
  refine ⟨sqCost_isConvexOrderCost, sqCost_contDiffOn,
    fun z _ ↦ ⟨(sqCost_iteratedDeriv_two z).ge, (sqCost_iteratedDeriv_two z).le⟩,
    hvar, hmy, hopt_eq.trans thm2WitnessOptimalPolicy_expectedCost_eq, by linarith⟩

/-- Unconditional stochastic witness for the repaired Theorem 3 upper bound (`N = 2`,
`μ = (2, 6)`, `Δ = 1`, `σ₀² = 1 > 0`, `G(x) = x²`, `l = L = 2`): verifies all standing
hypotheses together with `loadShiftSpread D.mean D.delta = 0`, `D.sumVarInit = 1`,
`(lshFullPolicy D.mean D.delta).expectedCost G D 0 = 83 / 2 = optimalExpectedCost G D 0`, and
`(lshFullPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
  (2 / 2) * (loadShiftSpread D.mean D.delta + D.sumVarInit)`. -/
theorem thm3_repaired_nontrivial_witness :
    let G : ℝ → ℝ := fun x ↦ x ^ 2
    let D := thm2WitnessDemand
    IsConvexOrderCost G ∧
      ContDiffOn ℝ 2 G (Ioi (0 : ℝ)) ∧
      (∀ z ∈ Ioi (0 : ℝ), 2 ≤ iteratedDeriv 2 G z ∧ iteratedDeriv 2 G z ≤ 2) ∧
      loadShiftSpread D.mean D.delta = 0 ∧
      D.sumVarInit = 1 ∧
      (lshFullPolicy D.mean D.delta).expectedCost G D 0 = 83 / 2 ∧
      optimalExpectedCost G D 0 = 83 / 2 ∧
      (lshFullPolicy D.mean D.delta).expectedCost G D 0 - optimalExpectedCost G D 0 ≤
        (2 : ℝ) / 2 * (loadShiftSpread D.mean D.delta + D.sumVarInit) := by
  have hLS : loadShift thm2WitnessDemand.mean thm2WitnessDemand.delta 0 = fun _ ↦ 9 / 2 := by
    have hlt : shiftDemand thm2WitnessDemand.mean thm2WitnessDemand.delta 0 <
        shiftDemand thm2WitnessDemand.mean thm2WitnessDemand.delta 1 := by
      simp [shiftDemand_def, thm2WitnessDemand]
      norm_num
    have hfin := loadShift_fin2_eq hlt
    rw [loadShift_def] at hfin ⊢
    rw [shiftDemand_zero_delta] at hfin
    rw [hfin]
    ext k
    simp [shiftDemand_def, thm2WitnessDemand]
    norm_num
  have hM : avgDemand thm2WitnessDemand.mean thm2WitnessDemand.delta = 9 / 2 := by
    rw [avgDemand_def, Fin.sum_univ_two]
    simp [thm2WitnessDemand]; norm_num
  have hSu : loadShiftSpread thm2WitnessDemand.mean thm2WitnessDemand.delta = 0 := by
    rw [loadShiftSpread_def, hLS, hM, Fin.sum_univ_two]
    norm_num
  have hvar : thm2WitnessDemand.sumVarInit = 1 := by
    rw [DemandModel.sumVarInit_def]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ k.val + 1 < 2) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton, thm2WitnessDemand.var_eq_integral_sq_sub_mean,
      integral_boolUnifMeasure]
    simp [thm2WitnessDemand]
    norm_num
  have hlshFull : (lshFullPolicy thm2WitnessDemand.mean thm2WitnessDemand.delta).expectedCost
      (fun x ↦ x ^ 2) thm2WitnessDemand 0 = 83 / 2 := by
    rw [lshFullPolicy_expectedCost_eq (by norm_num)]
    have hfilt : Finset.univ.filter (fun k : Fin 2 ↦ 0 < k.val) = {1} := by
      ext k; fin_cases k <;> simp
    rw [hfilt, Finset.sum_singleton, integral_boolUnifMeasure, hLS]
    simp [thm2WitnessDemand]
    norm_num
  have hopt_eq : optimalExpectedCost (fun x ↦ x ^ 2) thm2WitnessDemand 0 =
      thm2WitnessOptimalPolicy.expectedCost (fun x ↦ x ^ 2) thm2WitnessDemand 0 :=
    (thm2WitnessOptimalPolicy_isOptimal.expectedCost_eq sqCost_isConvexOrderCost).symm
  dsimp only
  refine ⟨sqCost_isConvexOrderCost, sqCost_contDiffOn,
    fun z _ ↦ ⟨(sqCost_iteratedDeriv_two z).ge, (sqCost_iteratedDeriv_two z).le⟩,
    hSu, hvar, hlshFull, hopt_eq.trans thm2WitnessOptimalPolicy_expectedCost_eq, ?_⟩
  rw [hlshFull, hopt_eq, thm2WitnessOptimalPolicy_expectedCost_eq, hSu, hvar]
  norm_num

end Papers.arxiv_2510_03448
