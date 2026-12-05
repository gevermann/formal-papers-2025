module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2505_03157.ErrorBounds

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.Invariance

/-!
# Three-Cycle Counterexample for Unadjusted Direct Exterior-Exit Bounds

Constructs a concrete 3-state irreducible positive recurrent Markov chain (`0 → 2 → 1 → 0` on
`Fin 3`) satisfying all standing and local assumptions of Assumption 1 (`\label{A1}`) and
`0 < δ` with `z = 0`, `A = K = {0, 1}`, `r = g₁ = g₂ = 1_{2}`, and `h₁ = h₂ = 1_{0}`, showing
that when `P(z, Aᶜ) > 0`:

1. The paper's unadjusted Theorem 1 upper bounds (`lines 444, 448` of `main.tex`, omitting
   `h₁(z)` and `h₂(z)`) evaluate to `0 < 1` (for cost `r`) and `2 < 3` (for mean return time).
2. The paper's unadjusted equation `(22)` (`\eqref{eq220}`, `lines 455, 459–460`) and Theorem 2
   (`lines 496–500`) evaluate to `0 < 1 / 3 = |π(r) - \tilde π(r)| ≤ ‖π - \tilde π‖_r`.
3. The repaired universal bounds `kappaUpper`, `kappaUpperTime`, `errorRatioBound`, and
   `2 * errorRatioBound` hold strictly (`1 ≤ 1`, `3 ≤ 3`, `1 / 3 ≤ 1`, `1 / 3 ≤ 2`).

## Source correspondence

* Section 2, Theorem 1 (`\label{thm1}`, `lines 434–450`), equation `(22)` (`\eqref{eq220}`,
  `lines 452–461`), and Theorem 2 (`\label{thm2}`, `lines 496–500`) of
  `main.tex` (`arXiv:2505.03157`).

## Formalization notes

* Demonstrates on a genuine irreducible finite Markov chain that `h₁(z)` and `h₂(z)` cannot be
  omitted from `thm1`, `eq220`, and `thm2` when `P(z, Aᶜ) > 0`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2505_03157

/-! ### 1. Deterministic 3-cycle Markov chain on `Fin 3` -/

/-- Transition matrix of the deterministic 3-cycle `0 → 2 → 1 → 0` on `Fin 3`. -/
noncomputable def threeCycleMatrix (x y : Fin 3) : ℝ :=
  if y = x + 2 then 1 else 0

/-- Definitional expansion of `threeCycleMatrix`. -/
theorem threeCycleMatrix_def (x y : Fin 3) :
    threeCycleMatrix x y = if y = x + 2 then 1 else 0 := rfl

/-- Nonnegativity of `threeCycleMatrix`. -/
theorem threeCycleMatrix_nonneg (x y : Fin 3) : 0 ≤ threeCycleMatrix x y := by
  rw [threeCycleMatrix_def]
  split_ifs <;> norm_num

/-- `threeCycleMatrix` is row-stochastic. -/
theorem isStochasticMatrix_threeCycleMatrix : IsStochasticMatrix threeCycleMatrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨threeCycleMatrix_nonneg, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype]
  simp [threeCycleMatrix_def]

/-- Markov kernel of the deterministic 3-cycle `0 → 2 → 1 → 0` on `Fin 3`. -/
noncomputable def threeCycleKernel : Kernel (Fin 3) (Fin 3) :=
  transitionKernelOfMatrix threeCycleMatrix

/-- Definitional expansion of `threeCycleKernel`. -/
theorem threeCycleKernel_def :
    threeCycleKernel = transitionKernelOfMatrix threeCycleMatrix := rfl

/-- Singleton transition mass of `threeCycleKernel`. -/
@[simp, grind =]
theorem threeCycleKernel_apply_singleton (x y : Fin 3) :
    threeCycleKernel x {y} = ENNReal.ofReal (threeCycleMatrix x y) := by
  rw [threeCycleKernel_def, transitionKernelOfMatrix_apply_singleton]

/-- `threeCycleKernel` is a Markov kernel. -/
theorem isMarkovKernel_threeCycleKernel : IsMarkovKernel threeCycleKernel := by
  rw [threeCycleKernel_def]
  exact isMarkovKernel_transitionKernelOfMatrix isStochasticMatrix_threeCycleMatrix

/-- Typeclass instance witnessing that `threeCycleKernel` is a Markov kernel. -/
instance instIsMarkovKernelThreeCycleKernel : IsMarkovKernel threeCycleKernel :=
  isMarkovKernel_threeCycleKernel

/-- `transProb threeCycleKernel x y` equals `threeCycleMatrix x y`. -/
@[simp, grind =]
theorem transProb_threeCycleKernel (x y : Fin 3) :
    transProb threeCycleKernel x y = threeCycleMatrix x y := by
  rw [transProb_def, threeCycleKernel_apply_singleton,
    ENNReal.toReal_ofReal (threeCycleMatrix_nonneg x y)]

/-- `threeCycleKernel` is irreducible with respect to counting measure on `Fin 3`. -/
theorem isIrreducible_threeCycleKernel : threeCycleKernel.IsIrreducible Measure.count := by
  rw [isIrreducible_count_iff_forall_reaches]
  have h02 : threeCycleKernel.Reaches 0 2 :=
    reaches_of_pos (by simp [threeCycleMatrix_def])
  have h21 : threeCycleKernel.Reaches 2 1 :=
    reaches_of_pos (by simp [threeCycleMatrix_def])
  have h10 : threeCycleKernel.Reaches 1 0 :=
    reaches_of_pos (by simp [threeCycleMatrix_def])
  intro x y
  fin_cases x <;> fin_cases y
  · exact Reaches.refl 0
  · exact h02.trans h21
  · exact h02
  · exact h10
  · exact Reaches.refl 1
  · exact h10.trans h02
  · exact h21.trans h10
  · exact h21
  · exact Reaches.refl 2

/-- Typeclass instance witnessing `Measure.count`-irreducibility of `threeCycleKernel`. -/
instance instIsIrreducibleThreeCycleKernel : threeCycleKernel.IsIrreducible Measure.count :=
  isIrreducible_threeCycleKernel

/-- Uniform stationary distribution on `Fin 3`. -/
noncomputable def threeCycleStatMeasure : Measure (Fin 3) :=
  Measure.sum fun x : Fin 3 ↦ ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac x

/-- Definitional expansion of `threeCycleStatMeasure`. -/
theorem threeCycleStatMeasure_def :
    threeCycleStatMeasure =
      Measure.sum fun x : Fin 3 ↦ ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac x := rfl

/-- Singleton measure mass of `threeCycleStatMeasure`. -/
@[simp, grind =]
theorem threeCycleStatMeasure_apply_singleton (y : Fin 3) :
    threeCycleStatMeasure {y} = ENNReal.ofReal (1 / 3 : ℝ) := by
  rw [threeCycleStatMeasure_def, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype]
  have heq : ∑ x : Fin 3, (ENNReal.ofReal (1 / 3 : ℝ) • Measure.dirac x) {y} =
      ∑ x : Fin 3, if x = y then ENNReal.ofReal (1 / 3 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x = y
    · subst hx; simp
    · simp [Measure.dirac_apply' _ (measurableSet_singleton y), hx]
  rw [heq, Finset.sum_ite_eq']
  simp

/-- Real singleton mass of `threeCycleStatMeasure`. -/
@[simp, grind =]
theorem threeCycleStatMeasure_real_apply_singleton (y : Fin 3) :
    threeCycleStatMeasure.real {y} = 1 / 3 := by
  rw [Measure.real_def, threeCycleStatMeasure_apply_singleton, ENNReal.toReal_ofReal (by norm_num)]

/-- `threeCycleStatMeasure` is a probability measure. -/
theorem isProbabilityMeasure_threeCycleStatMeasure :
    IsProbabilityMeasure threeCycleStatMeasure := by
  refine ⟨?_⟩
  rw [threeCycleStatMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Fin.sum_univ_three]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Typeclass instance witnessing that `threeCycleStatMeasure` is a probability measure. -/
instance instIsProbabilityMeasureThreeCycleStatMeasure :
    IsProbabilityMeasure threeCycleStatMeasure :=
  isProbabilityMeasure_threeCycleStatMeasure

/-- `threeCycleStatMeasure` is invariant under `threeCycleKernel`. -/
theorem invariant_threeCycleStatMeasure : threeCycleKernel.Invariant threeCycleStatMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro y
  rw [tsum_fintype, threeCycleStatMeasure_apply_singleton]
  simp only [threeCycleStatMeasure_apply_singleton, threeCycleKernel_apply_singleton,
    Fin.sum_univ_three, threeCycleMatrix_def]
  fin_cases y <;> simp

/-! ### 2. Assumption 1 admissibility and exact parameter evaluations -/

/-- Truncation and core set `{0, 1} ⊆ Fin 3`. -/
def threeCycleA : Set (Fin 3) := {0, 1}

/-- Definitional expansion of `threeCycleA`. -/
theorem threeCycleA_def : threeCycleA = {0, 1} := rfl

/-- Finiteness of `threeCycleA`. -/
theorem threeCycleA_finite : threeCycleA.Finite := Set.toFinite threeCycleA

/-- Indicator cost and Lyapunov function `1_{2}` on `Fin 3`. -/
noncomputable def threeCycleCost (x : Fin 3) : ℝ :=
  if x = 2 then 1 else 0

/-- Definitional expansion of `threeCycleCost`. -/
theorem threeCycleCost_def (x : Fin 3) :
    threeCycleCost x = if x = 2 then 1 else 0 := rfl

/-- Direct exterior-exit bound `1_{0}` on `Fin 3`. -/
noncomputable def threeCycleExt (x : Fin 3) : ℝ :=
  if x = 0 then 1 else 0

/-- Definitional expansion of `threeCycleExt`. -/
theorem threeCycleExt_def (x : Fin 3) :
    threeCycleExt x = if x = 0 then 1 else 0 := rfl

/-- Admissibility (`IsLyapunovAdmissible`) holds for `threeCycleKernel` with `z = 0`,
`A = K = {0, 1}`, `r = g₁ = g₂ = 1_{2}`, and `h₁ = h₂ = 1_{0}`. -/
theorem threeCycle_isLyapunovAdmissible :
    IsLyapunovAdmissible threeCycleKernel 0 threeCycleA threeCycleA
      threeCycleCost threeCycleCost threeCycleCost threeCycleExt threeCycleExt :=
  { finite_trunc := threeCycleA_finite
    finite_core := threeCycleA_finite
    mem_core := by simp [threeCycleA]
    core_subset := Subset.rfl
    nonneg_cost := fun x ↦ by rw [threeCycleCost_def]; split_ifs <;> norm_num
    nonneg_lyap₁ := fun x ↦ by rw [threeCycleCost_def]; split_ifs <;> norm_num
    nonneg_lyap₂ := fun x ↦ by rw [threeCycleCost_def]; split_ifs <;> norm_num
    nonneg_ext₁ := fun x ↦ by rw [threeCycleExt_def]; split_ifs <;> norm_num
    nonneg_ext₂ := fun x ↦ by rw [threeCycleExt_def]; split_ifs <;> norm_num
    summable_drift₁ := fun _ _ ↦ Summable.of_finite
    drift₁ := fun x hx ↦ by
      fin_cases x
      · exact absurd (by simp [threeCycleA] : (0 : Fin 3) ∈ threeCycleA) hx
      · exact absurd (by simp [threeCycleA] : (1 : Fin 3) ∈ threeCycleA) hx
      · rw [tsum_fintype, Fin.sum_univ_three]
        simp [threeCycleA, threeCycleCost_def, threeCycleMatrix_def]
    summable_drift₂ := fun _ _ ↦ Summable.of_finite
    drift₂ := fun x hx ↦ by
      fin_cases x
      · exact absurd (by simp [threeCycleA] : (0 : Fin 3) ∈ threeCycleA) hx
      · exact absurd (by simp [threeCycleA] : (1 : Fin 3) ∈ threeCycleA) hx
      · rw [tsum_fintype, Fin.sum_univ_three]
        simp [threeCycleA, threeCycleCost_def, threeCycleMatrix_def]
    summable_ext₁ := fun _ _ ↦ Summable.of_finite
    ext₁ := fun x hx ↦ by
      fin_cases x
      · rw [tsum_fintype, Fin.sum_univ_three]
        simp [threeCycleA, threeCycleCost_def, threeCycleExt_def, threeCycleMatrix_def]
      · rw [tsum_fintype, Fin.sum_univ_three]
        simp [threeCycleA, threeCycleCost_def, threeCycleExt_def, threeCycleMatrix_def]
      · simp [threeCycleA] at hx
    summable_ext₂ := fun _ _ ↦ Summable.of_finite
    ext₂ := fun x hx ↦ by
      fin_cases x
      · rw [tsum_fintype, Fin.sum_univ_three]
        simp [threeCycleA, threeCycleCost_def, threeCycleExt_def, threeCycleMatrix_def]
      · rw [tsum_fintype, Fin.sum_univ_three]
        simp [threeCycleA, threeCycleCost_def, threeCycleExt_def, threeCycleMatrix_def]
      · simp [threeCycleA] at hx }

private def threeCycleInt : TruncInterior (0 : Fin 3) threeCycleA :=
  ⟨1, by simp [threeCycleA], by decide⟩

private lemma threeCycleInt_eq (x : TruncInterior (0 : Fin 3) threeCycleA) :
    x = threeCycleInt := by
  rcases x with ⟨x, hxA, hxz⟩
  ext
  fin_cases x
  · exact absurd rfl hxz
  · rfl
  · simp [threeCycleA] at hxA

private lemma threeCycle_truncInv_eq_one :
    truncInv threeCycleKernel 0 threeCycleA_finite = 1 := by
  let _ := truncFintype (0 : Fin 3) threeCycleA_finite
  rw [truncInv_eq_inv]
  have hzero : truncMatrix threeCycleKernel 0 threeCycleA = 0 := by
    ext x y
    rw [threeCycleInt_eq x, threeCycleInt_eq y, truncMatrix_apply, transProb_threeCycleKernel,
      threeCycleMatrix_def]
    simp [threeCycleInt]
  rw [hzero, sub_zero]
  exact Matrix.inv_eq_left_inv (Matrix.one_mul 1)

private lemma threeCycle_truncInvMulVec (v : TruncInterior (0 : Fin 3) threeCycleA → ℝ) :
    truncInvMulVec threeCycleKernel 0 threeCycleA_finite v threeCycleInt = v threeCycleInt := by
  rw [truncInvMulVec_def, threeCycle_truncInv_eq_one]
  rw [tsum_eq_single threeCycleInt]
  · simp
  · intro y hy
    exact absurd (threeCycleInt_eq y) hy

private lemma threeCycle_truncNuInvMul (v : TruncInterior (0 : Fin 3) threeCycleA → ℝ) :
    truncNuInvMul threeCycleKernel 0 threeCycleA_finite v = 0 := by
  let _ := truncFintype (0 : Fin 3) threeCycleA_finite
  rw [truncNuInvMul_def, tsum_fintype, Finset.sum_eq_zero]
  intro x _
  rw [threeCycleInt_eq x, truncNu_apply, transProb_threeCycleKernel, threeCycleMatrix_def]
  simp [threeCycleInt]

/-- Exact value `truncDelta = 1` for the 3-cycle model (`0 < δ` holds). -/
theorem threeCycle_truncDelta_eq_one :
    truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA = 1 := by
  rw [truncDelta_eq_sInf threeCycleKernel 0 threeCycleA_finite Subset.rfl
    ⟨1, by simp [threeCycleA], by decide⟩]
  have himg : ((fun x : TruncInterior (0 : Fin 3) threeCycleA ↦
        truncInvMulVec threeCycleKernel 0 threeCycleA_finite
          (truncRet threeCycleKernel 0 threeCycleA) x) ''
      {x : TruncInterior (0 : Fin 3) threeCycleA | x.1 ∈ threeCycleA}) = {1} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [threeCycleInt_eq x, threeCycle_truncInvMulVec, truncRet_apply,
        transProb_threeCycleKernel, threeCycleMatrix_def]
      simp [threeCycleInt]
    · rintro rfl
      refine ⟨threeCycleInt, by simp [threeCycleInt, threeCycleA], ?_⟩
      rw [threeCycle_truncInvMulVec, truncRet_apply, transProb_threeCycleKernel,
        threeCycleMatrix_def]
      simp [threeCycleInt]
  rw [himg, csInf_singleton]

private lemma threeCycle_truncBeta_eq_zero :
    truncBeta threeCycleKernel 0 threeCycleA_finite = 0 := by
  rw [truncBeta_def, threeCycle_truncNuInvMul, transProb_threeCycleKernel, threeCycleMatrix_def]
  simp

private lemma threeCycle_kPrimeNorm (v : TruncInterior (0 : Fin 3) threeCycleA → ℝ) :
    kPrimeNorm 0 threeCycleA threeCycleA v = |v threeCycleInt| := by
  rw [kPrimeNorm_eq_sSup 0 Subset.rfl ⟨1, by simp [threeCycleA], by decide⟩]
  have himg : ((fun x : TruncInterior (0 : Fin 3) threeCycleA ↦ |v x|) ''
      {x : TruncInterior (0 : Fin 3) threeCycleA | x.1 ∈ threeCycleA}) = {|v threeCycleInt|} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, _, rfl⟩
      rw [threeCycleInt_eq x]
    · rintro rfl
      exact ⟨threeCycleInt, by simp [threeCycleInt, threeCycleA], rfl⟩
  rw [himg, csSup_singleton]

private lemma threeCycle_kappaLower_eq_zero :
    kappaLower threeCycleKernel 0 threeCycleA_finite threeCycleCost = 0 := by
  rw [kappaLower_def, threeCycle_truncNuInvMul, threeCycleCost_def]
  simp

private lemma threeCycle_kappaLowerTime_eq_one :
    kappaLowerTime threeCycleKernel 0 threeCycleA_finite = 1 := by
  rw [kappaLowerTime_eq_truncDenom, truncDenom_def, threeCycle_truncNuInvMul, add_zero]

/-! ### 3. Refutation of unadjusted Theorem 1, `(22)`, and Theorem 2 -/

/-- Exact mean return time `threeCycleKernel.meanReturnTime 0 = 3`. -/
theorem threeCycle_meanReturnTime_zero :
    threeCycleKernel.meanReturnTime 0 = 3 := by
  rw [invariant_threeCycleStatMeasure.meanReturnTime_eq_inv_apply_singleton 0,
    threeCycleStatMeasure_apply_singleton]
  refine (ENNReal.eq_inv_of_mul_eq_one_left ?_).symm
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Exact expected cycle cost `∫⁻ ω, cycleCostSum 0 threeCycleCost ω = 1`. -/
theorem threeCycle_cycleCost_zero :
    ∫⁻ ω, cycleCostSum 0 threeCycleCost ω
      ∂markovChainLaw (Measure.dirac 0) threeCycleKernel = 1 := by
  have hstat := eq27_stationary_expectation_ennreal threeCycleKernel
    invariant_threeCycleStatMeasure 0 threeCycleCost
  have hlint : ∫⁻ x : Fin 3, ENNReal.ofReal (threeCycleCost x) ∂threeCycleStatMeasure =
      ENNReal.ofReal (1 / 3 : ℝ) := by
    rw [lintegral_countable', tsum_fintype, Fin.sum_univ_three]
    simp [threeCycleCost_def]
  rw [hlint, threeCycle_meanReturnTime_zero] at hstat
  have hmul := congrArg (· * (3 : ℝ≥0∞)) hstat
  have hdiv : (∫⁻ ω, cycleCostSum 0 threeCycleCost ω
      ∂markovChainLaw (Measure.dirac 0) threeCycleKernel) / 3 * 3 =
      ∫⁻ ω, cycleCostSum 0 threeCycleCost ω
      ∂markovChainLaw (Measure.dirac 0) threeCycleKernel :=
    ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  rw [hdiv, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)] at hmul
  norm_num at hmul
  exact hmul.symm

/-- Counterexample demonstrating that omitting the direct exterior-exit contribution `h₁(z)` from
the cycle cost upper bound yields `0 < 1` on `threeCycleKernel`, whereas `kappaUpper` equals `1`.
-/
theorem threeCycle_unadjusted_thm1_cost_counterexample :
    let unadjustedUpper := threeCycleCost 0 +
      truncNuInvMul threeCycleKernel 0 threeCycleA_finite
        (fun y ↦ threeCycleCost y.1 + threeCycleExt y.1) +
      ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
        truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
        kPrimeNorm 0 threeCycleA threeCycleA
          (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
            fun y ↦ threeCycleCost y.1 + threeCycleExt y.1)
    unadjustedUpper = 0 ∧
      ENNReal.ofReal unadjustedUpper <
        ∫⁻ ω, cycleCostSum 0 threeCycleCost ω
          ∂markovChainLaw (Measure.dirac 0) threeCycleKernel ∧
      kappaUpper threeCycleKernel 0 threeCycleA_finite threeCycleA threeCycleCost threeCycleExt =
        1 := by
  have hnorm : kPrimeNorm 0 threeCycleA threeCycleA
      (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
        fun y ↦ threeCycleCost y.1 + threeCycleExt y.1) = 0 := by
    rw [threeCycle_kPrimeNorm, threeCycle_truncInvMulVec, threeCycleCost_def, threeCycleExt_def]
    simp [threeCycleInt]
  have hnu : truncNuInvMul threeCycleKernel 0 threeCycleA_finite
      (fun y ↦ threeCycleCost y.1 + threeCycleExt y.1) = 0 :=
    threeCycle_truncNuInvMul _
  have hkup : kappaUpper threeCycleKernel 0 threeCycleA_finite threeCycleA
      threeCycleCost threeCycleExt = 1 := by
    rw [kappaUpper_def, threeCycle_kappaLower_eq_zero, kappaDelta₁_def,
      threeCycle_truncNuInvMul, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one,
      hnorm, threeCycleExt_def]
    norm_num
  refine ⟨?_, ?_, hkup⟩
  · rw [hnu, hnorm, threeCycleCost_def]
    norm_num
  · rw [hnu, hnorm, threeCycleCost_def, threeCycle_cycleCost_zero]
    norm_num

/-- Counterexample demonstrating that omitting the direct exterior-exit contribution `h₂(z)` from
the mean return time upper bound yields `2 < 3` on `threeCycleKernel`, whereas `kappaUpperTime`
equals `3`. -/
theorem threeCycle_unadjusted_thm1_time_counterexample :
    let unadjustedUpperTime := 1 +
      truncNuInvMul threeCycleKernel 0 threeCycleA_finite (fun y ↦ 1 + threeCycleExt y.1) +
      ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
        truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
        kPrimeNorm 0 threeCycleA threeCycleA
          (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
            fun y ↦ 1 + threeCycleExt y.1)
    unadjustedUpperTime = 2 ∧
      ENNReal.ofReal unadjustedUpperTime < threeCycleKernel.meanReturnTime 0 ∧
      kappaUpperTime threeCycleKernel 0 threeCycleA_finite threeCycleA threeCycleExt = 3 := by
  have hnorm : kPrimeNorm 0 threeCycleA threeCycleA
      (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
        fun y ↦ 1 + threeCycleExt y.1) = 1 := by
    rw [threeCycle_kPrimeNorm, threeCycle_truncInvMulVec, threeCycleExt_def]
    simp [threeCycleInt]
  have hnu : truncNuInvMul threeCycleKernel 0 threeCycleA_finite
      (fun y ↦ 1 + threeCycleExt y.1) = 0 :=
    threeCycle_truncNuInvMul _
  have hkup :
      kappaUpperTime threeCycleKernel 0 threeCycleA_finite threeCycleA threeCycleExt = 3 := by
    rw [kappaUpperTime_def, threeCycle_kappaLowerTime_eq_one, kappaDelta₂_def,
      threeCycle_truncNuInvMul, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one,
      hnorm, threeCycleExt_def]
    norm_num
  refine ⟨?_, ?_, hkup⟩
  · rw [hnu, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one, hnorm]
    norm_num
  · rw [hnu, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one, hnorm,
      threeCycle_meanReturnTime_zero]
    norm_num

/-- Counterexample demonstrating that omitting `h₁(z)` and `h₂(z)` from the pointwise and
`ProbabilityTheory.weightedTVDist` ratio bounds yields `0` on `threeCycleKernel`, while both the
pointwise expectation error and `ProbabilityTheory.weightedTVDist` are at least `1 / 3`. -/
theorem threeCycle_unadjusted_eq220_thm2_counterexample :
    let d₁ := truncNuInvMul threeCycleKernel 0 threeCycleA_finite
        (truncRestrict 0 threeCycleA threeCycleExt) +
      ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
        truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
        kPrimeNorm 0 threeCycleA threeCycleA
          (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
            fun x ↦ threeCycleCost x.1 + threeCycleExt x.1)
    let d₂ := truncNuInvMul threeCycleKernel 0 threeCycleA_finite
        (truncRestrict 0 threeCycleA threeCycleExt) +
      ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
        truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
        kPrimeNorm 0 threeCycleA threeCycleA
          (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
            fun x ↦ 1 + threeCycleExt x.1)
    let unadjustedRatio :=
      (kappaLower threeCycleKernel 0 threeCycleA_finite threeCycleCost * d₂ +
          kappaLowerTime threeCycleKernel 0 threeCycleA_finite * d₁ + d₁ * d₂) /
        (kappaLowerTime threeCycleKernel 0 threeCycleA_finite *
          (kappaLowerTime threeCycleKernel 0 threeCycleA_finite + d₂))
    unadjustedRatio = 0 ∧
      |∑' x : Fin 3, threeCycleStatMeasure.real {x} * threeCycleCost x -
          ∑' x : Fin 3,
            (truncMeasure threeCycleKernel 0 threeCycleA_finite).real {x} *
              threeCycleCost x| = 1 / 3 ∧
      unadjustedRatio <
        |∑' x : Fin 3, threeCycleStatMeasure.real {x} * threeCycleCost x -
          ∑' x : Fin 3,
            (truncMeasure threeCycleKernel 0 threeCycleA_finite).real {x} *
              threeCycleCost x| ∧
      2 * unadjustedRatio <
        weightedTVDist threeCycleCost threeCycleStatMeasure
          (truncMeasure threeCycleKernel 0 threeCycleA_finite) := by
  have hnorm1 : kPrimeNorm 0 threeCycleA threeCycleA
      (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
        fun x ↦ threeCycleCost x.1 + threeCycleExt x.1) = 0 := by
    rw [threeCycle_kPrimeNorm, threeCycle_truncInvMulVec, threeCycleCost_def, threeCycleExt_def]
    simp [threeCycleInt]
  have hnorm2 : kPrimeNorm 0 threeCycleA threeCycleA
      (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
        fun x ↦ 1 + threeCycleExt x.1) = 1 := by
    rw [threeCycle_kPrimeNorm, threeCycle_truncInvMulVec, threeCycleExt_def]
    simp [threeCycleInt]
  have hnu : truncNuInvMul threeCycleKernel 0 threeCycleA_finite
      (truncRestrict 0 threeCycleA threeCycleExt) = 0 :=
    threeCycle_truncNuInvMul _
  have hpi : ∑' x : Fin 3, threeCycleStatMeasure.real {x} * threeCycleCost x = 1 / 3 := by
    rw [tsum_fintype, Fin.sum_univ_three]
    simp [threeCycleCost_def]
  have htrunc : ∑' x : Fin 3,
      (truncMeasure threeCycleKernel 0 threeCycleA_finite).real {x} * threeCycleCost x = 0 := by
    rw [truncMeasure_expectation_eq_ratio threeCycleKernel threeCycleA_finite
      (by simp [threeCycleA]) threeCycleCost, threeCycle_kappaLower_eq_zero, zero_div]
  have hdiff : |∑' x : Fin 3, threeCycleStatMeasure.real {x} * threeCycleCost x -
      ∑' x : Fin 3, (truncMeasure threeCycleKernel 0 threeCycleA_finite).real {x} *
        threeCycleCost x| = 1 / 3 := by
    rw [hpi, htrunc, sub_zero, abs_of_nonneg (by norm_num)]
  have hW₁ : Integrable threeCycleCost threeCycleStatMeasure := by
    rw [← Measure.sum_smul_dirac threeCycleStatMeasure]
    exact integrable_sum_dirac (fun x ↦ measure_ne_top _ {x}) Summable.of_finite
  have _ : IsProbabilityMeasure (truncMeasure threeCycleKernel 0 threeCycleA_finite) :=
    isProbabilityMeasure_truncMeasure threeCycleKernel 0 threeCycleA_finite
  have hW₂ : Integrable threeCycleCost (truncMeasure threeCycleKernel 0 threeCycleA_finite) := by
    rw [← Measure.sum_smul_dirac (truncMeasure threeCycleKernel 0 threeCycleA_finite)]
    exact integrable_sum_dirac (fun x ↦ measure_ne_top _ {x}) Summable.of_finite
  have hbd := abs_integral_sub_le_weightedTVDist hW₁ hW₂
    (measurable_of_countable threeCycleCost)
    (fun x ↦ (abs_of_nonneg (threeCycle_isLyapunovAdmissible.nonneg_cost x)).le)
  rw [integral_countable hW₁, integral_countable hW₂] at hbd
  simp only [smul_eq_mul] at hbd
  have htv : 1 / 3 ≤ weightedTVDist threeCycleCost threeCycleStatMeasure
      (truncMeasure threeCycleKernel 0 threeCycleA_finite) :=
    hdiff ▸ hbd
  have hratio0 : (kappaLower threeCycleKernel 0 threeCycleA_finite threeCycleCost * (0 + 1 * 1) +
      kappaLowerTime threeCycleKernel 0 threeCycleA_finite * (0 + 1 * 0) +
      (0 + 1 * 0) * (0 + 1 * 1)) /
      (kappaLowerTime threeCycleKernel 0 threeCycleA_finite *
        (kappaLowerTime threeCycleKernel 0 threeCycleA_finite + (0 + 1 * 1))) = 0 := by
    rw [threeCycle_kappaLower_eq_zero, threeCycle_kappaLowerTime_eq_one]
    norm_num
  refine ⟨?_, hdiff, ?_, ?_⟩
  · simpa only [hnu, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one,
      hnorm1, hnorm2, sub_zero, div_one] using hratio0
  · rw [show (kappaLower threeCycleKernel 0 threeCycleA_finite threeCycleCost *
        (truncNuInvMul threeCycleKernel 0 threeCycleA_finite
          (truncRestrict 0 threeCycleA threeCycleExt) +
          ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
            truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
            kPrimeNorm 0 threeCycleA threeCycleA
              (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
                fun x ↦ 1 + threeCycleExt x.1)) +
        kappaLowerTime threeCycleKernel 0 threeCycleA_finite *
          (truncNuInvMul threeCycleKernel 0 threeCycleA_finite
            (truncRestrict 0 threeCycleA threeCycleExt) +
            ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
              truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
              kPrimeNorm 0 threeCycleA threeCycleA
                (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
                  fun x ↦ threeCycleCost x.1 + threeCycleExt x.1)) +
        (truncNuInvMul threeCycleKernel 0 threeCycleA_finite
          (truncRestrict 0 threeCycleA threeCycleExt) +
          ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
            truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
            kPrimeNorm 0 threeCycleA threeCycleA
              (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
                fun x ↦ threeCycleCost x.1 + threeCycleExt x.1)) *
          (truncNuInvMul threeCycleKernel 0 threeCycleA_finite
            (truncRestrict 0 threeCycleA threeCycleExt) +
            ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
              truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
              kPrimeNorm 0 threeCycleA threeCycleA
                (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
                  fun x ↦ 1 + threeCycleExt x.1))) /
        (kappaLowerTime threeCycleKernel 0 threeCycleA_finite *
          (kappaLowerTime threeCycleKernel 0 threeCycleA_finite +
            (truncNuInvMul threeCycleKernel 0 threeCycleA_finite
              (truncRestrict 0 threeCycleA threeCycleExt) +
              ((1 - truncBeta threeCycleKernel 0 threeCycleA_finite) /
                truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA) *
                kPrimeNorm 0 threeCycleA threeCycleA
                  (truncInvMulVec threeCycleKernel 0 threeCycleA_finite
                    fun x ↦ 1 + threeCycleExt x.1)))) = 0 by
      simpa only [hnu, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one,
        hnorm1, hnorm2, sub_zero, div_one] using hratio0, hdiff]
    norm_num
  · refine lt_of_lt_of_le ?_ htv
    simp only [hnu, threeCycle_truncBeta_eq_zero, threeCycle_truncDelta_eq_one,
      hnorm1, hnorm2, sub_zero, div_one]
    rw [hratio0]
    norm_num

/-- Verification that the repaired cycle cost, mean return time, pointwise error, and
`ProbabilityTheory.weightedTVDist` bounds hold cleanly on `threeCycleKernel`. -/
theorem threeCycle_repaired_bounds_hold :
    ∫⁻ ω, cycleCostSum 0 threeCycleCost ω ∂markovChainLaw (Measure.dirac 0) threeCycleKernel ≤
        ENNReal.ofReal (kappaUpper threeCycleKernel 0 threeCycleA_finite threeCycleA
          threeCycleCost threeCycleExt) ∧
      threeCycleKernel.meanReturnTime 0 ≤
        ENNReal.ofReal (kappaUpperTime threeCycleKernel 0 threeCycleA_finite threeCycleA
          threeCycleExt) ∧
      |∑' x : Fin 3, threeCycleStatMeasure.real {x} * threeCycleCost x -
          ∑' x : Fin 3,
            (truncMeasure threeCycleKernel 0 threeCycleA_finite).real {x} *
              threeCycleCost x| ≤
        errorRatioBound threeCycleKernel 0 threeCycleA_finite threeCycleA
          threeCycleCost threeCycleExt threeCycleExt ∧
      weightedTVDist threeCycleCost threeCycleStatMeasure
          (truncMeasure threeCycleKernel 0 threeCycleA_finite) ≤
        2 * errorRatioBound threeCycleKernel 0 threeCycleA_finite threeCycleA
          threeCycleCost threeCycleExt threeCycleExt := by
  have hδ : 0 < truncDelta threeCycleKernel 0 threeCycleA_finite threeCycleA := by
    rw [threeCycle_truncDelta_eq_one]; exact zero_lt_one
  exact ⟨thm1_cycle_cost_upper_bound threeCycleKernel threeCycle_isLyapunovAdmissible hδ,
    thm1_cycle_time_upper_bound threeCycleKernel threeCycle_isLyapunovAdmissible hδ,
    eq220_pointwise_error_bound threeCycleKernel threeCycle_isLyapunovAdmissible hδ
      invariant_threeCycleStatMeasure,
    thm2_weightedTVDist_bound threeCycleKernel threeCycle_isLyapunovAdmissible hδ
      invariant_threeCycleStatMeasure⟩

end Papers.arxiv_2505_03157
