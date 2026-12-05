module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23188.SIRDAlgorithm
public import Papers.arxiv_2512_23188.SIRDStability

/-!
# Concrete Contraction Convergence and Finite Termination for the SIRD Discrete Algorithm

Forward invariance of `discreteSIRDAlgoDomain`, stepwise Lipschitz stability, discrete Grönwall
sweep bounds, contraction of `algoVaccSIRDStep`, fixed-point uniqueness, finite termination,
Euler consistency with terminal mortality value `u_N^k = sirdTerminalValue P k`, and a calibrated
positive-mortality `N = 2`, `V = 1`, `M = 162` witness for the discrete SIRD forward-backward
algorithm (`\label{algo:vacc}`, `arXiv:2512.23188` SI Section 3, lines 671--698; SI Section 6,
lines 955, 958; and Assumption `\label{assu:fbode}` with `\bar{\lambda} <= 1`).

## Main declarations

* `discreteSIRDAlgoDomain`, `isClosed_discreteSIRDAlgoDomain`,
  `nonempty_discreteSIRDAlgoDomain`, `discreteSIRDAlgoValueBound`, `discreteSIRDAlgoCFL`,
  `discreteSIRDForwardLip`, `discreteSIRDAlphaSLip`, `discreteSIRDNuLip`,
  `discreteSIRDForwardPerturb`, `discreteSIRDBackwardPerturb`, `discreteSIRDAlgoSweepCoeff`:
  invariant SIRD grid domain, a priori terminal-cost-adjusted value bound, uniform CFL
  condition, and sweep contraction coefficient.
* `mapsTo_algoVaccSIRDStep`, `abs_sirdDiscreteAggregateZ_sub_le`,
  `abs_sirdDiscreteOptAlphaS_sub_le`, `abs_sirdDiscreteOptNuBounded_sub_le`,
  `norm_algoVaccSIRDStep_fst_sub_le`, `norm_algoVaccSIRDStep_snd_sub_le`,
  `dist_algoVaccSIRDStep_le`: CFL forward invariance, forward/backward discrete Grönwall
  stability, and full-step contraction bound.
* `existsUnique_fixedPoint_algoVaccSIRDStep`,
  `existsUnique_fixedPoint_algoVaccSIRDStep_of_boundedPolicy`,
  `algoVaccSIRDStep_finite_termination`, `fixedPoint_algoVaccSIRDStep_euler_equations`,
  `calibratedSIRDParams_algoVaccSIRDStep_convergence`: fixed-point convergence, finite
  termination, Euler consistency, and calibrated positive-mortality witness.

## Source correspondence

* SI Section 3 (`\label{subsec:alg}`, lines 671--698), SI Section 6
  (lines 955, 958: SIRD extension of `\label{algo:vacc}`), & `\label{assu:fbode}` (with
  `\bar{\lambda} <= 1`) of `arXiv:2512.23188`: `mapsTo_algoVaccSIRDStep`,
  `existsUnique_fixedPoint_algoVaccSIRDStep`,
  `existsUnique_fixedPoint_algoVaccSIRDStep_of_boundedPolicy`,
  `algoVaccSIRDStep_finite_termination`, `fixedPoint_algoVaccSIRDStep_euler_equations`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23188

open Filter Set
open scoped BigOperators Topology

/-! ### 1. Invariant SIRD Domain, CFL Condition, and Contraction Constants -/

/-- Closed invariant state-value domain for the discrete SIRD forward-backward iteration. -/
def discreteSIRDAlgoDomain (N : ℕ) (M : ℝ) : Set (DiscreteSIRDState N) :=
  {x | (∀ k n, x.1 k n ∈ ODE.massSimplex SIRDState 1) ∧ (∀ k n, ‖x.2 k n‖ ≤ M)}
lemma discreteSIRDAlgoDomain_def (N : ℕ) (M : ℝ) : discreteSIRDAlgoDomain N M =
    {x | (∀ k n, x.1 k n ∈ ODE.massSimplex SIRDState 1) ∧ (∀ k n, ‖x.2 k n‖ ≤ M)} := by rfl
/-- Membership characterization of `discreteSIRDAlgoDomain`. -/
@[simp, grind =] theorem discreteSIRDAlgoDomain_iff (N : ℕ) (M : ℝ) (x : DiscreteSIRDState N) :
    x ∈ discreteSIRDAlgoDomain N M ↔
      (∀ k n, x.1 k n ∈ ODE.massSimplex SIRDState 1) ∧ (∀ k n, ‖x.2 k n‖ ≤ M) := by rfl

/-- `discreteSIRDAlgoDomain N M` is closed in `DiscreteSIRDState N`. -/
theorem isClosed_discreteSIRDAlgoDomain (N : ℕ) (M : ℝ) :
    IsClosed (discreteSIRDAlgoDomain N M) := by
  rw [show discreteSIRDAlgoDomain N M =
      (⋂ k, ⋂ n, (fun x : DiscreteSIRDState N ↦ x.1 k n) ⁻¹' ODE.massSimplex SIRDState 1) ∩
      (⋂ k, ⋂ n, {x : DiscreteSIRDState N | ‖x.2 k n‖ ≤ M}) from by ext; simp]
  exact (isClosed_iInter fun k ↦ isClosed_iInter fun n ↦
    (ODE.isClosed_massSimplex SIRDState 1).preimage (by fun_prop)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun n ↦ isClosed_le (by fun_prop) continuous_const)

/-- When `0 ≤ M` and `IsAdmissibleSIRDParams P`, `discreteSIRDAlgoDomain N M` is nonempty. -/
theorem nonempty_discreteSIRDAlgoDomain {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (N : ℕ) {M : ℝ} (hM : 0 ≤ M) : (discreteSIRDAlgoDomain N M).Nonempty :=
  ⟨(fun k _ ↦ P.p0SIRD k, fun _ _ ↦ 0), fun k _ ↦ hP.p0SIRD_mem k,
    fun _ _ ↦ by simpa using hM⟩

/-- Explicit discrete SIRD a priori value bound incorporating terminal mortality cost. -/
def discreteSIRDAlgoValueBound (P : SIRDParams) (N : ℕ) (dt V : ℝ) : ℝ :=
  2 * (maxDeathCost P + (N : ℝ) * dt * (maxCostWeight P.base * (1 + V ^ 2)))
lemma discreteSIRDAlgoValueBound_def (P : SIRDParams) (N : ℕ) (dt V : ℝ) :
    discreteSIRDAlgoValueBound P N dt V =
      2 * (maxDeathCost P + (N : ℝ) * dt * (maxCostWeight P.base * (1 + V ^ 2))) := by rfl

/-- Nonnegativity of `discreteSIRDAlgoValueBound` when `0 ≤ dt`. -/
theorem discreteSIRDAlgoValueBound_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (V : ℝ) : 0 ≤ discreteSIRDAlgoValueBound P N dt V := by
  rw [discreteSIRDAlgoValueBound_def]
  have := maxDeathCost_nonneg hP; have := maxCostWeight_pos hP.base_admissible; positivity

/-- Uniform CFL condition for explicit SIRD forward/backward Euler sweeps. -/
def discreteSIRDAlgoCFL (P : SIRDParams) (dt V : ℝ) : Prop :=
  dt * (maxBeta P.base + maxKappa P.base * V) ≤ 1 ∧ dt * maxGamma P.base ≤ 1 ∧
    dt * maxEta P.base ≤ 1
lemma discreteSIRDAlgoCFL_def (P : SIRDParams) (dt V : ℝ) : discreteSIRDAlgoCFL P dt V =
    (dt * (maxBeta P.base + maxKappa P.base * V) ≤ 1 ∧ dt * maxGamma P.base ≤ 1 ∧
      dt * maxEta P.base ≤ 1) := by rfl
/-- Equivalence unfolding `discreteSIRDAlgoCFL`. -/
@[simp, grind =] theorem discreteSIRDAlgoCFL_iff (P : SIRDParams) (dt V : ℝ) :
    discreteSIRDAlgoCFL P dt V ↔
      dt * (maxBeta P.base + maxKappa P.base * V) ≤ 1 ∧ dt * maxGamma P.base ≤ 1 ∧
      dt * maxEta P.base ≤ 1 := by rfl

/-- Spatial Lipschitz constant for controlled SIRD forward drift on `ODE.boxCube SIRDState 0 1`.
-/
def discreteSIRDForwardLip (P : SIRDParams) (V : ℝ) : ℝ :=
  2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V)
lemma discreteSIRDForwardLip_def (P : SIRDParams) (V : ℝ) :
    discreteSIRDForwardLip P V =
      2 * (maxBeta P.base + maxGamma P.base + maxEta P.base + maxKappa P.base * V) := by rfl

private lemma discreteSIRDForwardLip_pos {P : SIRDParams} (hP : IsAdmissibleSIRDParams P) {V : ℝ}
    (hV : 0 ≤ V) : 0 < discreteSIRDForwardLip P V := by
  rw [discreteSIRDForwardLip_def]
  linarith [maxBeta_pos hP.base_admissible, maxGamma_pos hP.base_admissible,
    maxEta_nonneg hP.base_admissible, mul_nonneg (maxKappa_nonneg hP.base_admissible) hV]

/-- Lipschitz factor for `sirdDiscreteOptAlphaS` wrt `dist x₁ x₂` on `discreteSIRDAlgoDomain`. -/
noncomputable def discreteSIRDAlphaSLip (P : SIRDParams) (M : ℝ) : ℝ :=
  maxBeta P.base / minCostWeight P.base * (1 + 6 * maxWeightMass P.base * max M 0)
lemma discreteSIRDAlphaSLip_def (P : SIRDParams) (M : ℝ) : discreteSIRDAlphaSLip P M =
    maxBeta P.base / minCostWeight P.base * (1 + 6 * maxWeightMass P.base * max M 0) := by rfl

/-- Lipschitz factor for `sirdDiscreteOptNuBounded` wrt `dist x₁ x₂`. -/
noncomputable def discreteSIRDNuLip (P : SIRDParams) : ℝ :=
  maxKappa P.base / minCostWeight P.base
lemma discreteSIRDNuLip_def (P : SIRDParams) :
    discreteSIRDNuLip P = maxKappa P.base / minCostWeight P.base := by rfl

/-- Forward Euler SIRD step perturbation constant wrt `dist x₁ x₂`. -/
noncomputable def discreteSIRDForwardPerturb (P : SIRDParams) (M : ℝ) : ℝ :=
  2 * (maxBeta P.base * (6 * maxWeightMass P.base + discreteSIRDAlphaSLip P M) +
    maxKappa P.base * discreteSIRDNuLip P)
lemma discreteSIRDForwardPerturb_def (P : SIRDParams) (M : ℝ) : discreteSIRDForwardPerturb P M =
    2 * (maxBeta P.base * (6 * maxWeightMass P.base + discreteSIRDAlphaSLip P M) +
      maxKappa P.base * discreteSIRDNuLip P) := by rfl

/-- Backward Euler SIRD step perturbation constant wrt `dist x₁ x₂`. -/
noncomputable def discreteSIRDBackwardPerturb (P : SIRDParams) (V M : ℝ) : ℝ :=
  2 * maxBeta P.base * max M 0 * (6 * maxWeightMass P.base + discreteSIRDAlphaSLip P M) +
    2 * maxCostWeight P.base * discreteSIRDAlphaSLip P M +
    2 * (maxKappa P.base * max M 0 + maxCostWeight P.base * V) * discreteSIRDNuLip P
lemma discreteSIRDBackwardPerturb_def (P : SIRDParams) (V M : ℝ) :
    discreteSIRDBackwardPerturb P V M =
      2 * maxBeta P.base * max M 0 * (6 * maxWeightMass P.base + discreteSIRDAlphaSLip P M) +
        2 * maxCostWeight P.base * discreteSIRDAlphaSLip P M +
        2 * (maxKappa P.base * max M 0 + maxCostWeight P.base * V) *
          discreteSIRDNuLip P := by rfl

private lemma discreteSIRDPerturb_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {V : ℝ} (hV : 0 ≤ V) (M : ℝ) :
    0 ≤ discreteSIRDForwardPerturb P M ∧ 0 ≤ discreteSIRDBackwardPerturb P V M := by
  have := maxBeta_pos hP.base_admissible; have := maxWeightMass_nonneg hP.base_admissible
  have := maxKappa_nonneg hP.base_admissible; have := minCostWeight_pos hP.base_admissible
  have := maxCostWeight_pos hP.base_admissible
  rw [discreteSIRDForwardPerturb_def, discreteSIRDBackwardPerturb_def, discreteSIRDAlphaSLip_def,
    discreteSIRDNuLip_def]
  exact ⟨by positivity, by positivity⟩

/-- Explicit SIRD sweep contraction coefficient `discreteSIRDAlgoSweepCoeff P V T_max M`. -/
noncomputable def discreteSIRDAlgoSweepCoeff (P : SIRDParams) (V T_max M : ℝ) : ℝ :=
  max (discreteSIRDForwardPerturb P M * Real.exp (T_max * discreteSIRDForwardLip P V))
    (discreteSIRDBackwardPerturb P V M * Real.exp (T_max * sirdHJBDriftLip P V))
lemma discreteSIRDAlgoSweepCoeff_def (P : SIRDParams) (V T_max M : ℝ) :
    discreteSIRDAlgoSweepCoeff P V T_max M =
      max (discreteSIRDForwardPerturb P M * Real.exp (T_max * discreteSIRDForwardLip P V))
        (discreteSIRDBackwardPerturb P V M * Real.exp (T_max * sirdHJBDriftLip P V)) := by rfl

/-- Nonnegativity of `discreteSIRDAlgoSweepCoeff`. -/
theorem discreteSIRDAlgoSweepCoeff_nonneg {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (V T_max M : ℝ) : 0 ≤ discreteSIRDAlgoSweepCoeff P V T_max M := by
  rw [discreteSIRDAlgoSweepCoeff_def]
  exact le_max_of_le_left
    (mul_nonneg (discreteSIRDPerturb_nonneg hP zero_le_one M).1 (Real.exp_pos _).le)

/-! ### 2. Forward Invariance of `discreteSIRDAlgoDomain` under `algoVaccSIRDStep` -/

private lemma sird_cNu_le_maxCostWeight (P : SIRDParams) (k : PopulationGroup) :
    P.base.cNu k ≤ maxCostWeight P.base := by
  rw [maxCostWeight_def]
  exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Finset.le_sup'
    (fun j ↦ max (P.base.cLam j) (max (P.base.cNu j) (P.base.cI j))) (Finset.mem_univ k))

private lemma sird_gridTime_mem_Icc_of_le {N : ℕ} {dt T : ℝ} (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (n : Fin (N + 1)) : gridTime dt n.1 ∈ Icc (0 : ℝ) T :=
  ⟨gridTime_nonneg hdt n.1, (gridTime_le hdt (Nat.lt_succ_iff.mp n.2)).trans hNdt⟩

private lemma sird_dZ_mem_Icc {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T dt M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) {x : DiscreteSIRDState N} (hx : x ∈ discreteSIRDAlgoDomain N M)
    (k : PopulationGroup) (n : Fin (N + 1)) :
    sirdDiscreteAggregateZ P lam dt (fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0) k
      n.1 ∈ Icc (0 : ℝ) 1 := by
  have hmem l :
      (if h : n.1 < N + 1 then x.1 l ⟨n.1, h⟩ else 0) ∈ ODE.massSimplex SIRDState 1 := by
    split_ifs with h; exacts [hx.1 l ⟨n.1, h⟩, absurd n.2 h]
  have hgn := sird_gridTime_mem_Icc_of_le hdt hNdt n
  exact ⟨sirdDiscreteAggregateZ_nonneg hP hlam k hgn fun l ↦ (hmem l).1 .I,
    sirdDiscreteAggregateZ_le_one hP hlam k hgn hmem⟩

private lemma pointwiseCFL_of_discreteSIRDAlgoCFL {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (k : PopulationGroup) {dt V z aS nu : ℝ} (hdt : 0 ≤ dt) (hcfl : discreteSIRDAlgoCFL P dt V)
    (hz : z ∈ Icc (0 : ℝ) 1) (ha : aS ∈ Icc (0 : ℝ) 1) (hnu : nu ∈ Icc (0 : ℝ) V) :
    dt * (P.base.beta k * aS * z + P.base.kappa k * nu) ≤ 1 ∧
      dt * P.base.gamma k ≤ 1 ∧ dt * P.base.eta k ≤ 1 := by
  have h1 := (mul_le_of_le_one_right (mul_nonneg (hP.base_admissible.beta_nonneg k) ha.1)
    hz.2).trans ((mul_le_of_le_one_right (hP.base_admissible.beta_nonneg k) ha.2).trans
    (le_maxBeta P.base k))
  have h2 := mul_le_mul (le_maxKappa P.base k) hnu.2 hnu.1 (maxKappa_nonneg hP.base_admissible)
  rw [discreteSIRDAlgoCFL_iff] at hcfl
  exact ⟨(mul_le_mul_of_nonneg_left (add_le_add h1 h2) hdt).trans hcfl.1,
    (mul_le_mul_of_nonneg_left (le_maxGamma P.base k) hdt).trans hcfl.2.1,
    (mul_le_mul_of_nonneg_left (le_maxEta P.base k) hdt).trans hcfl.2.2⟩

/-- Forward invariance of `discreteSIRDAlgoDomain N M` under CFL and value bounds. -/
theorem mapsTo_algoVaccSIRDStep {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) (hcfl : discreteSIRDAlgoCFL P dt V)
    (hM : discreteSIRDAlgoValueBound P N dt V ≤ M) :
    MapsTo (algoVaccSIRDStep N P lam dt hV) (discreteSIRDAlgoDomain N M)
      (discreteSIRDAlgoDomain N M) := by
  intro x hx
  let pNat := fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0
  let z k (n : Fin (N + 1)) := sirdDiscreteAggregateZ P lam dt pNat k n.1
  let aS k n := sirdDiscreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x.2 k n)
  let nu k n := sirdDiscreteOptNuBounded P k hV (x.2 k n)
  have hz k n := sird_dZ_mem_Icc hP hlam hdt hNdt hx k n
  have ha k n := sirdDiscreteOptAlphaS_mem_Icc P lam k (gridTime dt n.1) (z k n) (x.2 k n)
  have hnu k n := sirdDiscreteOptNuBounded_mem_Icc P k hV (x.2 k n)
  have hcfl_k k n :=
    pointwiseCFL_of_discreteSIRDAlgoCFL hP k hdt hcfl (hz k n) (ha k n) (hnu k n)
  refine ⟨fun k n ↦ ?_, fun k n ↦ ?_⟩
  · rw [algoVaccSIRDStep_fst]
    exact eulerForwardSIRDSweep_mem_massSimplex hP k hdt (fun m ↦ (hz k m).1)
      (fun m ↦ (ha k m).1) (fun m ↦ (hnu k m).1) (hcfl_k k) n
  · have hcw := maxCostWeight_pos hP.base_admissible
    have hC (m : Fin (N + 1)) :
        max (sirdRunningCost P lam k (gridTime dt m.1) .S (aS k m) (nu k m)) (P.base.cI k) ≤
          maxCostWeight P.base * (1 + V ^ 2) := by
      have hd := desiredSocialization_mem_Icc hP.base_admissible hlam k .S
        (sird_gridTime_mem_Icc_of_le hdt hNdt m)
      have hsq1 : (desiredSocialization P.base lam k .S (gridTime dt m.1) - aS k m) ^ 2 ≤ 1 := by
        rw [← sq_abs (desiredSocialization P.base lam k .S (gridTime dt m.1) - aS k m)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [hd.1, (ha k m).2], by linarith [hd.2, (ha k m).1]⟩) 2).trans_eq
          (one_pow 2)
      simp only [sirdRunningCost_apply, runningCost_S]
      have := mul_le_mul (cLam_le_maxCostWeight P.base k) hsq1 (sq_nonneg _) hcw.le
      have := mul_le_mul (sird_cNu_le_maxCostWeight P k)
        (pow_le_pow_left₀ (hnu k m).1 (hnu k m).2 2) (sq_nonneg _) hcw.le
      exact max_le (by linarith) ((cI_le_maxCostWeight P.base k).trans
        (le_mul_of_one_le_right hcw.le (by linarith [sq_nonneg V])))
    have hB0 : 0 ≤ maxDeathCost P + (N : ℝ) * dt * (maxCostWeight P.base * (1 + V ^ 2)) :=
      add_nonneg (maxDeathCost_nonneg hP) (by positivity)
    refine (sirdStateVec_norm_le_two_mul hB0 fun e ↦ ?_).trans
      (by simpa only [discreteSIRDAlgoValueBound_def] using hM)
    rw [algoVaccSIRDStep_snd]
    have hnn : 0 ≤ eulerBackwardSIRDSweep N P lam k dt (z k) (aS k) (nu k) n e :=
      eulerBackwardSIRDSweep_nonneg hP lam k hdt (fun m ↦ (hz k m).1) (fun m ↦ (ha k m).1)
        (fun m ↦ (hnu k m).1) (hcfl_k k) n e
    have hle : eulerBackwardSIRDSweep N P lam k dt (z k) (aS k) (nu k) n e ≤
        P.deathCost k + ((N - n.1 : ℕ) : ℝ) * dt * (maxCostWeight P.base * (1 + V ^ 2)) :=
      eulerBackwardSIRDSweep_le hP lam k hdt (fun m ↦ (hz k m).1) (fun m ↦ (ha k m).1)
        (fun m ↦ (hnu k m).1) (hcfl_k k) hC n e
    rw [abs_of_nonneg hnn]
    have hsub := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.sub_le N n.1))
      (mul_nonneg hdt (mul_nonneg hcw.le (add_nonneg zero_le_one (sq_nonneg V))))
    have hd_le := le_maxDeathCost P k
    linarith [show ((N - n.1 : ℕ) : ℝ) * dt * (maxCostWeight P.base * (1 + V ^ 2)) ≤
        (N : ℝ) * dt * (maxCostWeight P.base * (1 + V ^ 2)) from
      by simpa only [mul_assoc] using hsub]

/-! ### 3. Stepwise Lipschitz Stability and Forward/Backward Sweep Error Inductions -/

private lemma sird_dist_coord_apply_le {N : ℕ} (x₁ x₂ : DiscreteSIRDState N)
    (k : PopulationGroup) (n : Fin (N + 1)) :
    ‖x₁.1 k n - x₂.1 k n‖ ≤ dist x₁ x₂ ∧ ‖x₁.2 k n - x₂.2 k n‖ ≤ dist x₁ x₂ := by
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact ⟨((dist_le_pi_dist _ _ n).trans (dist_le_pi_dist _ _ k)).trans
      (by rw [Prod.dist_eq]; exact le_max_left _ _),
    ((dist_le_pi_dist _ _ n).trans (dist_le_pi_dist _ _ k)).trans
      (by rw [Prod.dist_eq]; exact le_max_right _ _)⟩

private lemma sird_abs_sub_apply_le_two_norm (v : SIRDStateVec) (e₁ e₂ : SIRDState) :
    |v e₁ - v e₂| ≤ 2 * ‖v‖ :=
  (abs_sub _ _).trans (by linarith [sirdStateVec_abs_apply_le v e₁, sirdStateVec_abs_apply_le v e₂])

/-- Stepwise Lipschitz stability of `sirdDiscreteAggregateZ` with respect to `dist x₁ x₂`. -/
theorem abs_sirdDiscreteAggregateZ_sub_le {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T dt : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (x₁ x₂ : DiscreteSIRDState N) (k : PopulationGroup)
    (n : Fin (N + 1)) :
    |sirdDiscreteAggregateZ P lam dt (fun l m ↦ if h : m < N + 1 then x₁.1 l ⟨m, h⟩ else 0) k n.1 -
      sirdDiscreteAggregateZ P lam dt (fun l m ↦ if h : m < N + 1 then x₂.1 l ⟨m, h⟩ else 0) k
        n.1| ≤ 6 * maxWeightMass P.base * dist x₁ x₂ := by
  have hgn := sird_gridTime_mem_Icc_of_le hdt hNdt n
  rw [sirdDiscreteAggregateZ_apply, sirdDiscreteAggregateZ_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
    maxWeightMass P.base * dist x₁ x₂) fun l _ ↦ ?_).trans_eq (by rw [sum_populationGroup]; ring))
  simp only [n.2, ↓reduceDIte]
  rw [show P.base.w k l * desiredSocialization P.base lam l .I (gridTime dt n.1) *
        x₁.1 l n .I * P.base.m l -
      P.base.w k l * desiredSocialization P.base lam l .I (gridTime dt n.1) *
        x₂.1 l n .I * P.base.m l =
      (P.base.w k l * P.base.m l) * desiredSocialization P.base lam l .I (gridTime dt n.1) *
        (x₁.1 l n - x₂.1 l n) .I by simp only [PiLp.sub_apply]; ring]
  have hd := desiredSocialization_mem_Icc hP.base_admissible hlam l .I hgn
  rw [abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg (hP.base_admissible.w_nonneg k l) (hP.base_admissible.m_nonneg l)),
    abs_of_nonneg hd.1]
  exact mul_le_mul ((mul_le_of_le_one_right
    (mul_nonneg (hP.base_admissible.w_nonneg k l) (hP.base_admissible.m_nonneg l)) hd.2).trans
    (w_mul_m_le_maxWeightMass P.base k l))
    ((sirdStateVec_abs_apply_le _ .I).trans (sird_dist_coord_apply_le x₁ x₂ l n).1) (abs_nonneg _)
    (maxWeightMass_nonneg hP.base_admissible)

/-- Stepwise Lipschitz stability of `sirdDiscreteOptAlphaS` in `(z, x.2)`. -/
theorem abs_sirdDiscreteOptAlphaS_sub_le {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    (lam : Policy) {M : ℝ} (k : PopulationGroup) (t : ℝ) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc (0 : ℝ) 1)
    {x₁ x₂ : DiscreteSIRDState N} (n : Fin (N + 1)) (hx₂ : ‖x₂.2 k n‖ ≤ M)
    (hz_diff : |z₁ - z₂| ≤ 6 * maxWeightMass P.base * dist x₁ x₂) :
    |sirdDiscreteOptAlphaS P lam k t z₁ (x₁.2 k n) -
      sirdDiscreteOptAlphaS P lam k t z₂ (x₂.2 k n)| ≤
      discreteSIRDAlphaSLip P M * dist x₁ x₂ := by
  have hmc := minCostWeight_pos hP.base_admissible
  have hbr : P.base.beta k / (2 * P.base.cLam k) ≤
      maxBeta P.base / (2 * minCostWeight P.base) :=
    div_le_div₀ (maxBeta_pos hP.base_admissible).le (le_maxBeta P.base k)
      (by linarith [hP.base_admissible.cLam_pos k])
      (by linarith [minCostWeight_le_cLam P.base k])
  have hz1_abs : |z₁| ≤ 1 := (abs_of_nonneg hz₁.1).symm ▸ hz₁.2
  have hc (e : SIRDState) : |x₁.2 k n e - x₂.2 k n e| ≤ dist x₁ x₂ :=
    (sirdStateVec_abs_apply_le (x₁.2 k n - x₂.2 k n) e).trans
      (sird_dist_coord_apply_le x₁ x₂ k n).2
  have hu2 : |x₂.2 k n .S| + |x₂.2 k n .I| ≤ 2 * max M 0 := by
    rw [max_eq_left ((norm_nonneg _).trans hx₂)]
    linarith [(sirdStateVec_abs_apply_le (x₂.2 k n) .S).trans hx₂,
      (sirdStateVec_abs_apply_le (x₂.2 k n) .I).trans hx₂]
  have := mul_le_mul hz1_abs (hc .S) (abs_nonneg _) zero_le_one
  have := mul_le_mul hz1_abs (hc .I) (abs_nonneg _) zero_le_one
  have := mul_le_mul hu2 hz_diff (abs_nonneg _) (by positivity)
  rw [sirdDiscreteOptAlphaS_eq_sirdOptAlphaS, sirdDiscreteOptAlphaS_eq_sirdOptAlphaS]
  refine (abs_sirdOptAlphaS_sub_le hP lam k t z₁ z₂ (x₁.2 k n) (x₂.2 k n)).trans
    ((mul_le_mul hbr (by linarith : |z₁| * |x₁.2 k n .S - x₂.2 k n .S| +
        |z₁| * |x₁.2 k n .I - x₂.2 k n .I| + (|x₂.2 k n .S| + |x₂.2 k n .I|) * |z₁ - z₂| ≤
      2 * (1 + 6 * maxWeightMass P.base * max M 0) * dist x₁ x₂) (by positivity)
      (div_nonneg (maxBeta_pos hP.base_admissible).le (by linarith))).trans_eq ?_)
  rw [discreteSIRDAlphaSLip_def]; field_simp [hmc.ne']

/-- Stepwise Lipschitz stability of `sirdDiscreteOptNuBounded` wrt `dist x₁ x₂`. -/
theorem abs_sirdDiscreteOptNuBounded_sub_le {N : ℕ} {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V)
    (x₁ x₂ : DiscreteSIRDState N) (n : Fin (N + 1)) :
    |sirdDiscreteOptNuBounded P k hV (x₁.2 k n) - sirdDiscreteOptNuBounded P k hV (x₂.2 k n)| ≤
      discreteSIRDNuLip P * dist x₁ x₂ := by
  have hmc := minCostWeight_pos hP.base_admissible
  have hkr : P.base.kappa k / (2 * P.base.cNu k) ≤
      maxKappa P.base / (2 * minCostWeight P.base) :=
    div_le_div₀ (maxKappa_nonneg hP.base_admissible) (le_maxKappa P.base k)
      (by linarith [hP.base_admissible.cNu_pos k]) (by linarith [minCostWeight_le_cNu P.base k])
  have hc (e : SIRDState) : |x₁.2 k n e - x₂.2 k n e| ≤ dist x₁ x₂ :=
    (sirdStateVec_abs_apply_le (x₁.2 k n - x₂.2 k n) e).trans
      (sird_dist_coord_apply_le x₁ x₂ k n).2
  rw [sirdDiscreteOptNuBounded_eq_sirdOptNuBounded, sirdDiscreteOptNuBounded_eq_sirdOptNuBounded]
  refine (abs_sirdOptNuBounded_sub_le hP k hV (x₁.2 k n) (x₂.2 k n)).trans
    ((mul_le_mul hkr (add_le_add (hc .S) (hc .R)) (by positivity)
      (div_nonneg (maxKappa_nonneg hP.base_admissible) (by linarith))).trans_eq ?_)
  rw [discreteSIRDNuLip_def]; field_simp [hmc.ne']; ring

private lemma sird_discrete_gronwall_fin_bound {N : ℕ} {dt L Δ : ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hΔ : 0 ≤ Δ) (u₁ u₂ : Fin (N + 1) → SIRDStateVec) (hu0 : u₁ 0 = u₂ 0)
    (hstep : ∀ (m : ℕ) (hm : m < N), ∃ D₁ D₂ : SIRDStateVec,
      u₁ ⟨m + 1, by omega⟩ - u₂ ⟨m + 1, by omega⟩ =
        (u₁ ⟨m, by omega⟩ - u₂ ⟨m, by omega⟩) + dt • D₁ + dt • D₂ ∧
      ‖D₁‖ ≤ L * ‖u₁ ⟨m, by omega⟩ - u₂ ⟨m, by omega⟩‖ ∧ ‖D₂‖ ≤ Δ)
    (n : Fin (N + 1)) : ‖u₁ n - u₂ n‖ ≤ (N : ℝ) * dt * Δ * Real.exp ((N : ℝ) * dt * L) := by
  have hdtL : 0 ≤ 1 + dt * L := by positivity
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      ‖u₁ ⟨k, by omega⟩ - u₂ ⟨k, by omega⟩‖ ≤ (k : ℝ) * dt * Δ * (1 + dt * L) ^ k := fun k hk ↦ by
    induction k with
    | zero => simp [show (⟨0, by omega⟩ : Fin (N + 1)) = 0 from rfl, hu0]
    | succ k ih =>
        obtain ⟨D₁, D₂, hsplit, hD1, hD2⟩ := hstep k hk
        have h1 := hsplit ▸ (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt] at h1
        have hpow1 : 1 ≤ (1 + dt * L) ^ (k + 1) := one_le_pow₀ (by linarith [mul_nonneg hdt hL])
        have hdtΔ : 0 ≤ dt * Δ := mul_nonneg hdt hΔ
        calc ‖u₁ ⟨k + 1, by omega⟩ - u₂ ⟨k + 1, by omega⟩‖
            ≤ (1 + dt * L) * ‖u₁ ⟨k, by omega⟩ - u₂ ⟨k, by omega⟩‖ + dt * Δ := by
              nlinarith [mul_le_mul_of_nonneg_left hD1 hdt, mul_le_mul_of_nonneg_left hD2 hdt]
          _ ≤ (1 + dt * L) * ((k : ℝ) * dt * Δ * (1 + dt * L) ^ k) + dt * Δ := by
              linarith [mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hdtL]
          _ = (k : ℝ) * dt * Δ * (1 + dt * L) ^ (k + 1) + dt * Δ * 1 := by ring
          _ ≤ (k : ℝ) * dt * Δ * (1 + dt * L) ^ (k + 1) + dt * Δ * (1 + dt * L) ^ (k + 1) := by
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * dt * Δ * (1 + dt * L) ^ (k + 1) := by push_cast; ring
  have hm : n.1 ≤ N := Nat.lt_succ_iff.mp n.2; have hmN : (n.1 : ℝ) ≤ N := Nat.cast_le.mpr hm
  have hpow : (1 + dt * L) ^ n.1 ≤ Real.exp ((n.1 : ℝ) * dt * L) := by
    simpa only [add_comm (dt * L) 1, ← Real.exp_nat_mul, ← mul_assoc] using pow_le_pow_left₀ hdtL
      (by linarith [Real.add_one_le_exp (dt * L)] : 1 + dt * L ≤ Real.exp (dt * L)) n.1
  exact ((hind n.1 hm).trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmN hdt) hΔ) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmN hdt) hL))
    (Real.exp_pos _).le (by positivity))

private lemma sird_abs_alpha_mul_z_sub_le {z₁ z₂ a₁ a₂ dz da : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) (hdz : |z₁ - z₂| ≤ dz) (hda : |a₁ - a₂| ≤ da) :
    |a₁ * z₁ - a₂ * z₂| ≤ dz + da := by
  rw [show a₁ * z₁ - a₂ * z₂ = a₁ * (z₁ - z₂) + (a₁ - a₂) * z₂ by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg ha₁.1, abs_of_nonneg hz₂.1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha₁.2).trans hdz)
    ((mul_le_of_le_one_right (abs_nonneg _) hz₂.2).trans hda)

private lemma norm_controlledSIRDDrift_sub_param_le {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (k : PopulationGroup) {z₁ z₂ a₁ a₂ nu₁ nu₂ dz da dnu : ℝ}
    (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) (hdz : |z₁ - z₂| ≤ dz)
    (hda : |a₁ - a₂| ≤ da) (hdnu : |nu₁ - nu₂| ≤ dnu) {q : SIRDStateVec}
    (hq : q ∈ ODE.massSimplex SIRDState 1) :
    ‖controlledSIRDDrift P k z₁ a₁ nu₁ q - controlledSIRDDrift P k z₂ a₂ nu₂ q‖ ≤
      2 * (maxBeta P.base * (dz + da) + maxKappa P.base * dnu) := by
  have hb := maxBeta_pos hP.base_admissible; have hk := maxKappa_nonneg hP.base_admissible
  have hdz0 : 0 ≤ dz := (abs_nonneg _).trans hdz; have hda0 : 0 ≤ da := (abs_nonneg _).trans hda
  have hdnu0 : 0 ≤ dnu := (abs_nonneg _).trans hdnu
  have hdaz := sird_abs_alpha_mul_z_sub_le ha₁ hz₂ hdz hda
  have hqS : |q .S| ≤ 1 := (abs_of_nonneg (hq.1 .S)).symm ▸ ODE.coord_le_of_mem_massSimplex hq .S
  have hB : |P.base.beta k * (a₁ * z₁ - a₂ * z₂) * q .S| ≤ maxBeta P.base * (dz + da) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k)]
    exact (mul_le_mul (mul_le_mul (le_maxBeta P.base k) hdaz (abs_nonneg _) hb.le) hqS
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hK : |P.base.kappa k * (nu₁ - nu₂) * q .S| ≤ maxKappa P.base * dnu := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hP.base_admissible.kappa_nonneg k)]
    exact (mul_le_mul (mul_le_mul (le_maxKappa P.base k) hdnu (abs_nonneg _) hk) hqS (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  refine sirdStateVec_norm_le_two_mul (by positivity) fun e ↦ ?_
  cases e <;> rw [PiLp.sub_apply] <;> simp only [controlledSIRDDrift_apply]
  · rw [show -(P.base.beta k * a₁ * z₁) * q .S - P.base.kappa k * nu₁ * q .S +
          P.base.eta k * q .R -
        (-(P.base.beta k * a₂ * z₂) * q .S - P.base.kappa k * nu₂ * q .S + P.base.eta k * q .R) =
        -(P.base.beta k * (a₁ * z₁ - a₂ * z₂) * q .S) -
          P.base.kappa k * (nu₁ - nu₂) * q .S by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  · rw [show P.base.beta k * a₁ * z₁ * q .S - P.base.gamma k * q .I -
        (P.base.beta k * a₂ * z₂ * q .S - P.base.gamma k * q .I) =
        P.base.beta k * (a₁ * z₁ - a₂ * z₂) * q .S by ring]
    linarith [mul_nonneg hk hdnu0]
  · rw [show (1 - P.rho k) * P.base.gamma k * q .I + P.base.kappa k * nu₁ * q .S -
          P.base.eta k * q .R -
        ((1 - P.rho k) * P.base.gamma k * q .I + P.base.kappa k * nu₂ * q .S -
          P.base.eta k * q .R) =
        P.base.kappa k * (nu₁ - nu₂) * q .S by ring]
    linarith [mul_nonneg hb.le (add_nonneg hdz0 hda0)]
  · rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hb.le (add_nonneg hdz0 hda0)) (mul_nonneg hk hdnu0)

private lemma sird_stepwise_sweep_diffs {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) {x₁ x₂ : DiscreteSIRDState N}
    (hx₁ : x₁ ∈ discreteSIRDAlgoDomain N M) (hx₂ : x₂ ∈ discreteSIRDAlgoDomain N M)
    (k : PopulationGroup) (m : Fin (N + 1)) :
    let pNat (x : DiscreteSIRDState N) l r := if h : r < N + 1 then x.1 l ⟨r, h⟩ else 0
    let z (x : DiscreteSIRDState N) := sirdDiscreteAggregateZ P lam dt (pNat x) k m.1
    let aS (x : DiscreteSIRDState N) :=
      sirdDiscreteOptAlphaS P lam k (gridTime dt m.1) (z x) (x.2 k m)
    let nu (x : DiscreteSIRDState N) := sirdDiscreteOptNuBounded P k hV (x.2 k m)
    (z x₁ ∈ Icc (0 : ℝ) 1 ∧ z x₂ ∈ Icc (0 : ℝ) 1) ∧
    (aS x₁ ∈ Icc (0 : ℝ) 1 ∧ aS x₂ ∈ Icc (0 : ℝ) 1) ∧
    (nu x₁ ∈ Icc (0 : ℝ) V ∧ nu x₂ ∈ Icc (0 : ℝ) V) ∧
    |z x₁ - z x₂| ≤ 6 * maxWeightMass P.base * dist x₁ x₂ ∧
    |aS x₁ - aS x₂| ≤ discreteSIRDAlphaSLip P M * dist x₁ x₂ ∧
    |nu x₁ - nu x₂| ≤ discreteSIRDNuLip P * dist x₁ x₂ := by
  have hz₁ := sird_dZ_mem_Icc hP hlam hdt hNdt hx₁ k m
  have hz₂ := sird_dZ_mem_Icc hP hlam hdt hNdt hx₂ k m
  have hzd := abs_sirdDiscreteAggregateZ_sub_le hP hlam hdt hNdt x₁ x₂ k m
  exact ⟨⟨hz₁, hz₂⟩, ⟨sirdDiscreteOptAlphaS_mem_Icc _ _ _ _ _ _,
      sirdDiscreteOptAlphaS_mem_Icc _ _ _ _ _ _⟩,
    ⟨sirdDiscreteOptNuBounded_mem_Icc _ _ _ _, sirdDiscreteOptNuBounded_mem_Icc _ _ _ _⟩, hzd,
    abs_sirdDiscreteOptAlphaS_sub_le hP lam k (gridTime dt m.1) hz₁ m (hx₂.2 k m) hzd,
    abs_sirdDiscreteOptNuBounded_sub_le hP k hV x₁ x₂ m⟩

/-- Forward SIRD sweep error induction on `discreteSIRDAlgoDomain N M`. -/
theorem norm_algoVaccSIRDStep_fst_sub_le {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) (hcfl : discreteSIRDAlgoCFL P dt V)
    {x₁ x₂ : DiscreteSIRDState N} (hx₁ : x₁ ∈ discreteSIRDAlgoDomain N M)
    (hx₂ : x₂ ∈ discreteSIRDAlgoDomain N M) (k : PopulationGroup) (n : Fin (N + 1)) :
    ‖(algoVaccSIRDStep N P lam dt hV x₁).1 k n - (algoVaccSIRDStep N P lam dt hV x₂).1 k n‖ ≤
      (N : ℝ) * dt * discreteSIRDForwardPerturb P M *
        Real.exp ((N : ℝ) * dt * discreteSIRDForwardLip P V) * dist x₁ x₂ := by
  let z (x : DiscreteSIRDState N) (m : Fin (N + 1)) := sirdDiscreteAggregateZ P lam dt
    (fun j r ↦ if h : r < N + 1 then x.1 j ⟨r, h⟩ else 0) k m.1
  let aS (x : DiscreteSIRDState N) m :=
    sirdDiscreteOptAlphaS P lam k (gridTime dt m.1) (z x m) (x.2 k m)
  let nu (x : DiscreteSIRDState N) m := sirdDiscreteOptNuBounded P k hV (x.2 k m)
  let p (x : DiscreteSIRDState N) := eulerForwardSIRDSweep N P k dt (z x) (aS x) (nu x)
  have hpmem x (hx : x ∈ discreteSIRDAlgoDomain N M) m :=
    eulerForwardSIRDSweep_mem_massSimplex hP k hdt
      (fun r ↦ (sird_dZ_mem_Icc hP hlam hdt hNdt hx k r).1)
      (fun r ↦ (sirdDiscreteOptAlphaS_mem_Icc P lam k (gridTime dt r.1) (z x r) (x.2 k r)).1)
      (fun r ↦ (sirdDiscreteOptNuBounded_mem_Icc P k hV (x.2 k r)).1)
      (fun r ↦ pointwiseCFL_of_discreteSIRDAlgoCFL hP k hdt hcfl
        (sird_dZ_mem_Icc hP hlam hdt hNdt hx k r)
        (sirdDiscreteOptAlphaS_mem_Icc P lam k (gridTime dt r.1) (z x r) (x.2 k r))
        (sirdDiscreteOptNuBounded_mem_Icc P k hV (x.2 k r))) m
  let L_p := discreteSIRDForwardLip P V; let Δ := discreteSIRDForwardPerturb P M * dist x₁ x₂
  have hLp : 0 ≤ L_p := (discreteSIRDForwardLip_pos hP hV).le
  have hΔ : 0 ≤ Δ := mul_nonneg (discreteSIRDPerturb_nonneg hP hV M).1 dist_nonneg
  have hstep : ∀ (m : ℕ) (hm : m < N), ∃ D₁ D₂ : SIRDStateVec,
      p x₁ ⟨m + 1, by omega⟩ - p x₂ ⟨m + 1, by omega⟩ =
        (p x₁ ⟨m, by omega⟩ - p x₂ ⟨m, by omega⟩) + dt • D₁ + dt • D₂ ∧
      ‖D₁‖ ≤ L_p * ‖p x₁ ⟨m, by omega⟩ - p x₂ ⟨m, by omega⟩‖ ∧ ‖D₂‖ ≤ Δ := by
    intro m hm; let mFin : Fin (N + 1) := ⟨m, by omega⟩
    obtain ⟨hz, ha, hnu, hzd, had, hnud⟩ :=
      sird_stepwise_sweep_diffs hP hlam hdt hNdt hV hx₁ hx₂ k mFin
    have hlip := (lipschitzOnWith_controlledSIRDDrift hP k hV hz.1 ha.1 hnu.1).dist_le_mul
      (p x₁ mFin) (ODE.massSimplex_subset_boxCube SIRDState 1 (hpmem x₁ hx₁ mFin))
      (p x₂ mFin) (ODE.massSimplex_subset_boxCube SIRDState 1 (hpmem x₂ hx₂ mFin))
    rw [Real.coe_toNNReal _ (by rw [← discreteSIRDForwardLip_def]; exact hLp),
      dist_eq_norm, dist_eq_norm, ← discreteSIRDForwardLip_def] at hlip
    refine ⟨_, _, ?_, hlip, (norm_controlledSIRDDrift_sub_param_le hP k ha.1 hz.2 hzd had hnud
        (hpmem x₂ hx₂ mFin)).trans_eq
      (by dsimp only [Δ]; rw [discreteSIRDForwardPerturb_def]; ring)⟩
    dsimp only [p]; rw [eulerForwardSIRDSweep_succ N P k dt _ _ _ hm,
      eulerForwardSIRDSweep_succ N P k dt _ _ _ hm]
    ext e; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      eulerForwardSIRDStep_apply]; ring
  rw [algoVaccSIRDStep_fst, algoVaccSIRDStep_fst]
  exact (sird_discrete_gronwall_fin_bound hdt hLp hΔ (p x₁) (p x₂)
    ((eulerForwardSIRDSweep_zero _ _ _ _ _ _ _).trans
      (eulerForwardSIRDSweep_zero _ _ _ _ _ _ _).symm) hstep n).trans_eq
    (by dsimp only [L_p, Δ]; ring)

private noncomputable def sirdBackwardStepDrift (P : SIRDParams) (lam : Policy)
    (k : PopulationGroup) (t z aS nu : ℝ) (u : SIRDStateVec) : SIRDStateVec :=
  WithLp.toLp 2 fun e ↦ match e with
    | .S => P.base.beta k * aS * z * (u .I - u .S) + P.base.kappa k * nu * (u .R - u .S) +
        P.base.cLam k * (desiredSocialization P.base lam k .S t - aS) ^ 2 + P.base.cNu k * nu ^ 2
    | .I => (1 - P.rho k) * P.base.gamma k * (u .R - u .I) +
        P.rho k * P.base.gamma k * (u .D - u .I) + P.base.cI k
    | .R => P.base.eta k * (u .S - u .R)
    | .D => 0

private lemma eulerBackwardSIRDStep_eq_add_smul (P : SIRDParams) (lam : Policy)
    (k : PopulationGroup) (dt t z aS nu : ℝ) (u : SIRDStateVec) :
    eulerBackwardSIRDStep P lam k dt t z aS nu u =
      u + dt • sirdBackwardStepDrift P lam k t z aS nu u := by
  ext e; cases e <;> simp [sirdBackwardStepDrift]

private lemma norm_sirdBackwardStepDrift_sub_state_le {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (lam : Policy) (k : PopulationGroup) (t : ℝ)
    {V z aS nu : ℝ} (hV : 0 ≤ V) (hz : z ∈ Icc (0 : ℝ) 1) (ha : aS ∈ Icc (0 : ℝ) 1)
    (hnu : nu ∈ Icc (0 : ℝ) V) (u₁ u₂ : SIRDStateVec) :
    ‖sirdBackwardStepDrift P lam k t z aS nu u₁ - sirdBackwardStepDrift P lam k t z aS nu u₂‖ ≤
      sirdHJBDriftLip P V * ‖u₁ - u₂‖ := by
  have hb := maxBeta_pos hP.base_admissible; have hg := maxGamma_pos hP.base_admissible
  have he := maxEta_nonneg hP.base_admissible; have hk := maxKappa_nonneg hP.base_admissible
  let L' := maxBeta P.base + maxKappa P.base * V + maxGamma P.base + maxEta P.base
  have hC : 0 ≤ 2 * L' * ‖u₁ - u₂‖ := mul_nonneg (by dsimp only [L']; positivity) (norm_nonneg _)
  have hba := (mul_le_of_le_one_right (mul_nonneg (hP.base_admissible.beta_nonneg k) ha.1)
    hz.2).trans ((mul_le_of_le_one_right (hP.base_admissible.beta_nonneg k) ha.2).trans
    (le_maxBeta P.base k))
  have hknu := mul_le_mul (le_maxKappa P.base k) hnu.2 hnu.1 hk; have hn0 := norm_nonneg (u₁ - u₂)
  refine (sirdStateVec_norm_le_two_mul hC fun e ↦ ?_).trans_eq
    (by rw [sirdHJBDriftLip_def]; dsimp only [L']; ring)
  cases e <;> simp only [PiLp.sub_apply, sirdBackwardStepDrift]
  · rw [show (P.base.beta k * aS * z * (u₁ .I - u₁ .S) + P.base.kappa k * nu * (u₁ .R - u₁ .S) +
          P.base.cLam k * (desiredSocialization P.base lam k .S t - aS) ^ 2 +
          P.base.cNu k * nu ^ 2) -
        (P.base.beta k * aS * z * (u₂ .I - u₂ .S) + P.base.kappa k * nu * (u₂ .R - u₂ .S) +
          P.base.cLam k * (desiredSocialization P.base lam k .S t - aS) ^ 2 +
          P.base.cNu k * nu ^ 2) =
        P.base.beta k * aS * z * ((u₁ - u₂) .I - (u₁ - u₂) .S) +
          P.base.kappa k * nu * ((u₁ - u₂) .R - (u₁ - u₂) .S) by simp only [PiLp.sub_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k), abs_of_nonneg ha.1,
      abs_of_nonneg hz.1, abs_of_nonneg (hP.base_admissible.kappa_nonneg k), abs_of_nonneg hnu.1]
    have := mul_le_mul hba (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .I .S) (abs_nonneg _) hb.le
    have := mul_le_mul hknu (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .R .S) (abs_nonneg _)
      (mul_nonneg hk hV); dsimp only [L']; nlinarith
  · rw [show (1 - P.rho k) * P.base.gamma k * (u₁ .R - u₁ .I) +
          P.rho k * P.base.gamma k * (u₁ .D - u₁ .I) + P.base.cI k -
        ((1 - P.rho k) * P.base.gamma k * (u₂ .R - u₂ .I) +
          P.rho k * P.base.gamma k * (u₂ .D - u₂ .I) + P.base.cI k) =
        (1 - P.rho k) * P.base.gamma k * ((u₁ - u₂) .R - (u₁ - u₂) .I) +
          P.rho k * P.base.gamma k * ((u₁ - u₂) .D - (u₁ - u₂) .I) by
        simp only [PiLp.sub_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.one_sub_rho_nonneg k),
      abs_of_nonneg (hP.base_admissible.gamma_nonneg k), abs_of_nonneg (hP.rho_nonneg k)]
    have hm1 := mul_le_mul_of_nonneg_left (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .R .I)
      (mul_nonneg (hP.one_sub_rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
    have hm2 := mul_le_mul_of_nonneg_left (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .D .I)
      (mul_nonneg (hP.rho_nonneg k) (hP.base_admissible.gamma_nonneg k))
    have hmg := mul_le_mul_of_nonneg_right (le_maxGamma P.base k)
      (mul_nonneg zero_le_two (norm_nonneg (u₁ - u₂)))
    have hsum : (1 - P.rho k) * P.base.gamma k * (2 * ‖u₁ - u₂‖) +
        P.rho k * P.base.gamma k * (2 * ‖u₁ - u₂‖) = P.base.gamma k * (2 * ‖u₁ - u₂‖) := by ring
    dsimp only [L']; nlinarith [mul_nonneg hk hV]
  · rw [show P.base.eta k * (u₁ .S - u₁ .R) - P.base.eta k * (u₂ .S - u₂ .R) =
        P.base.eta k * ((u₁ - u₂) .S - (u₁ - u₂) .R) by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (hP.base_admissible.eta_nonneg k)]
    have := mul_le_mul (le_maxEta P.base k) (sird_abs_sub_apply_le_two_norm (u₁ - u₂) .S .R)
      (abs_nonneg _) he; dsimp only [L']; nlinarith [mul_nonneg hk hV]
  · simpa using hC

private lemma norm_sirdBackwardStepDrift_sub_param_le {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) (lam : Policy) (k : PopulationGroup)
    {T t V M z₁ z₂ a₁ a₂ nu₁ nu₂ dz da dnu : ℝ} (hlam : IsContinuousPolicy lam T)
    (ht : t ∈ Icc (0 : ℝ) T) (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1)
    (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) (hnu₁ : nu₁ ∈ Icc (0 : ℝ) V) (hnu₂ : nu₂ ∈ Icc (0 : ℝ) V)
    (hdz : |z₁ - z₂| ≤ dz) (hda : |a₁ - a₂| ≤ da) (hdnu : |nu₁ - nu₂| ≤ dnu)
    {u₂ : SIRDStateVec} (hu₂ : ‖u₂‖ ≤ M) :
    ‖sirdBackwardStepDrift P lam k t z₁ a₁ nu₁ u₂ -
        sirdBackwardStepDrift P lam k t z₂ a₂ nu₂ u₂‖ ≤
      2 * maxBeta P.base * max M 0 * (dz + da) + 2 * maxCostWeight P.base * da +
        2 * (maxKappa P.base * max M 0 + maxCostWeight P.base * V) * dnu := by
  let w := sirdBackwardStepDrift P lam k t z₁ a₁ nu₁ u₂ -
    sirdBackwardStepDrift P lam k t z₂ a₂ nu₂ u₂
  have hnorm_w : ‖w‖ = |w .S| := by
    have hwIRD : w .I = 0 ∧ w .R = 0 ∧ w .D = 0 := by
      simp [w, PiLp.sub_apply, sirdBackwardStepDrift]
    rw [← sq_eq_sq₀ (norm_nonneg w) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq, sum_SIRDState,
      hwIRD.1, hwIRD.2.1, hwIRD.2.2, sq_abs]; ring
  have hda0 : 0 ≤ da := (abs_nonneg _).trans hda
  have hdnu0 : 0 ≤ dnu := (abs_nonneg _).trans hdnu
  have hdz0 : 0 ≤ dz := (abs_nonneg _).trans hdz
  have hdaz := sird_abs_alpha_mul_z_sub_le ha₁ hz₂ hdz hda
  have hd := desiredSocialization_mem_Icc hP.base_admissible hlam k .S ht
  have ha_sq : |(desiredSocialization P.base lam k .S t - a₁) ^ 2 -
      (desiredSocialization P.base lam k .S t - a₂) ^ 2| ≤ 2 * da := by
    set dS := desiredSocialization P.base lam k .S t
    rw [show (dS - a₁) ^ 2 - (dS - a₂) ^ 2 = -(a₁ - a₂) * ((dS - a₁) + (dS - a₂)) by ring,
      abs_mul, abs_neg]
    have h1 : |dS - a₁| ≤ 1 := abs_le.mpr ⟨by linarith [hd.1, ha₁.2], by linarith [hd.2, ha₁.1]⟩
    have h2 : |dS - a₂| ≤ 1 := abs_le.mpr ⟨by linarith [hd.1, ha₂.2], by linarith [hd.2, ha₂.1]⟩
    exact (mul_le_mul hda ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hda0).trans_eq
      (mul_comm _ _)
  have hnu_sq : |nu₁ ^ 2 - nu₂ ^ 2| ≤ 2 * V * dnu := by
    rw [show nu₁ ^ 2 - nu₂ ^ 2 = (nu₁ - nu₂) * (nu₁ + nu₂) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hnu₁.1 hnu₂.1)]
    exact (mul_le_mul hdnu (by linarith [hnu₁.2, hnu₂.2] : nu₁ + nu₂ ≤ 2 * V)
      (add_nonneg hnu₁.1 hnu₂.1) hdnu0).trans_eq (by ring)
  have hu2_bnd (e : SIRDState) : |u₂ e - u₂ .S| ≤ 2 * max M 0 := by
    rw [max_eq_left ((norm_nonneg _).trans hu₂)]
    exact (sird_abs_sub_apply_le_two_norm u₂ e .S).trans (by linarith)
  rw [hnorm_w, show w .S = P.base.beta k * (a₁ * z₁ - a₂ * z₂) * (u₂ .I - u₂ .S) +
      P.base.kappa k * (nu₁ - nu₂) * (u₂ .R - u₂ .S) + P.base.cLam k *
        ((desiredSocialization P.base lam k .S t - a₁) ^ 2 -
          (desiredSocialization P.base lam k .S t - a₂) ^ 2) +
      P.base.cNu k * (nu₁ ^ 2 - nu₂ ^ 2) by
        simp only [w, PiLp.sub_apply, sirdBackwardStepDrift]; ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_add_le _ _) le_rfl)) le_rfl |>.trans ?_)
  simp only [abs_mul, abs_of_nonneg (hP.base_admissible.beta_nonneg k),
    abs_of_nonneg (hP.base_admissible.kappa_nonneg k),
    abs_of_nonneg (hP.base_admissible.cLam_pos k).le,
    abs_of_nonneg (hP.base_admissible.cNu_pos k).le]
  have hb := maxBeta_pos hP.base_admissible; have hk := maxKappa_nonneg hP.base_admissible
  have hcw := maxCostWeight_pos hP.base_admissible
  have := mul_le_mul (mul_le_mul (le_maxBeta P.base k) hdaz (abs_nonneg _) hb.le) (hu2_bnd .I)
    (abs_nonneg _) (by positivity)
  have := mul_le_mul (mul_le_mul (le_maxKappa P.base k) hdnu (abs_nonneg _) hk) (hu2_bnd .R)
    (abs_nonneg _) (by positivity)
  have := mul_le_mul (cLam_le_maxCostWeight P.base k) ha_sq (abs_nonneg _) hcw.le
  have := mul_le_mul (sird_cNu_le_maxCostWeight P k) hnu_sq (abs_nonneg _) hcw.le; linarith

/-- Backward SIRD sweep error induction preserving coefficient `1` on `uNext₁ - uNext₂`. -/
theorem norm_algoVaccSIRDStep_snd_sub_le {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) (hcfl : discreteSIRDAlgoCFL P dt V)
    (hM : discreteSIRDAlgoValueBound P N dt V ≤ M) {x₁ x₂ : DiscreteSIRDState N}
    (hx₁ : x₁ ∈ discreteSIRDAlgoDomain N M) (hx₂ : x₂ ∈ discreteSIRDAlgoDomain N M)
    (k : PopulationGroup) (n : Fin (N + 1)) :
    ‖(algoVaccSIRDStep N P lam dt hV x₁).2 k n - (algoVaccSIRDStep N P lam dt hV x₂).2 k n‖ ≤
      (N : ℝ) * dt * discreteSIRDBackwardPerturb P V M *
        Real.exp ((N : ℝ) * dt * sirdHJBDriftLip P V) * dist x₁ x₂ := by
  have hx₂' := mapsTo_algoVaccSIRDStep hP hlam hdt hNdt hV hcfl hM hx₂
  let z (x : DiscreteSIRDState N) (m : Fin (N + 1)) := sirdDiscreteAggregateZ P lam dt
    (fun j r ↦ if h : r < N + 1 then x.1 j ⟨r, h⟩ else 0) k m.1
  let aS (x : DiscreteSIRDState N) m :=
    sirdDiscreteOptAlphaS P lam k (gridTime dt m.1) (z x m) (x.2 k m)
  let nu (x : DiscreteSIRDState N) m := sirdDiscreteOptNuBounded P k hV (x.2 k m)
  let u (x : DiscreteSIRDState N) : Fin (N + 1) → SIRDStateVec :=
    fun d ↦ eulerBackwardSIRDSweep N P lam k dt (z x) (aS x) (nu x) ⟨N - d.1, by omega⟩
  let L_u := sirdHJBDriftLip P V; let Δ := discreteSIRDBackwardPerturb P V M * dist x₁ x₂
  have hLu : 0 ≤ L_u := (sirdHJBDriftLip_pos hP hV).le
  have hΔ : 0 ≤ Δ := mul_nonneg (discreteSIRDPerturb_nonneg hP hV M).2 dist_nonneg
  have hu0 : u x₁ 0 = u x₂ 0 := by
    simp only [u, Fin.val_zero, Nat.sub_zero]
    rw [show (⟨N, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ from rfl,
      eulerBackwardSIRDSweep_last, eulerBackwardSIRDSweep_last]
  have hstep : ∀ (d : ℕ) (hd : d < N), ∃ B₁ B₂ : SIRDStateVec,
      u x₁ ⟨d + 1, by omega⟩ - u x₂ ⟨d + 1, by omega⟩ =
        (u x₁ ⟨d, by omega⟩ - u x₂ ⟨d, by omega⟩) + dt • B₁ + dt • B₂ ∧
      ‖B₁‖ ≤ L_u * ‖u x₁ ⟨d, by omega⟩ - u x₂ ⟨d, by omega⟩‖ ∧ ‖B₂‖ ≤ Δ := by
    intro d hd; let m : ℕ := N - (d + 1); have hm : m < N := by omega
    let mFin : Fin (N + 1) := ⟨m, by omega⟩; let nextFin : Fin (N + 1) := ⟨N - d, by omega⟩
    obtain ⟨hz, ha, hnu, hzd, had, hnud⟩ :=
      sird_stepwise_sweep_diffs hP hlam hdt hNdt hV hx₁ hx₂ k mFin
    have hstate := norm_sirdBackwardStepDrift_sub_state_le hP lam k (gridTime dt m) hV
      hz.1 ha.1 hnu.1 (u x₁ ⟨d, by omega⟩) (u x₂ ⟨d, by omega⟩)
    have hu₂_bnd : ‖u x₂ ⟨d, by omega⟩‖ ≤ M := by
      have hm2 := hx₂'.2 k nextFin
      rw [algoVaccSIRDStep_snd] at hm2
      exact hm2
    have hparam : ‖sirdBackwardStepDrift P lam k (gridTime dt m) (z x₁ mFin) (aS x₁ mFin)
          (nu x₁ mFin) (u x₂ ⟨d, by omega⟩) - sirdBackwardStepDrift P lam k (gridTime dt m)
          (z x₂ mFin) (aS x₂ mFin) (nu x₂ mFin) (u x₂ ⟨d, by omega⟩)‖ ≤ Δ :=
      (norm_sirdBackwardStepDrift_sub_param_le hP lam k hlam
        (sird_gridTime_mem_Icc_of_le hdt hNdt mFin) ha.1 ha.2 hz.2 hnu.1 hnu.2 hzd had hnud
        hu₂_bnd).trans_eq (by dsimp only [Δ]; rw [discreteSIRDBackwardPerturb_def]; ring)
    refine ⟨_, _, ?_, hstate, hparam⟩
    dsimp only [u]; rw [eulerBackwardSIRDSweep_step N P lam k dt _ _ _ hm,
      eulerBackwardSIRDSweep_step N P lam k dt _ _ _ hm, show (⟨m + 1, by omega⟩ : Fin (N + 1)) =
        nextFin from Fin.ext (by dsimp [m, nextFin]; omega),
      eulerBackwardSIRDStep_eq_add_smul, eulerBackwardSIRDStep_eq_add_smul]
    ext e; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsub : (⟨N - (N - n.1), by omega⟩ : Fin (N + 1)) = n := Fin.ext (by dsimp; omega)
  have hueq : ‖u x₁ ⟨N - n.1, by omega⟩ - u x₂ ⟨N - n.1, by omega⟩‖ =
      ‖(algoVaccSIRDStep N P lam dt hV x₁).2 k n -
        (algoVaccSIRDStep N P lam dt hV x₂).2 k n‖ := by
    rw [algoVaccSIRDStep_snd, algoVaccSIRDStep_snd]; simp only [u, hsub]; rfl
  exact hueq ▸ (sird_discrete_gronwall_fin_bound hdt hLu hΔ (u x₁) (u x₂) hu0 hstep
    ⟨N - n.1, by omega⟩).trans_eq (by dsimp only [L_u, Δ]; ring)

/-- Full-step Lipschitz contraction estimate for `algoVaccSIRDStep` on `discreteSIRDAlgoDomain`.
-/
theorem dist_algoVaccSIRDStep_le {N : ℕ} {P : SIRDParams} (hP : IsAdmissibleSIRDParams P)
    {lam : Policy} {T T_max dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V)
    (hcfl : discreteSIRDAlgoCFL P dt V) (hM : discreteSIRDAlgoValueBound P N dt V ≤ M)
    {x₁ x₂ : DiscreteSIRDState N} (hx₁ : x₁ ∈ discreteSIRDAlgoDomain N M)
    (hx₂ : x₂ ∈ discreteSIRDAlgoDomain N M) :
    dist (algoVaccSIRDStep N P lam dt hV x₁) (algoVaccSIRDStep N P lam dt hV x₂) ≤
      ((N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M) * dist x₁ x₂ := by
  have hC : 0 ≤ ((N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M) * dist x₁ x₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hdt)
      (discreteSIRDAlgoSweepCoeff_nonneg hP V T_max M)) dist_nonneg
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨(dist_pi_le_iff hC).mpr fun k ↦ (dist_pi_le_iff hC).mpr fun n ↦ ?_,
      (dist_pi_le_iff hC).mpr fun k ↦ (dist_pi_le_iff hC).mpr fun n ↦ ?_⟩ <;> rw [dist_eq_norm]
  · refine (norm_algoVaccSIRDStep_fst_sub_le hP hlam hdt hNdt hV hcfl hx₁ hx₂ k n).trans ?_
    rw [mul_assoc ((N : ℝ) * dt), discreteSIRDAlgoSweepCoeff_def]; gcongr
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hNdt_max (discreteSIRDForwardLip_pos hP hV).le))
      (discreteSIRDPerturb_nonneg hP hV M).1)
  · refine (norm_algoVaccSIRDStep_snd_sub_le hP hlam hdt hNdt hV hcfl hM hx₁ hx₂ k n).trans ?_
    rw [mul_assoc ((N : ℝ) * dt), discreteSIRDAlgoSweepCoeff_def]; gcongr
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hNdt_max (sirdHJBDriftLip_pos hP hV).le))
      (discreteSIRDPerturb_nonneg hP hV M).2)

/-! ### 4. Concrete Fixed-Point Convergence, Finite Termination, and Euler Consistency -/

/-- Concrete Banach fixed-point convergence for the discrete SIRD iteration `algoVaccSIRDStep`
on `discreteSIRDAlgoDomain N M`. -/
theorem existsUnique_fixedPoint_algoVaccSIRDStep {N : ℕ} {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T T_max dt V M : ℝ}
    (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt) (hNdt : (N : ℝ) * dt ≤ T)
    (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V) (hcfl : discreteSIRDAlgoCFL P dt V)
    (hM : discreteSIRDAlgoValueBound P N dt V ≤ M)
    (hcontr : (N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M < 1) :
    let Φ := algoVaccSIRDStep N P lam dt hV
    let L := (N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M
    ∃ x_star ∈ discreteSIRDAlgoDomain N M, Φ x_star = x_star ∧
      (∀ y ∈ discreteSIRDAlgoDomain N M, Φ y = y → y = x_star) ∧
      ∀ x₀ ∈ discreteSIRDAlgoDomain N M,
        (∀ j : ℕ, dist (Φ^[j] x₀) x_star ≤ L ^ j * dist x₀ x_star) ∧
        Tendsto (fun j ↦ Φ^[j] x₀) atTop (𝓝 x_star) :=
  existsUnique_fixedPoint_algoVaccSIRD (isClosed_discreteSIRDAlgoDomain N M)
    (nonempty_discreteSIRDAlgoDomain hP N ((discreteSIRDAlgoValueBound_nonneg hP N hdt V).trans hM))
    (mapsTo_algoVaccSIRDStep hP hlam hdt hNdt hV hcfl hM)
    (fun _ hx₁ _ hx₂ ↦ dist_algoVaccSIRDStep_le hP hlam hdt hNdt hNdt_max hV hcfl hM hx₁ hx₂)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hdt)
      (discreteSIRDAlgoSweepCoeff_nonneg hP V T_max M))
    hcontr

/-- Concrete Banach fixed-point convergence for `algoVaccSIRDStep` under a bounded continuous
policy `IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem existsUnique_fixedPoint_algoVaccSIRDStep_of_boundedPolicy {N : ℕ} {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T T_max dt V M barLam : ℝ}
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V)
    (hcfl : discreteSIRDAlgoCFL P dt V) (hM : discreteSIRDAlgoValueBound P N dt V ≤ M)
    (hcontr : (N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M < 1) :
    let Φ := algoVaccSIRDStep N P lam dt hV
    let L := (N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M
    ∃ x_star ∈ discreteSIRDAlgoDomain N M, Φ x_star = x_star ∧
      (∀ y ∈ discreteSIRDAlgoDomain N M, Φ y = y → y = x_star) ∧
      ∀ x₀ ∈ discreteSIRDAlgoDomain N M,
        (∀ j : ℕ, dist (Φ^[j] x₀) x_star ≤ L ^ j * dist x₀ x_star) ∧
        Tendsto (fun j ↦ Φ^[j] x₀) atTop (𝓝 x_star) :=
  existsUnique_fixedPoint_algoVaccSIRDStep hP (hlam.toContinuous hbar) hdt hNdt hNdt_max hV hcfl hM
    hcontr

/-- Concrete finite termination of the discrete SIRD iteration `algoVaccSIRDStep`. -/
theorem algoVaccSIRDStep_finite_termination {N : ℕ} {P : SIRDParams}
    (hP : IsAdmissibleSIRDParams P) {lam : Policy} {T T_max dt V M eps : ℝ}
    (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt) (hNdt : (N : ℝ) * dt ≤ T)
    (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V) (hcfl : discreteSIRDAlgoCFL P dt V)
    (hM : discreteSIRDAlgoValueBound P N dt V ≤ M)
    (hcontr : (N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M < 1) (heps : 0 < eps)
    {x₀ : DiscreteSIRDState N} (hx₀ : x₀ ∈ discreteSIRDAlgoDomain N M) :
    let Φ := algoVaccSIRDStep N P lam dt hV
    let L := (N : ℝ) * dt * discreteSIRDAlgoSweepCoeff P V T_max M
    ∃ J : ℕ, L ^ J * dist (Φ x₀) x₀ ≤ eps ∧ ∀ j ≥ J,
      ‖Φ^[j + 1] x₀ - Φ^[j] x₀‖ ≤ eps ∧
      ∀ k : PopulationGroup,
        dist ((Φ^[j + 1] x₀).1 k) ((Φ^[j] x₀).1 k) ≤ eps ∧
        dist ((Φ^[j + 1] x₀).2 k) ((Φ^[j] x₀).2 k) ≤ eps := by
  obtain ⟨J, hJ_rate, hJ⟩ := algoVaccSIRD_finite_termination
    (mapsTo_algoVaccSIRDStep hP hlam hdt hNdt hV hcfl hM)
    (fun _ hx₁ _ hx₂ ↦ dist_algoVaccSIRDStep_le hP hlam hdt hNdt hNdt_max hV hcfl hM hx₁ hx₂)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hdt)
      (discreteSIRDAlgoSweepCoeff_nonneg hP V T_max M))
    hcontr heps hx₀
  refine ⟨J, hJ_rate, fun j hj ↦ ⟨?_, hJ j hj⟩⟩; rw [← dist_eq_norm, Prod.dist_eq, max_le_iff]
  exact ⟨(dist_pi_le_iff heps.le).mpr fun k ↦ (hJ j hj k).1,
    (dist_pi_le_iff heps.le).mpr fun k ↦ (hJ j hj k).2⟩

/-- Euler consistency of a fixed point `x_star` of `algoVaccSIRDStep` with terminal condition
`sirdTerminalValue P k`. -/
theorem fixedPoint_algoVaccSIRDStep_euler_equations {N : ℕ} {P : SIRDParams} {lam : Policy}
    {dt V : ℝ} (hV : 0 ≤ V) {x_star : DiscreteSIRDState N}
    (hfix : algoVaccSIRDStep N P lam dt hV x_star = x_star) :
    let pNat := fun l m ↦ if h : m < N + 1 then x_star.1 l ⟨m, h⟩ else 0
    let z := fun k (n : Fin (N + 1)) ↦ sirdDiscreteAggregateZ P lam dt pNat k n.1
    let aS := fun k n ↦ sirdDiscreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x_star.2 k n)
    let nu := fun k n ↦ sirdDiscreteOptNuBounded P k hV (x_star.2 k n)
    (∀ k : PopulationGroup, x_star.1 k 0 = P.p0SIRD k) ∧
    (∀ k : PopulationGroup, x_star.2 k ⟨N, Nat.lt_succ_self N⟩ = sirdTerminalValue P k) ∧
    (∀ k : PopulationGroup, ∀ (n : ℕ) (hn : n < N),
      x_star.1 k ⟨n + 1, by omega⟩ = eulerForwardSIRDStep P k dt (z k ⟨n, by omega⟩)
        (aS k ⟨n, by omega⟩) (nu k ⟨n, by omega⟩) (x_star.1 k ⟨n, by omega⟩)) ∧
    (∀ k : PopulationGroup, ∀ (n : ℕ) (hn : n < N),
      x_star.2 k ⟨n, by omega⟩ = eulerBackwardSIRDStep P lam k dt (gridTime dt n)
        (z k ⟨n, by omega⟩) (aS k ⟨n, by omega⟩) (nu k ⟨n, by omega⟩)
        (x_star.2 k ⟨n + 1, by omega⟩)) := by
  intro pNat z aS nu
  have h1 k n : eulerForwardSIRDSweep N P k dt (z k) (aS k) (nu k) n = x_star.1 k n :=
    (congrFun (algoVaccSIRDStep_fst N P lam dt hV x_star k) n).symm.trans
      (congrFun (congrFun (congrArg Prod.fst hfix) k) n)
  have h2 k n : eulerBackwardSIRDSweep N P lam k dt (z k) (aS k) (nu k) n = x_star.2 k n :=
    (congrFun (algoVaccSIRDStep_snd N P lam dt hV x_star k) n).symm.trans
      (congrFun (congrFun (congrArg Prod.snd hfix) k) n)
  refine ⟨fun k ↦ (h1 k 0).symm.trans (eulerForwardSIRDSweep_zero _ _ _ _ _ _ _),
    fun k ↦ (h2 k ⟨N, Nat.lt_succ_self N⟩).symm.trans
      (eulerBackwardSIRDSweep_last _ _ _ _ _ _ _ _),
    fun k n hn ↦ (h1 k ⟨n + 1, by omega⟩).symm.trans
      ((eulerForwardSIRDSweep_succ N P k dt (z k) (aS k) (nu k) hn).trans
        (by rw [h1 k ⟨n, by omega⟩])),
    fun k n hn ↦ (h2 k ⟨n, by omega⟩).symm.trans
      ((eulerBackwardSIRDSweep_step N P lam k dt (z k) (aS k) (nu k) hn).trans
        (by rw [h2 k ⟨n + 1, by omega⟩]))⟩

/-! ### 5. Calibrated Positive-Mortality Non-Vacuity Witness (`N = 2`, `V = 1`, `M = 162`) -/

/-- Calibrated positive-mortality non-vacuity convergence witness for `calibratedSIRDParams`,
`N = 2`, `V = 1`, `M = 162`. -/
theorem calibratedSIRDParams_algoVaccSIRDStep_convergence :
    let P := calibratedSIRDParams
    let lam := permissivePolicy
    let M : ℝ := 162
    ∃ dt > 0, (2 : ℝ) * dt ≤ 1 ∧ discreteSIRDAlgoCFL P dt 1 ∧
      discreteSIRDAlgoValueBound P 2 dt 1 ≤ M ∧
      (2 : ℝ) * dt * discreteSIRDAlgoSweepCoeff P 1 1 M < 1 ∧
      (∀ k : PopulationGroup, 0 < P.rho k ∧ 0 < P.deathCost k) ∧
      (∃ x_star ∈ discreteSIRDAlgoDomain 2 M,
        algoVaccSIRDStep 2 P lam dt zero_le_one x_star = x_star ∧
        (∀ y ∈ discreteSIRDAlgoDomain 2 M,
          algoVaccSIRDStep 2 P lam dt zero_le_one y = y → y = x_star) ∧
        (∀ k : PopulationGroup, x_star.1 k 0 = P.p0SIRD k) ∧
        (∀ k : PopulationGroup, x_star.2 k ⟨2, by decide⟩ = sirdTerminalValue P k) ∧
        (∀ x₀ ∈ discreteSIRDAlgoDomain 2 M,
          Tendsto (fun j ↦ (algoVaccSIRDStep 2 P lam dt zero_le_one)^[j] x₀) atTop
            (𝓝 x_star))) ∧
      (∀ eps > 0, ∀ x₀ ∈ discreteSIRDAlgoDomain 2 M, ∃ J : ℕ, ∀ j ≥ J,
        ‖(algoVaccSIRDStep 2 P lam dt zero_le_one)^[j + 1] x₀ -
          (algoVaccSIRDStep 2 P lam dt zero_le_one)^[j] x₀‖ ≤ eps) := by
  intro P lam M; have hP := isAdmissibleSIRDParams_calibratedSIRDParams
  have hlam := isContinuousPolicy_permissivePolicy 1
  have := maxBeta_pos hP.base_admissible; have := maxKappa_nonneg hP.base_admissible
  have := maxGamma_pos hP.base_admissible; have := maxEta_nonneg hP.base_admissible
  have := maxCostWeight_pos hP.base_admissible
  have := discreteSIRDAlgoSweepCoeff_nonneg hP 1 1 M
  have hmaxD : maxDeathCost P = 80 := by
    rw [maxDeathCost_def]
    exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by simp [P])
      (by simpa [P] using Finset.le_sup' P.deathCost (Finset.mem_univ .LF))
  let D : ℝ := 3 + maxBeta P.base + maxKappa P.base + maxGamma P.base + maxEta P.base +
    4 * maxCostWeight P.base + 2 * discreteSIRDAlgoSweepCoeff P 1 1 M
  have hD : 0 < D := by dsimp only [D]; positivity
  let dt : ℝ := 1 / D; have hdt : 0 < dt := one_div_pos.mpr hD
  have hdt_le {a : ℝ} (ha : a ≤ D) : a * dt ≤ 1 := by
    dsimp only [dt]; rw [mul_one_div, div_le_one hD]; exact ha
  have hNdt : (2 : ℝ) * dt ≤ 1 := hdt_le (by dsimp only [D]; linarith)
  have hcfl : discreteSIRDAlgoCFL P dt 1 := by
    rw [discreteSIRDAlgoCFL_iff]; refine ⟨?_, ?_, ?_⟩ <;> rw [mul_comm dt] <;>
      exact hdt_le (by dsimp only [D]; linarith)
  have hM : discreteSIRDAlgoValueBound P 2 dt 1 ≤ M := by
    rw [discreteSIRDAlgoValueBound_def, hmaxD]; dsimp only [M]; push_cast
    have h4 : (4 * maxCostWeight P.base) * dt ≤ 1 := hdt_le (by dsimp only [D]; linarith)
    linarith
  have hcontr : (2 : ℝ) * dt * discreteSIRDAlgoSweepCoeff P 1 1 M < 1 := by
    dsimp only [dt]
    rw [show (2 : ℝ) * (1 / D) * discreteSIRDAlgoSweepCoeff P 1 1 M =
        (2 * discreteSIRDAlgoSweepCoeff P 1 1 M) / D by ring, div_lt_one hD]
    dsimp only [D]; linarith
  have hNdt' : (2 : ℕ) * dt ≤ 1 := by simpa only [Nat.cast_ofNat] using hNdt
  have hcontr' : (2 : ℕ) * dt * discreteSIRDAlgoSweepCoeff P 1 1 M < 1 := by
    simpa only [Nat.cast_ofNat] using hcontr
  obtain ⟨x_star, hx_mem, hfix, huniq, hconv⟩ := existsUnique_fixedPoint_algoVaccSIRDStep hP hlam
    hdt.le hNdt' hNdt' zero_le_one hcfl hM hcontr'
  obtain ⟨hp0, huN, -, -⟩ := fixedPoint_algoVaccSIRDStep_euler_equations zero_le_one hfix
  refine ⟨dt, hdt, hNdt, hcfl, hM, hcontr, fun k ↦ ⟨by simp [P]; norm_num, by simp [P]⟩,
    ⟨x_star, hx_mem, hfix, huniq, hp0, huN, fun x₀ hx₀ ↦ (hconv x₀ hx₀).2⟩,
    fun eps heps x₀ hx₀ ↦ ?_⟩
  obtain ⟨J, -, hJ⟩ := algoVaccSIRDStep_finite_termination hP hlam hdt.le hNdt' hNdt' zero_le_one
    hcfl hM hcontr' heps hx₀
  exact ⟨J, fun j hj ↦ (hJ j hj).1⟩

end Papers.arxiv_2512_23188
