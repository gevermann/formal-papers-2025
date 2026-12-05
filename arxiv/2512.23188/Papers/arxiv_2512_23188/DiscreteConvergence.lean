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

public import Papers.arxiv_2512_23188.DiscreteAlgorithm
public import Papers.arxiv_2512_23188.SIRStability

/-!
# Concrete Contraction Convergence and Finite Termination for Algorithm 1

Forward invariance of `discreteAlgoDomain`, stepwise Lipschitz stability, discrete Grönwall sweep
bounds, contraction of `algoVaccStep`, fixed-point uniqueness, finite termination, Euler
consistency, and a calibrated `N = 2`, `V = 1` witness for the discrete forward-backward
algorithm (`\label{algo:vacc}`, `arXiv:2512.23188` SI Section 3, lines 671--698, and Assumption
`\label{assu:fbode}` with `\bar{\lambda} ≤ 1`).

## Main declarations

* `discreteAlgoDomain`, `isClosed_discreteAlgoDomain`, `nonempty_discreteAlgoDomain`,
  `discreteAlgoValueBound`, `discreteAlgoCFL`, `discreteAlgoSweepCoeff`: invariant grid domain,
  a priori value bound, uniform CFL condition, and sweep contraction coefficient.
* `mapsTo_algoVaccStep`, `norm_algoVaccStep_fst_sub_le`, `norm_algoVaccStep_snd_sub_le`,
  `dist_algoVaccStep_le`: CFL forward invariance, forward/backward discrete Grönwall stability,
  and full-step contraction bound.
* `existsUnique_fixedPoint_algoVaccStep`,
  `existsUnique_fixedPoint_algoVaccStep_of_boundedPolicy`, `algoVaccStep_finite_termination`,
  `fixedPoint_algoVaccStep_euler_equations`, `calibratedSIRParams_algoVaccStep_convergence`:
  fixed-point convergence, finite termination, Euler consistency, and calibrated witness.

## Source correspondence

* SI Section 3 (`\label{subsec:alg}`, lines 671--698) & `\label{assu:fbode}`
  (with `\bar{\lambda} ≤ 1`) of `arXiv:2512.23188`: `mapsTo_algoVaccStep`,
  `existsUnique_fixedPoint_algoVaccStep`,
  `existsUnique_fixedPoint_algoVaccStep_of_boundedPolicy`, `algoVaccStep_finite_termination`,
  `fixedPoint_algoVaccStep_euler_equations`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_23188

open Filter Set
open scoped BigOperators Topology

/-! ### 1. Invariant Domain, CFL Condition, and Contraction Constants -/

/-- Closed invariant state-value domain for the discrete forward-backward fixed-point iteration. -/
def discreteAlgoDomain (N : ℕ) (M : ℝ) : Set (DiscreteSIRState N) :=
  {x | (∀ k n, x.1 k n ∈ ODE.massSimplex SIRState 1) ∧ (∀ k n, ‖x.2 k n‖ ≤ M)}
lemma discreteAlgoDomain_def (N : ℕ) (M : ℝ) : discreteAlgoDomain N M =
    {x | (∀ k n, x.1 k n ∈ ODE.massSimplex SIRState 1) ∧ (∀ k n, ‖x.2 k n‖ ≤ M)} := by rfl
@[simp, grind =] theorem discreteAlgoDomain_iff (N : ℕ) (M : ℝ) (x : DiscreteSIRState N) :
    x ∈ discreteAlgoDomain N M ↔
      (∀ k n, x.1 k n ∈ ODE.massSimplex SIRState 1) ∧ (∀ k n, ‖x.2 k n‖ ≤ M) := by rfl
/-- `discreteAlgoDomain N M` is closed in `DiscreteSIRState N`. -/
theorem isClosed_discreteAlgoDomain (N : ℕ) (M : ℝ) : IsClosed (discreteAlgoDomain N M) := by
  rw [show discreteAlgoDomain N M =
      (⋂ k, ⋂ n, (fun x : DiscreteSIRState N ↦ x.1 k n) ⁻¹' ODE.massSimplex SIRState 1) ∩
      (⋂ k, ⋂ n, {x : DiscreteSIRState N | ‖x.2 k n‖ ≤ M}) from by ext; simp]
  exact (isClosed_iInter fun k ↦ isClosed_iInter fun n ↦
    (ODE.isClosed_massSimplex SIRState 1).preimage (by fun_prop)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun n ↦ isClosed_le (by fun_prop) continuous_const)
/-- When `0 ≤ M` and `IsAdmissibleParams P`, `discreteAlgoDomain N M` is nonempty. -/
theorem nonempty_discreteAlgoDomain {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (N : ℕ) {M : ℝ} (hM : 0 ≤ M) : (discreteAlgoDomain N M).Nonempty :=
  ⟨(fun k _ ↦ P.p0 k, fun _ _ ↦ 0), fun k _ ↦ hP.p0_mem k, fun _ _ ↦ by simpa using hM⟩
/-- Explicit discrete a priori value bound. -/
def discreteAlgoValueBound (P : EpidemicParams) (N : ℕ) (dt V : ℝ) : ℝ :=
  2 * ((N : ℝ) * dt * (maxCostWeight P * (1 + V ^ 2)))
lemma discreteAlgoValueBound_def (P : EpidemicParams) (N : ℕ) (dt V : ℝ) :
    discreteAlgoValueBound P N dt V = 2 * ((N : ℝ) * dt * (maxCostWeight P * (1 + V ^ 2))) := by
  rfl
/-- Nonnegativity of `discreteAlgoValueBound` when `0 ≤ dt`. -/
theorem discreteAlgoValueBound_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (N : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (V : ℝ) : 0 ≤ discreteAlgoValueBound P N dt V := by
  rw [discreteAlgoValueBound_def]; have := maxCostWeight_pos hP; positivity
/-- Uniform CFL condition for explicit forward/backward Euler sweeps. -/
def discreteAlgoCFL (P : EpidemicParams) (dt V : ℝ) : Prop :=
  dt * (maxBeta P + maxKappa P * V) ≤ 1 ∧ dt * maxGamma P ≤ 1 ∧ dt * maxEta P ≤ 1
lemma discreteAlgoCFL_def (P : EpidemicParams) (dt V : ℝ) : discreteAlgoCFL P dt V =
    (dt * (maxBeta P + maxKappa P * V) ≤ 1 ∧ dt * maxGamma P ≤ 1 ∧ dt * maxEta P ≤ 1) := by rfl
@[simp, grind =] theorem discreteAlgoCFL_iff (P : EpidemicParams) (dt V : ℝ) :
    discreteAlgoCFL P dt V ↔
      dt * (maxBeta P + maxKappa P * V) ≤ 1 ∧ dt * maxGamma P ≤ 1 ∧ dt * maxEta P ≤ 1 := by rfl
/-- Spatial Lipschitz constant for controlled SIR forward drift on `ODE.boxCube SIRState 0 1`. -/
def discreteForwardLip (P : EpidemicParams) (V : ℝ) : ℝ :=
  2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V)
lemma discreteForwardLip_def (P : EpidemicParams) (V : ℝ) :
    discreteForwardLip P V = 2 * (maxBeta P + maxGamma P + maxEta P + maxKappa P * V) := by rfl
private lemma discreteForwardLip_pos {P : EpidemicParams} (hP : IsAdmissibleParams P) {V : ℝ}
    (hV : 0 ≤ V) : 0 < discreteForwardLip P V := by
  rw [discreteForwardLip_def]
  linarith [maxBeta_pos hP, maxGamma_pos hP, maxEta_nonneg hP, mul_nonneg (maxKappa_nonneg hP) hV]
/-- Lipschitz factor for `discreteOptAlphaS` wrt `dist x₁ x₂` on `discreteAlgoDomain N M`. -/
noncomputable def discreteAlphaSLip (P : EpidemicParams) (M : ℝ) : ℝ :=
  maxBeta P / minCostWeight P * (1 + 6 * maxWeightMass P * max M 0)
lemma discreteAlphaSLip_def (P : EpidemicParams) (M : ℝ) : discreteAlphaSLip P M =
    maxBeta P / minCostWeight P * (1 + 6 * maxWeightMass P * max M 0) := by rfl
/-- Lipschitz factor for `discreteOptNuBounded` wrt `dist x₁ x₂`. -/
noncomputable def discreteNuLip (P : EpidemicParams) : ℝ := maxKappa P / minCostWeight P
lemma discreteNuLip_def (P : EpidemicParams) :
    discreteNuLip P = maxKappa P / minCostWeight P := by rfl
/-- Forward Euler step perturbation constant `δ_p` wrt `dist x₁ x₂`. -/
noncomputable def discreteForwardPerturb (P : EpidemicParams) (M : ℝ) : ℝ :=
  2 * (maxBeta P * (6 * maxWeightMass P + discreteAlphaSLip P M) + maxKappa P * discreteNuLip P)
lemma discreteForwardPerturb_def (P : EpidemicParams) (M : ℝ) : discreteForwardPerturb P M =
    2 * (maxBeta P * (6 * maxWeightMass P + discreteAlphaSLip P M) +
      maxKappa P * discreteNuLip P) := by rfl
/-- Backward Euler step perturbation constant `δ_u` wrt `dist x₁ x₂`. -/
noncomputable def discreteBackwardPerturb (P : EpidemicParams) (V M : ℝ) : ℝ :=
  2 * maxBeta P * max M 0 * (6 * maxWeightMass P + discreteAlphaSLip P M) +
    2 * maxCostWeight P * discreteAlphaSLip P M +
    2 * (maxKappa P * max M 0 + maxCostWeight P * V) * discreteNuLip P
lemma discreteBackwardPerturb_def (P : EpidemicParams) (V M : ℝ) :
    discreteBackwardPerturb P V M =
      2 * maxBeta P * max M 0 * (6 * maxWeightMass P + discreteAlphaSLip P M) +
        2 * maxCostWeight P * discreteAlphaSLip P M +
        2 * (maxKappa P * max M 0 + maxCostWeight P * V) * discreteNuLip P := by rfl
private lemma discretePerturb_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {V : ℝ} (hV : 0 ≤ V) (M : ℝ) :
    0 ≤ discreteForwardPerturb P M ∧ 0 ≤ discreteBackwardPerturb P V M := by
  have := maxBeta_pos hP; have := maxWeightMass_nonneg hP; have := maxKappa_nonneg hP
  have := minCostWeight_pos hP; have := maxCostWeight_pos hP
  rw [discreteForwardPerturb_def, discreteBackwardPerturb_def, discreteAlphaSLip_def,
    discreteNuLip_def]; exact ⟨by positivity, by positivity⟩
/-- Explicit sweep contraction coefficient `discreteAlgoSweepCoeff P V T_max M`. -/
noncomputable def discreteAlgoSweepCoeff (P : EpidemicParams) (V T_max M : ℝ) : ℝ :=
  max (discreteForwardPerturb P M * Real.exp (T_max * discreteForwardLip P V))
    (discreteBackwardPerturb P V M * Real.exp (T_max * sirHJBDriftLip P V))
lemma discreteAlgoSweepCoeff_def (P : EpidemicParams) (V T_max M : ℝ) :
    discreteAlgoSweepCoeff P V T_max M =
      max (discreteForwardPerturb P M * Real.exp (T_max * discreteForwardLip P V))
        (discreteBackwardPerturb P V M * Real.exp (T_max * sirHJBDriftLip P V)) := by rfl
/-- Nonnegativity of `discreteAlgoSweepCoeff`. -/
theorem discreteAlgoSweepCoeff_nonneg {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (V T_max M : ℝ) : 0 ≤ discreteAlgoSweepCoeff P V T_max M := by
  rw [discreteAlgoSweepCoeff_def]; exact le_max_of_le_left
    (mul_nonneg (discretePerturb_nonneg hP zero_le_one M).1 (Real.exp_pos _).le)

/-! ### 2. Forward Invariance of `discreteAlgoDomain` under `algoVaccStep` -/

private lemma cNu_le_maxCostWeight (P : EpidemicParams) (k : PopulationGroup) :
    P.cNu k ≤ maxCostWeight P := by
  rw [maxCostWeight_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans
    (Finset.le_sup' (fun j ↦ max (P.cLam j) (max (P.cNu j) (P.cI j))) (Finset.mem_univ k))
private lemma gridTime_mem_Icc_of_le {N : ℕ} {dt T : ℝ} (hdt : 0 ≤ dt) (hNdt : (N : ℝ) * dt ≤ T)
    (n : Fin (N + 1)) : gridTime dt n.1 ∈ Icc (0 : ℝ) T :=
  ⟨gridTime_nonneg hdt n.1, (gridTime_le hdt (Nat.lt_succ_iff.mp n.2)).trans hNdt⟩
private lemma dZ_mem_Icc {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T dt M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) {x : DiscreteSIRState N} (hx : x ∈ discreteAlgoDomain N M)
    (k : PopulationGroup) (n : Fin (N + 1)) :
    discreteAggregateZ P lam dt (fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0) k n.1 ∈
      Icc (0 : ℝ) 1 := by
  have hmem l : (if h : n.1 < N + 1 then x.1 l ⟨n.1, h⟩ else 0) ∈ ODE.massSimplex SIRState 1 := by
    split_ifs with h; exacts [hx.1 l ⟨n.1, h⟩, absurd n.2 h]
  have hgn := gridTime_mem_Icc_of_le hdt hNdt n
  exact ⟨discreteAggregateZ_nonneg hP hlam k hgn fun l ↦ (hmem l).1 .I,
    discreteAggregateZ_le_one hP hlam k hgn hmem⟩
private lemma pointwiseCFL_of_discreteAlgoCFL {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {dt V z aS nu : ℝ} (hdt : 0 ≤ dt) (hcfl : discreteAlgoCFL P dt V)
    (hz : z ∈ Icc (0 : ℝ) 1) (ha : aS ∈ Icc (0 : ℝ) 1) (hnu : nu ∈ Icc (0 : ℝ) V) :
    dt * (P.beta k * aS * z + P.kappa k * nu) ≤ 1 ∧ dt * P.gamma k ≤ 1 ∧ dt * P.eta k ≤ 1 := by
  have h1 := (mul_le_of_le_one_right (mul_nonneg (hP.beta_nonneg k) ha.1) hz.2).trans
    ((mul_le_of_le_one_right (hP.beta_nonneg k) ha.2).trans (le_maxBeta P k))
  have h2 := mul_le_mul (le_maxKappa P k) hnu.2 hnu.1 (maxKappa_nonneg hP)
  rw [discreteAlgoCFL_iff] at hcfl
  exact ⟨(mul_le_mul_of_nonneg_left (add_le_add h1 h2) hdt).trans hcfl.1,
    (mul_le_mul_of_nonneg_left (le_maxGamma P k) hdt).trans hcfl.2.1,
    (mul_le_mul_of_nonneg_left (le_maxEta P k) hdt).trans hcfl.2.2⟩
/-- **Forward invariance of `discreteAlgoDomain N M`** under CFL and value bounds. -/
theorem mapsTo_algoVaccStep {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) (hcfl : discreteAlgoCFL P dt V)
    (hM : discreteAlgoValueBound P N dt V ≤ M) :
    MapsTo (algoVaccStep N P lam dt hV) (discreteAlgoDomain N M) (discreteAlgoDomain N M) := by
  intro x hx
  let z k (n : Fin (N + 1)) := discreteAggregateZ P lam dt
    (fun l m ↦ if h : m < N + 1 then x.1 l ⟨m, h⟩ else 0) k n.1
  let aS k n := discreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x.2 k n)
  let nu k n := discreteOptNuBounded P k hV (x.2 k n)
  have hz k n := dZ_mem_Icc hP hlam hdt hNdt hx k n
  have ha k n := discreteOptAlphaS_mem_Icc P lam k (gridTime dt n.1) (z k n) (x.2 k n)
  have hnu k n := discreteOptNuBounded_mem_Icc P k hV (x.2 k n)
  have hcfl_k k n := pointwiseCFL_of_discreteAlgoCFL hP k hdt hcfl (hz k n) (ha k n) (hnu k n)
  refine ⟨fun k n ↦ eulerForwardSIRSweep_mem_massSimplex hP k hdt (fun m ↦ (hz k m).1)
      (fun m ↦ (ha k m).1) (fun m ↦ (hnu k m).1) (hcfl_k k) n, fun k n ↦ ?_⟩
  have hcw := maxCostWeight_pos hP
  have hC (m : Fin (N + 1)) : max (runningCost P lam k (gridTime dt m.1) .S (aS k m) (nu k m))
      (P.cI k) ≤ maxCostWeight P * (1 + V ^ 2) := by
    have hd := desiredSocialization_mem_Icc hP hlam k .S (gridTime_mem_Icc_of_le hdt hNdt m)
    have hsq1 : (desiredSocialization P lam k .S (gridTime dt m.1) - aS k m) ^ 2 ≤ 1 := by
      rw [← sq_abs (desiredSocialization P lam k .S (gridTime dt m.1) - aS k m)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hd.1, (ha k m).2], by linarith [hd.2, (ha k m).1]⟩) 2).trans_eq (one_pow 2)
    rw [runningCost_S]
    have := mul_le_mul (cLam_le_maxCostWeight P k) hsq1 (sq_nonneg _) hcw.le
    have := mul_le_mul (cNu_le_maxCostWeight P k) (pow_le_pow_left₀ (hnu k m).1 (hnu k m).2 2)
      (sq_nonneg _) hcw.le
    exact max_le (by linarith) ((cI_le_maxCostWeight P k).trans
      (le_mul_of_one_le_right hcw.le (by linarith [sq_nonneg V])))
  have hB0 : 0 ≤ (N : ℝ) * dt * (maxCostWeight P * (1 + V ^ 2)) := by positivity
  refine (stateVec_norm_le_two_mul hB0 fun e ↦ ?_).trans
    (by simpa only [discreteAlgoValueBound_def] using hM)
  have hnn : 0 ≤ (algoVaccStep N P lam dt hV x).2 k n e := eulerBackwardSIRSweep_nonneg hP lam k hdt
    (fun m ↦ (hz k m).1) (fun m ↦ (ha k m).1) (fun m ↦ (hnu k m).1) (hcfl_k k) n e
  have hle : (algoVaccStep N P lam dt hV x).2 k n e ≤ ((N - n.1 : ℕ) : ℝ) * dt *
      (maxCostWeight P * (1 + V ^ 2)) := eulerBackwardSIRSweep_le hP lam k hdt
    (fun m ↦ (hz k m).1) (fun m ↦ (ha k m).1) (fun m ↦ (hnu k m).1) (hcfl_k k) hC n e
  rw [abs_of_nonneg hnn]
  have hsub := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.sub_le N n.1))
    (mul_nonneg hdt (mul_nonneg hcw.le (add_nonneg zero_le_one (sq_nonneg V))))
  exact hle.trans (by simpa only [mul_assoc] using hsub)

/-! ### 3. Stepwise Lipschitz Stability and Forward/Backward Sweep Error Inductions -/

private lemma dist_coord_apply_le {N : ℕ} (x₁ x₂ : DiscreteSIRState N) (k : PopulationGroup)
    (n : Fin (N + 1)) :
    ‖x₁.1 k n - x₂.1 k n‖ ≤ dist x₁ x₂ ∧ ‖x₁.2 k n - x₂.2 k n‖ ≤ dist x₁ x₂ := by
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact ⟨((dist_le_pi_dist _ _ n).trans (dist_le_pi_dist _ _ k)).trans
      (by rw [Prod.dist_eq]; exact le_max_left _ _),
    ((dist_le_pi_dist _ _ n).trans (dist_le_pi_dist _ _ k)).trans
      (by rw [Prod.dist_eq]; exact le_max_right _ _)⟩
private lemma abs_sub_apply_le_two_norm (v : StateVec) (e₁ e₂ : SIRState) :
    |v e₁ - v e₂| ≤ 2 * ‖v‖ :=
  (abs_sub _ _).trans (by linarith [stateVec_abs_apply_le v e₁, stateVec_abs_apply_le v e₂])
/-- Stepwise Lipschitz stability of `discreteAggregateZ` with respect to `dist x₁ x₂`. -/
theorem abs_discreteAggregateZ_sub_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T dt : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (x₁ x₂ : DiscreteSIRState N) (k : PopulationGroup)
    (n : Fin (N + 1)) :
    |discreteAggregateZ P lam dt (fun l m ↦ if h : m < N + 1 then x₁.1 l ⟨m, h⟩ else 0) k n.1 -
      discreteAggregateZ P lam dt (fun l m ↦ if h : m < N + 1 then x₂.1 l ⟨m, h⟩ else 0)
        k n.1| ≤ 6 * maxWeightMass P * dist x₁ x₂ := by
  have hgn := gridTime_mem_Icc_of_le hdt hNdt n
  rw [discreteAggregateZ_apply, discreteAggregateZ_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
    maxWeightMass P * dist x₁ x₂) fun l _ ↦ ?_).trans_eq (by rw [sum_populationGroup]; ring))
  simp only [n.2, ↓reduceDIte]
  rw [show P.w k l * desiredSocialization P lam l .I (gridTime dt n.1) * x₁.1 l n .I * P.m l -
      P.w k l * desiredSocialization P lam l .I (gridTime dt n.1) * x₂.1 l n .I * P.m l =
      (P.w k l * P.m l) * desiredSocialization P lam l .I (gridTime dt n.1) *
        (x₁.1 l n - x₂.1 l n) .I by simp only [PiLp.sub_apply]; ring]
  have hd := desiredSocialization_mem_Icc hP hlam l .I hgn
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hP.w_nonneg k l) (hP.m_nonneg l)),
    abs_of_nonneg hd.1]
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg (hP.w_nonneg k l) (hP.m_nonneg l))
      hd.2).trans (w_mul_m_le_maxWeightMass P k l))
    ((stateVec_abs_apply_le _ .I).trans (dist_coord_apply_le x₁ x₂ l n).1) (abs_nonneg _)
    (maxWeightMass_nonneg hP)
/-- Stepwise Lipschitz stability of `discreteOptAlphaS` in `(z, x.2)`. -/
theorem abs_discreteOptAlphaS_sub_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) {M : ℝ} (k : PopulationGroup) (t : ℝ) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc (0 : ℝ) 1)
    {x₁ x₂ : DiscreteSIRState N} (n : Fin (N + 1)) (hx₂ : ‖x₂.2 k n‖ ≤ M)
    (hz_diff : |z₁ - z₂| ≤ 6 * maxWeightMass P * dist x₁ x₂) :
    |discreteOptAlphaS P lam k t z₁ (x₁.2 k n) - discreteOptAlphaS P lam k t z₂ (x₂.2 k n)| ≤
      discreteAlphaSLip P M * dist x₁ x₂ := by
  have hmc := minCostWeight_pos hP
  have hbr : P.beta k / (2 * P.cLam k) ≤ maxBeta P / (2 * minCostWeight P) := div_le_div₀
    (maxBeta_pos hP).le (le_maxBeta P k) (by linarith [hP.cLam_pos k])
    (by linarith [minCostWeight_le_cLam P k])
  have hz1_abs : |z₁| ≤ 1 := (abs_of_nonneg hz₁.1).symm ▸ hz₁.2
  have hc (e : SIRState) : |x₁.2 k n e - x₂.2 k n e| ≤ dist x₁ x₂ :=
    (stateVec_abs_apply_le (x₁.2 k n - x₂.2 k n) e).trans (dist_coord_apply_le x₁ x₂ k n).2
  have hu2 : |x₂.2 k n .S| + |x₂.2 k n .I| ≤ 2 * max M 0 := by
    rw [max_eq_left ((norm_nonneg _).trans hx₂)]
    linarith [(stateVec_abs_apply_le (x₂.2 k n) .S).trans hx₂,
      (stateVec_abs_apply_le (x₂.2 k n) .I).trans hx₂]
  have := mul_le_mul hz1_abs (hc .S) (abs_nonneg _) zero_le_one
  have := mul_le_mul hz1_abs (hc .I) (abs_nonneg _) zero_le_one
  have := mul_le_mul hu2 hz_diff (abs_nonneg _) (by positivity)
  refine (abs_optAlphaS_sub_le hP lam k t z₁ z₂ (x₁.2 k n) (x₂.2 k n)).trans
    ((mul_le_mul hbr (by linarith : |z₁| * |x₁.2 k n .S - x₂.2 k n .S| +
        |z₁| * |x₁.2 k n .I - x₂.2 k n .I| + (|x₂.2 k n .S| + |x₂.2 k n .I|) * |z₁ - z₂| ≤
      2 * (1 + 6 * maxWeightMass P * max M 0) * dist x₁ x₂) (by positivity)
      (div_nonneg (maxBeta_pos hP).le (by linarith))).trans_eq ?_)
  rw [discreteAlphaSLip_def]; field_simp [hmc.ne']
/-- Stepwise Lipschitz stability of `discreteOptNuBounded` wrt `dist x₁ x₂`. -/
theorem abs_discreteOptNuBounded_sub_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {V : ℝ} (hV : 0 ≤ V) (x₁ x₂ : DiscreteSIRState N) (n : Fin (N + 1)) :
    |discreteOptNuBounded P k hV (x₁.2 k n) - discreteOptNuBounded P k hV (x₂.2 k n)| ≤
      discreteNuLip P * dist x₁ x₂ := by
  have hmc := minCostWeight_pos hP
  have hkr : P.kappa k / (2 * P.cNu k) ≤ maxKappa P / (2 * minCostWeight P) := div_le_div₀
    (maxKappa_nonneg hP) (le_maxKappa P k) (by linarith [hP.cNu_pos k])
    (by linarith [minCostWeight_le_cNu P k])
  have hc (e : SIRState) : |x₁.2 k n e - x₂.2 k n e| ≤ dist x₁ x₂ :=
    (stateVec_abs_apply_le (x₁.2 k n - x₂.2 k n) e).trans (dist_coord_apply_le x₁ x₂ k n).2
  refine (abs_optNuBounded_sub_le hP k hV (x₁.2 k n) (x₂.2 k n)).trans
    ((mul_le_mul hkr (add_le_add (hc .S) (hc .R)) (by positivity)
      (div_nonneg (maxKappa_nonneg hP) (by linarith))).trans_eq ?_)
  rw [discreteNuLip_def]; field_simp [hmc.ne']; ring
private lemma discrete_gronwall_fin_bound {N : ℕ} {dt L Δ : ℝ} (hdt : 0 ≤ dt) (hL : 0 ≤ L)
    (hΔ : 0 ≤ Δ) (u₁ u₂ : Fin (N + 1) → StateVec) (hu0 : u₁ 0 = u₂ 0)
    (hstep : ∀ (m : ℕ) (hm : m < N), ∃ D₁ D₂ : StateVec,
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
private lemma abs_alpha_mul_z_sub_le {z₁ z₂ a₁ a₂ dz da : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) (hdz : |z₁ - z₂| ≤ dz) (hda : |a₁ - a₂| ≤ da) :
    |a₁ * z₁ - a₂ * z₂| ≤ dz + da := by
  rw [show a₁ * z₁ - a₂ * z₂ = a₁ * (z₁ - z₂) + (a₁ - a₂) * z₂ by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg ha₁.1, abs_of_nonneg hz₂.1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha₁.2).trans hdz)
    ((mul_le_of_le_one_right (abs_nonneg _) hz₂.2).trans hda)
private lemma norm_controlledSIRDrift_sub_param_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (k : PopulationGroup) {z₁ z₂ a₁ a₂ nu₁ nu₂ dz da dnu : ℝ} (ha₁ : a₁ ∈ Icc (0 : ℝ) 1)
    (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) (hdz : |z₁ - z₂| ≤ dz) (hda : |a₁ - a₂| ≤ da)
    (hdnu : |nu₁ - nu₂| ≤ dnu) {q : StateVec} (hq : q ∈ ODE.massSimplex SIRState 1) :
    ‖controlledSIRDrift P k z₁ a₁ nu₁ q - controlledSIRDrift P k z₂ a₂ nu₂ q‖ ≤
      2 * (maxBeta P * (dz + da) + maxKappa P * dnu) := by
  have hb := maxBeta_pos hP; have hk := maxKappa_nonneg hP
  have hdz0 : 0 ≤ dz := (abs_nonneg _).trans hdz; have hda0 : 0 ≤ da := (abs_nonneg _).trans hda
  have hdnu0 : 0 ≤ dnu := (abs_nonneg _).trans hdnu
  have hdaz := abs_alpha_mul_z_sub_le ha₁ hz₂ hdz hda
  have hqS : |q .S| ≤ 1 := (abs_of_nonneg (hq.1 .S)).symm ▸ ODE.coord_le_of_mem_massSimplex hq .S
  have hB : |P.beta k * (a₁ * z₁ - a₂ * z₂) * q .S| ≤ maxBeta P * (dz + da) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hP.beta_nonneg k)]
    exact (mul_le_mul (mul_le_mul (le_maxBeta P k) hdaz (abs_nonneg _) hb.le) hqS (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hK : |P.kappa k * (nu₁ - nu₂) * q .S| ≤ maxKappa P * dnu := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hP.kappa_nonneg k)]
    exact (mul_le_mul (mul_le_mul (le_maxKappa P k) hdnu (abs_nonneg _) hk) hqS (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  refine stateVec_norm_le_two_mul (by positivity) fun e ↦ ?_; cases e <;> rw [PiLp.sub_apply]
  · rw [controlledSIRDrift_S, controlledSIRDrift_S, show -(P.beta k * a₁ * z₁) * q .S -
        P.kappa k * nu₁ * q .S + P.eta k * q .R - (-(P.beta k * a₂ * z₂) * q .S -
        P.kappa k * nu₂ * q .S + P.eta k * q .R) = -(P.beta k * (a₁ * z₁ - a₂ * z₂) * q .S) -
        P.kappa k * (nu₁ - nu₂) * q .S by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
  · rw [controlledSIRDrift_I, controlledSIRDrift_I, show P.beta k * a₁ * z₁ * q .S -
        P.gamma k * q .I - (P.beta k * a₂ * z₂ * q .S - P.gamma k * q .I) =
        P.beta k * (a₁ * z₁ - a₂ * z₂) * q .S by ring]; linarith [mul_nonneg hk hdnu0]
  · rw [controlledSIRDrift_R, controlledSIRDrift_R, show P.gamma k * q .I + P.kappa k * nu₁ *
        q .S - P.eta k * q .R - (P.gamma k * q .I + P.kappa k * nu₂ * q .S - P.eta k * q .R) =
        P.kappa k * (nu₁ - nu₂) * q .S by ring]; linarith [mul_nonneg hb.le (add_nonneg hdz0 hda0)]
private lemma stepwise_sweep_diffs {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) {x₁ x₂ : DiscreteSIRState N}
    (hx₁ : x₁ ∈ discreteAlgoDomain N M) (hx₂ : x₂ ∈ discreteAlgoDomain N M)
    (k : PopulationGroup) (m : Fin (N + 1)) :
    let pNat (x : DiscreteSIRState N) l r := if h : r < N + 1 then x.1 l ⟨r, h⟩ else 0
    let z (x : DiscreteSIRState N) := discreteAggregateZ P lam dt (pNat x) k m.1
    let aS (x : DiscreteSIRState N) := discreteOptAlphaS P lam k (gridTime dt m.1) (z x) (x.2 k m)
    let nu (x : DiscreteSIRState N) := discreteOptNuBounded P k hV (x.2 k m)
    (z x₁ ∈ Icc (0 : ℝ) 1 ∧ z x₂ ∈ Icc (0 : ℝ) 1) ∧
    (aS x₁ ∈ Icc (0 : ℝ) 1 ∧ aS x₂ ∈ Icc (0 : ℝ) 1) ∧
    (nu x₁ ∈ Icc (0 : ℝ) V ∧ nu x₂ ∈ Icc (0 : ℝ) V) ∧
    |z x₁ - z x₂| ≤ 6 * maxWeightMass P * dist x₁ x₂ ∧
    |aS x₁ - aS x₂| ≤ discreteAlphaSLip P M * dist x₁ x₂ ∧
    |nu x₁ - nu x₂| ≤ discreteNuLip P * dist x₁ x₂ := by
  have hz₁ := dZ_mem_Icc hP hlam hdt hNdt hx₁ k m; have hz₂ := dZ_mem_Icc hP hlam hdt hNdt hx₂ k m
  have hzd := abs_discreteAggregateZ_sub_le hP hlam hdt hNdt x₁ x₂ k m
  exact ⟨⟨hz₁, hz₂⟩, ⟨discreteOptAlphaS_mem_Icc _ _ _ _ _ _,
      discreteOptAlphaS_mem_Icc _ _ _ _ _ _⟩,
    ⟨discreteOptNuBounded_mem_Icc _ _ _ _, discreteOptNuBounded_mem_Icc _ _ _ _⟩, hzd,
    abs_discreteOptAlphaS_sub_le hP lam k (gridTime dt m.1) hz₁ m (hx₂.2 k m) hzd,
    abs_discreteOptNuBounded_sub_le hP k hV x₁ x₂ m⟩
/-- **Forward sweep error induction** on `discreteAlgoDomain N M`. -/
theorem norm_algoVaccStep_fst_sub_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) (hcfl : discreteAlgoCFL P dt V)
    {x₁ x₂ : DiscreteSIRState N} (hx₁ : x₁ ∈ discreteAlgoDomain N M)
    (hx₂ : x₂ ∈ discreteAlgoDomain N M) (k : PopulationGroup) (n : Fin (N + 1)) :
    ‖(algoVaccStep N P lam dt hV x₁).1 k n - (algoVaccStep N P lam dt hV x₂).1 k n‖ ≤
      (N : ℝ) * dt * discreteForwardPerturb P M *
        Real.exp ((N : ℝ) * dt * discreteForwardLip P V) * dist x₁ x₂ := by
  let z (x : DiscreteSIRState N) (m : Fin (N + 1)) := discreteAggregateZ P lam dt
    (fun j r ↦ if h : r < N + 1 then x.1 j ⟨r, h⟩ else 0) k m.1
  let aS (x : DiscreteSIRState N) m := discreteOptAlphaS P lam k (gridTime dt m.1) (z x m) (x.2 k m)
  let nu (x : DiscreteSIRState N) m := discreteOptNuBounded P k hV (x.2 k m)
  let p (x : DiscreteSIRState N) := eulerForwardSIRSweep N P k dt (z x) (aS x) (nu x)
  have hpmem x (hx : x ∈ discreteAlgoDomain N M) m := eulerForwardSIRSweep_mem_massSimplex hP k hdt
    (fun r ↦ (dZ_mem_Icc hP hlam hdt hNdt hx k r).1)
    (fun r ↦ (discreteOptAlphaS_mem_Icc P lam k (gridTime dt r.1) (z x r) (x.2 k r)).1)
    (fun r ↦ (discreteOptNuBounded_mem_Icc P k hV (x.2 k r)).1)
    (fun r ↦ pointwiseCFL_of_discreteAlgoCFL hP k hdt hcfl (dZ_mem_Icc hP hlam hdt hNdt hx k r)
      (discreteOptAlphaS_mem_Icc P lam k (gridTime dt r.1) (z x r) (x.2 k r))
      (discreteOptNuBounded_mem_Icc P k hV (x.2 k r))) m
  let L_p := discreteForwardLip P V; let Δ := discreteForwardPerturb P M * dist x₁ x₂
  have hLp : 0 ≤ L_p := (discreteForwardLip_pos hP hV).le
  have hΔ : 0 ≤ Δ := mul_nonneg (discretePerturb_nonneg hP hV M).1 dist_nonneg
  have hstep : ∀ (m : ℕ) (hm : m < N), ∃ D₁ D₂ : StateVec,
      p x₁ ⟨m + 1, by omega⟩ - p x₂ ⟨m + 1, by omega⟩ =
        (p x₁ ⟨m, by omega⟩ - p x₂ ⟨m, by omega⟩) + dt • D₁ + dt • D₂ ∧
      ‖D₁‖ ≤ L_p * ‖p x₁ ⟨m, by omega⟩ - p x₂ ⟨m, by omega⟩‖ ∧ ‖D₂‖ ≤ Δ := by
    intro m hm; let mFin : Fin (N + 1) := ⟨m, by omega⟩
    obtain ⟨hz, ha, hnu, hzd, had, hnud⟩ := stepwise_sweep_diffs hP hlam hdt hNdt hV hx₁ hx₂ k mFin
    have hlip := (lipschitzOnWith_controlledSIRDrift hP k hV hz.1 ha.1 hnu.1).dist_le_mul
      (p x₁ mFin) (ODE.massSimplex_subset_boxCube SIRState 1 (hpmem x₁ hx₁ mFin))
      (p x₂ mFin) (ODE.massSimplex_subset_boxCube SIRState 1 (hpmem x₂ hx₂ mFin))
    rw [Real.coe_toNNReal _ (by rw [← discreteForwardLip_def]; exact hLp),
      dist_eq_norm, dist_eq_norm, ← discreteForwardLip_def] at hlip
    refine ⟨_, _, ?_, hlip, (norm_controlledSIRDrift_sub_param_le hP k ha.1 hz.2 hzd had hnud
        (hpmem x₂ hx₂ mFin)).trans_eq (by dsimp only [Δ]; rw [discreteForwardPerturb_def]; ring)⟩
    dsimp only [p]; rw [eulerForwardSIRSweep_succ N P k dt _ _ _ hm,
      eulerForwardSIRSweep_succ N P k dt _ _ _ hm]
    ext e; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      eulerForwardSIRStep_apply]; ring
  exact (discrete_gronwall_fin_bound hdt hLp hΔ (p x₁) (p x₂) rfl hstep n).trans_eq
    (by dsimp only [L_p, Δ]; ring)
private noncomputable def backwardStepDrift (P : EpidemicParams) (lam : Policy)
    (k : PopulationGroup) (t z aS nu : ℝ) (u : StateVec) : StateVec :=
  WithLp.toLp 2 fun e ↦ match e with
    | .S => P.beta k * aS * z * (u .I - u .S) + P.kappa k * nu * (u .R - u .S) +
        P.cLam k * (desiredSocialization P lam k .S t - aS) ^ 2 + P.cNu k * nu ^ 2
    | .I => P.gamma k * (u .R - u .I) + P.cI k
    | .R => P.eta k * (u .S - u .R)
private lemma eulerBackwardSIRStep_eq_add_smul (P : EpidemicParams) (lam : Policy)
    (k : PopulationGroup) (dt t z aS nu : ℝ) (u : StateVec) :
    eulerBackwardSIRStep P lam k dt t z aS nu u =
      u + dt • backwardStepDrift P lam k t z aS nu u := by
  ext e; cases e <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, backwardStepDrift,
    eulerBackwardSIRStep_S, eulerBackwardSIRStep_I, eulerBackwardSIRStep_R]
private lemma norm_backwardStepDrift_sub_state_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) (t : ℝ) {V z aS nu : ℝ} (hV : 0 ≤ V)
    (hz : z ∈ Icc (0 : ℝ) 1) (ha : aS ∈ Icc (0 : ℝ) 1) (hnu : nu ∈ Icc (0 : ℝ) V)
    (u₁ u₂ : StateVec) :
    ‖backwardStepDrift P lam k t z aS nu u₁ - backwardStepDrift P lam k t z aS nu u₂‖ ≤
      sirHJBDriftLip P V * ‖u₁ - u₂‖ := by
  have hb := maxBeta_pos hP; have hg := maxGamma_pos hP
  have he := maxEta_nonneg hP; have hk := maxKappa_nonneg hP
  let L' := maxBeta P + maxKappa P * V + maxGamma P + maxEta P
  have hC : 0 ≤ 2 * L' * ‖u₁ - u₂‖ := mul_nonneg (by dsimp only [L']; positivity) (norm_nonneg _)
  have hba := (mul_le_of_le_one_right (mul_nonneg (hP.beta_nonneg k) ha.1) hz.2).trans
    ((mul_le_of_le_one_right (hP.beta_nonneg k) ha.2).trans (le_maxBeta P k))
  have hknu := mul_le_mul (le_maxKappa P k) hnu.2 hnu.1 hk; have hn0 := norm_nonneg (u₁ - u₂)
  refine (stateVec_norm_le_two_mul hC fun e ↦ ?_).trans_eq
    (by rw [sirHJBDriftLip_def]; dsimp only [L']; ring)
  cases e <;> simp only [PiLp.sub_apply, backwardStepDrift]
  · rw [show (P.beta k * aS * z * (u₁ .I - u₁ .S) + P.kappa k * nu * (u₁ .R - u₁ .S) +
          P.cLam k * (desiredSocialization P lam k .S t - aS) ^ 2 + P.cNu k * nu ^ 2) -
        (P.beta k * aS * z * (u₂ .I - u₂ .S) + P.kappa k * nu * (u₂ .R - u₂ .S) +
          P.cLam k * (desiredSocialization P lam k .S t - aS) ^ 2 + P.cNu k * nu ^ 2) =
        P.beta k * aS * z * ((u₁ - u₂) .I - (u₁ - u₂) .S) +
          P.kappa k * nu * ((u₁ - u₂) .R - (u₁ - u₂) .S) by simp only [PiLp.sub_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg (hP.beta_nonneg k), abs_of_nonneg ha.1, abs_of_nonneg hz.1,
      abs_of_nonneg (hP.kappa_nonneg k), abs_of_nonneg hnu.1]
    have := mul_le_mul hba (abs_sub_apply_le_two_norm (u₁ - u₂) .I .S) (abs_nonneg _) hb.le
    have := mul_le_mul hknu (abs_sub_apply_le_two_norm (u₁ - u₂) .R .S) (abs_nonneg _)
      (mul_nonneg hk hV); dsimp only [L']; nlinarith
  · rw [show P.gamma k * (u₁ .R - u₁ .I) + P.cI k - (P.gamma k * (u₂ .R - u₂ .I) + P.cI k) =
        P.gamma k * ((u₁ - u₂) .R - (u₁ - u₂) .I) by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (hP.gamma_nonneg k)]
    have := mul_le_mul (le_maxGamma P k) (abs_sub_apply_le_two_norm (u₁ - u₂) .R .I)
      (abs_nonneg _) hg.le; dsimp only [L']; nlinarith [mul_nonneg hk hV]
  · rw [show P.eta k * (u₁ .S - u₁ .R) - P.eta k * (u₂ .S - u₂ .R) =
        P.eta k * ((u₁ - u₂) .S - (u₁ - u₂) .R) by simp only [PiLp.sub_apply]; ring,
      abs_mul, abs_of_nonneg (hP.eta_nonneg k)]
    have := mul_le_mul (le_maxEta P k) (abs_sub_apply_le_two_norm (u₁ - u₂) .S .R)
      (abs_nonneg _) he; dsimp only [L']; nlinarith [mul_nonneg hk hV]
private lemma norm_backwardStepDrift_sub_param_le {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) {T t V M z₁ z₂ a₁ a₂ nu₁ nu₂ dz da dnu : ℝ}
    (hlam : IsContinuousPolicy lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (ha₁ : a₁ ∈ Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1)
    (hnu₁ : nu₁ ∈ Icc (0 : ℝ) V) (hnu₂ : nu₂ ∈ Icc (0 : ℝ) V)
    (hdz : |z₁ - z₂| ≤ dz) (hda : |a₁ - a₂| ≤ da) (hdnu : |nu₁ - nu₂| ≤ dnu)
    {u₂ : StateVec} (hu₂ : ‖u₂‖ ≤ M) :
    ‖backwardStepDrift P lam k t z₁ a₁ nu₁ u₂ - backwardStepDrift P lam k t z₂ a₂ nu₂ u₂‖ ≤
      2 * maxBeta P * max M 0 * (dz + da) + 2 * maxCostWeight P * da +
        2 * (maxKappa P * max M 0 + maxCostWeight P * V) * dnu := by
  let w := backwardStepDrift P lam k t z₁ a₁ nu₁ u₂ - backwardStepDrift P lam k t z₂ a₂ nu₂ u₂
  have hnorm_w : ‖w‖ = |w .S| := by
    have hwIR : w .I = 0 ∧ w .R = 0 := by simp [w, PiLp.sub_apply, backwardStepDrift]
    rw [← sq_eq_sq₀ (norm_nonneg w) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq, sum_SIRState,
      hwIR.1, hwIR.2, sq_abs]; ring
  have hda0 : 0 ≤ da := (abs_nonneg _).trans hda; have hdnu0 : 0 ≤ dnu := (abs_nonneg _).trans hdnu
  have hdz0 : 0 ≤ dz := (abs_nonneg _).trans hdz
  have hdaz := abs_alpha_mul_z_sub_le ha₁ hz₂ hdz hda
  have hd := desiredSocialization_mem_Icc hP hlam k .S ht
  have ha_sq : |(desiredSocialization P lam k .S t - a₁) ^ 2 -
      (desiredSocialization P lam k .S t - a₂) ^ 2| ≤ 2 * da := by
    set dS := desiredSocialization P lam k .S t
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
  have hu2_bnd (e : SIRState) : |u₂ e - u₂ .S| ≤ 2 * max M 0 := by
    rw [max_eq_left ((norm_nonneg _).trans hu₂)]
    exact (abs_sub_apply_le_two_norm u₂ e .S).trans (by linarith)
  rw [hnorm_w, show w .S = P.beta k * (a₁ * z₁ - a₂ * z₂) * (u₂ .I - u₂ .S) +
      P.kappa k * (nu₁ - nu₂) * (u₂ .R - u₂ .S) + P.cLam k * ((desiredSocialization P lam k .S t -
        a₁) ^ 2 - (desiredSocialization P lam k .S t - a₂) ^ 2) +
      P.cNu k * (nu₁ ^ 2 - nu₂ ^ 2) by simp only [w, PiLp.sub_apply, backwardStepDrift]; ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_add_le _ _) le_rfl)) le_rfl |>.trans ?_)
  simp only [abs_mul, abs_of_nonneg (hP.beta_nonneg k), abs_of_nonneg (hP.kappa_nonneg k),
    abs_of_nonneg (hP.cLam_pos k).le, abs_of_nonneg (hP.cNu_pos k).le]
  have hb := maxBeta_pos hP; have hk := maxKappa_nonneg hP; have hcw := maxCostWeight_pos hP
  have := mul_le_mul (mul_le_mul (le_maxBeta P k) hdaz (abs_nonneg _) hb.le) (hu2_bnd .I)
    (abs_nonneg _) (by positivity)
  have := mul_le_mul (mul_le_mul (le_maxKappa P k) hdnu (abs_nonneg _) hk) (hu2_bnd .R)
    (abs_nonneg _) (by positivity)
  have := mul_le_mul (cLam_le_maxCostWeight P k) ha_sq (abs_nonneg _) hcw.le
  have := mul_le_mul (cNu_le_maxCostWeight P k) hnu_sq (abs_nonneg _) hcw.le; linarith
/-- **Backward sweep error induction** preserving coefficient `1` on `uNext₁ - uNext₂`. -/
theorem norm_algoVaccStep_snd_sub_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hV : 0 ≤ V) (hcfl : discreteAlgoCFL P dt V)
    (hM : discreteAlgoValueBound P N dt V ≤ M) {x₁ x₂ : DiscreteSIRState N}
    (hx₁ : x₁ ∈ discreteAlgoDomain N M) (hx₂ : x₂ ∈ discreteAlgoDomain N M)
    (k : PopulationGroup) (n : Fin (N + 1)) :
    ‖(algoVaccStep N P lam dt hV x₁).2 k n - (algoVaccStep N P lam dt hV x₂).2 k n‖ ≤
      (N : ℝ) * dt * discreteBackwardPerturb P V M *
        Real.exp ((N : ℝ) * dt * sirHJBDriftLip P V) * dist x₁ x₂ := by
  have hx₂' := mapsTo_algoVaccStep hP hlam hdt hNdt hV hcfl hM hx₂
  let z (x : DiscreteSIRState N) (m : Fin (N + 1)) := discreteAggregateZ P lam dt
    (fun j r ↦ if h : r < N + 1 then x.1 j ⟨r, h⟩ else 0) k m.1
  let aS (x : DiscreteSIRState N) m := discreteOptAlphaS P lam k (gridTime dt m.1) (z x m) (x.2 k m)
  let nu (x : DiscreteSIRState N) m := discreteOptNuBounded P k hV (x.2 k m)
  let u (x : DiscreteSIRState N) : Fin (N + 1) → StateVec :=
    fun d ↦ eulerBackwardSIRSweep N P lam k dt (z x) (aS x) (nu x) ⟨N - d.1, by omega⟩
  let L_u := sirHJBDriftLip P V; let Δ := discreteBackwardPerturb P V M * dist x₁ x₂
  have hLu : 0 ≤ L_u := (sirHJBDriftLip_pos hP hV).le
  have hΔ : 0 ≤ Δ := mul_nonneg (discretePerturb_nonneg hP hV M).2 dist_nonneg
  have hu0 : u x₁ 0 = u x₂ 0 := by simp [u, eulerBackwardSIRSweep_last]
  have hstep : ∀ (d : ℕ) (hd : d < N), ∃ B₁ B₂ : StateVec,
      u x₁ ⟨d + 1, by omega⟩ - u x₂ ⟨d + 1, by omega⟩ =
        (u x₁ ⟨d, by omega⟩ - u x₂ ⟨d, by omega⟩) + dt • B₁ + dt • B₂ ∧
      ‖B₁‖ ≤ L_u * ‖u x₁ ⟨d, by omega⟩ - u x₂ ⟨d, by omega⟩‖ ∧ ‖B₂‖ ≤ Δ := by
    intro d hd; let m : ℕ := N - (d + 1); have hm : m < N := by omega
    let mFin : Fin (N + 1) := ⟨m, by omega⟩; let nextFin : Fin (N + 1) := ⟨N - d, by omega⟩
    obtain ⟨hz, ha, hnu, hzd, had, hnud⟩ := stepwise_sweep_diffs hP hlam hdt hNdt hV hx₁ hx₂ k mFin
    have hstate := norm_backwardStepDrift_sub_state_le hP lam k (gridTime dt m) hV
      hz.1 ha.1 hnu.1 (u x₁ ⟨d, by omega⟩) (u x₂ ⟨d, by omega⟩)
    have hparam : ‖backwardStepDrift P lam k (gridTime dt m) (z x₁ mFin) (aS x₁ mFin)
          (nu x₁ mFin) (u x₂ ⟨d, by omega⟩) - backwardStepDrift P lam k (gridTime dt m)
          (z x₂ mFin) (aS x₂ mFin) (nu x₂ mFin) (u x₂ ⟨d, by omega⟩)‖ ≤ Δ :=
      (norm_backwardStepDrift_sub_param_le hP lam k hlam (gridTime_mem_Icc_of_le hdt hNdt mFin)
        ha.1 ha.2 hz.2 hnu.1 hnu.2 hzd had hnud (hx₂'.2 k nextFin)).trans_eq
        (by dsimp only [Δ]; rw [discreteBackwardPerturb_def]; ring)
    refine ⟨_, _, ?_, hstate, hparam⟩
    dsimp only [u]; rw [eulerBackwardSIRSweep_step N P lam k dt _ _ _ hm,
      eulerBackwardSIRSweep_step N P lam k dt _ _ _ hm, show (⟨m + 1, by omega⟩ : Fin (N + 1)) =
        nextFin from Fin.ext (by dsimp [m, nextFin]; omega), eulerBackwardSIRStep_eq_add_smul,
      eulerBackwardSIRStep_eq_add_smul]
    ext e; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsub : (⟨N - (N - n.1), by omega⟩ : Fin (N + 1)) = n := Fin.ext (by dsimp; omega)
  have hueq : ‖u x₁ ⟨N - n.1, by omega⟩ - u x₂ ⟨N - n.1, by omega⟩‖ =
      ‖(algoVaccStep N P lam dt hV x₁).2 k n - (algoVaccStep N P lam dt hV x₂).2 k n‖ := by
    simp only [u, hsub]; rfl
  exact hueq ▸ (discrete_gronwall_fin_bound hdt hLu hΔ (u x₁) (u x₂) hu0 hstep
    ⟨N - n.1, by omega⟩).trans_eq (by dsimp only [L_u, Δ]; ring)
/-- **Full-step Lipschitz contraction estimate for `algoVaccStep`** on `discreteAlgoDomain N M`. -/
theorem dist_algoVaccStep_le {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T T_max dt V M : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V)
    (hcfl : discreteAlgoCFL P dt V) (hM : discreteAlgoValueBound P N dt V ≤ M)
    {x₁ x₂ : DiscreteSIRState N} (hx₁ : x₁ ∈ discreteAlgoDomain N M)
    (hx₂ : x₂ ∈ discreteAlgoDomain N M) :
    dist (algoVaccStep N P lam dt hV x₁) (algoVaccStep N P lam dt hV x₂) ≤
      ((N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M) * dist x₁ x₂ := by
  have hC : 0 ≤ ((N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M) * dist x₁ x₂ := mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hdt) (discreteAlgoSweepCoeff_nonneg hP V T_max M))
    dist_nonneg
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨(dist_pi_le_iff hC).mpr fun k ↦ (dist_pi_le_iff hC).mpr fun n ↦ ?_,
      (dist_pi_le_iff hC).mpr fun k ↦ (dist_pi_le_iff hC).mpr fun n ↦ ?_⟩ <;> rw [dist_eq_norm]
  · refine (norm_algoVaccStep_fst_sub_le hP hlam hdt hNdt hV hcfl hx₁ hx₂ k n).trans ?_
    rw [mul_assoc ((N : ℝ) * dt), discreteAlgoSweepCoeff_def]; gcongr
    exact le_max_of_le_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hNdt_max (discreteForwardLip_pos hP hV).le))
      (discretePerturb_nonneg hP hV M).1)
  · refine (norm_algoVaccStep_snd_sub_le hP hlam hdt hNdt hV hcfl hM hx₁ hx₂ k n).trans ?_
    rw [mul_assoc ((N : ℝ) * dt), discreteAlgoSweepCoeff_def]; gcongr
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hNdt_max (sirHJBDriftLip_pos hP hV).le))
      (discretePerturb_nonneg hP hV M).2)

/-! ### 4. Concrete Fixed-Point Convergence, Finite Termination, and Euler Consistency -/

/-- Concrete Banach fixed-point convergence for the discrete forward-backward iteration
`algoVaccStep` on `discreteAlgoDomain N M`. -/
theorem existsUnique_fixedPoint_algoVaccStep {N : ℕ} {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T T_max dt V M : ℝ}
    (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt) (hNdt : (N : ℝ) * dt ≤ T)
    (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V) (hcfl : discreteAlgoCFL P dt V)
    (hM : discreteAlgoValueBound P N dt V ≤ M)
    (hcontr : (N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M < 1) :
    let Φ := algoVaccStep N P lam dt hV
    let L := (N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M
    ∃ x_star ∈ discreteAlgoDomain N M, Φ x_star = x_star ∧
      (∀ y ∈ discreteAlgoDomain N M, Φ y = y → y = x_star) ∧
      ∀ x₀ ∈ discreteAlgoDomain N M,
        (∀ j : ℕ, dist (Φ^[j] x₀) x_star ≤ L ^ j * dist x₀ x_star) ∧
        Tendsto (fun j ↦ Φ^[j] x₀) atTop (𝓝 x_star) :=
  existsUnique_fixedPoint_algoVacc (isClosed_discreteAlgoDomain N M)
    (nonempty_discreteAlgoDomain hP N ((discreteAlgoValueBound_nonneg hP N hdt V).trans hM))
    (mapsTo_algoVaccStep hP hlam hdt hNdt hV hcfl hM)
    (fun _ hx₁ _ hx₂ ↦ dist_algoVaccStep_le hP hlam hdt hNdt hNdt_max hV hcfl hM hx₁ hx₂)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hdt) (discreteAlgoSweepCoeff_nonneg hP V T_max M))
    hcontr

/-- Concrete Banach fixed-point convergence for `algoVaccStep` under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem existsUnique_fixedPoint_algoVaccStep_of_boundedPolicy {N : ℕ} {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T T_max dt V M barLam : ℝ}
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V)
    (hcfl : discreteAlgoCFL P dt V) (hM : discreteAlgoValueBound P N dt V ≤ M)
    (hcontr : (N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M < 1) :
    let Φ := algoVaccStep N P lam dt hV
    let L := (N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M
    ∃ x_star ∈ discreteAlgoDomain N M, Φ x_star = x_star ∧
      (∀ y ∈ discreteAlgoDomain N M, Φ y = y → y = x_star) ∧
      ∀ x₀ ∈ discreteAlgoDomain N M,
        (∀ j : ℕ, dist (Φ^[j] x₀) x_star ≤ L ^ j * dist x₀ x_star) ∧
        Tendsto (fun j ↦ Φ^[j] x₀) atTop (𝓝 x_star) :=
  existsUnique_fixedPoint_algoVaccStep hP (hlam.toContinuous hbar) hdt hNdt hNdt_max hV hcfl hM
    hcontr

/-- Concrete finite termination of the discrete forward-backward iteration `algoVaccStep`. -/
theorem algoVaccStep_finite_termination {N : ℕ} {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T T_max dt V M eps : ℝ} (hlam : IsContinuousPolicy lam T) (hdt : 0 ≤ dt)
    (hNdt : (N : ℝ) * dt ≤ T) (hNdt_max : (N : ℝ) * dt ≤ T_max) (hV : 0 ≤ V)
    (hcfl : discreteAlgoCFL P dt V) (hM : discreteAlgoValueBound P N dt V ≤ M)
    (hcontr : (N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M < 1) (heps : 0 < eps)
    {x₀ : DiscreteSIRState N} (hx₀ : x₀ ∈ discreteAlgoDomain N M) :
    let Φ := algoVaccStep N P lam dt hV
    let L := (N : ℝ) * dt * discreteAlgoSweepCoeff P V T_max M
    ∃ J : ℕ, L ^ J * dist (Φ x₀) x₀ ≤ eps ∧ ∀ j ≥ J,
      ‖Φ^[j + 1] x₀ - Φ^[j] x₀‖ ≤ eps ∧
      ∀ k : PopulationGroup,
        dist ((Φ^[j + 1] x₀).1 k) ((Φ^[j] x₀).1 k) ≤ eps ∧
        dist ((Φ^[j + 1] x₀).2 k) ((Φ^[j] x₀).2 k) ≤ eps := by
  obtain ⟨J, hJ_rate, hJ⟩ := algoVacc_finite_termination
    (mapsTo_algoVaccStep hP hlam hdt hNdt hV hcfl hM)
    (fun _ hx₁ _ hx₂ ↦ dist_algoVaccStep_le hP hlam hdt hNdt hNdt_max hV hcfl hM hx₁ hx₂)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hdt) (discreteAlgoSweepCoeff_nonneg hP V T_max M))
    hcontr heps hx₀
  refine ⟨J, hJ_rate, fun j hj ↦ ⟨?_, hJ j hj⟩⟩; rw [← dist_eq_norm, Prod.dist_eq, max_le_iff]
  exact ⟨(dist_pi_le_iff heps.le).mpr fun k ↦ (hJ j hj k).1,
    (dist_pi_le_iff heps.le).mpr fun k ↦ (hJ j hj k).2⟩
/-- **Euler consistency of a fixed point** `x_star` of `algoVaccStep`. -/
theorem fixedPoint_algoVaccStep_euler_equations {N : ℕ} {P : EpidemicParams} {lam : Policy}
    {dt V : ℝ} (hV : 0 ≤ V) {x_star : DiscreteSIRState N}
    (hfix : algoVaccStep N P lam dt hV x_star = x_star) :
    let pNat := fun l m ↦ if h : m < N + 1 then x_star.1 l ⟨m, h⟩ else 0
    let z := fun k (n : Fin (N + 1)) ↦ discreteAggregateZ P lam dt pNat k n.1
    let aS := fun k n ↦ discreteOptAlphaS P lam k (gridTime dt n.1) (z k n) (x_star.2 k n)
    let nu := fun k n ↦ discreteOptNuBounded P k hV (x_star.2 k n)
    (∀ k : PopulationGroup, x_star.1 k 0 = P.p0 k) ∧
    (∀ k : PopulationGroup, x_star.2 k ⟨N, Nat.lt_succ_self N⟩ = 0) ∧
    (∀ k : PopulationGroup, ∀ (n : ℕ) (hn : n < N),
      x_star.1 k ⟨n + 1, by omega⟩ = eulerForwardSIRStep P k dt (z k ⟨n, by omega⟩)
        (aS k ⟨n, by omega⟩) (nu k ⟨n, by omega⟩) (x_star.1 k ⟨n, by omega⟩)) ∧
    (∀ k : PopulationGroup, ∀ (n : ℕ) (hn : n < N),
      x_star.2 k ⟨n, by omega⟩ = eulerBackwardSIRStep P lam k dt (gridTime dt n)
        (z k ⟨n, by omega⟩) (aS k ⟨n, by omega⟩) (nu k ⟨n, by omega⟩)
        (x_star.2 k ⟨n + 1, by omega⟩)) := by
  intro pNat z aS nu
  have h1 k n : eulerForwardSIRSweep N P k dt (z k) (aS k) (nu k) n = x_star.1 k n :=
    congrFun (congrFun (congrArg Prod.fst hfix) k) n
  have h2 k n : eulerBackwardSIRSweep N P lam k dt (z k) (aS k) (nu k) n = x_star.2 k n :=
    congrFun (congrFun (congrArg Prod.snd hfix) k) n
  refine ⟨fun k ↦ (h1 k 0).symm.trans (eulerForwardSIRSweep_zero _ _ _ _ _ _ _),
    fun k ↦ (h2 k ⟨N, Nat.lt_succ_self N⟩).symm.trans (eulerBackwardSIRSweep_last _ _ _ _ _ _ _ _),
    fun k n hn ↦ (h1 k ⟨n + 1, by omega⟩).symm.trans
      ((eulerForwardSIRSweep_succ N P k dt (z k) (aS k) (nu k) hn).trans
        (by rw [h1 k ⟨n, by omega⟩])),
    fun k n hn ↦ (h2 k ⟨n, by omega⟩).symm.trans
      ((eulerBackwardSIRSweep_step N P lam k dt (z k) (aS k) (nu k) hn).trans
        (by rw [h2 k ⟨n + 1, by omega⟩]))⟩

/-! ### 5. Calibrated Non-Vacuity Witness (`N = 2`, `V = 1`) -/

/-- **Calibrated non-vacuity convergence witness** for `calibratedSIRParams`, `N = 2`, `V = 1`. -/
theorem calibratedSIRParams_algoVaccStep_convergence :
    let P := calibratedSIRParams
    let lam := permissivePolicy
    let M : ℝ := 1
    ∃ dt > 0, (2 : ℝ) * dt ≤ 1 ∧ discreteAlgoCFL P dt 1 ∧
      discreteAlgoValueBound P 2 dt 1 ≤ M ∧
      (2 : ℝ) * dt * discreteAlgoSweepCoeff P 1 1 M < 1 ∧
      (∃ x_star ∈ discreteAlgoDomain 2 M,
        algoVaccStep 2 P lam dt zero_le_one x_star = x_star ∧
        (∀ y ∈ discreteAlgoDomain 2 M,
          algoVaccStep 2 P lam dt zero_le_one y = y → y = x_star) ∧
        (∀ k : PopulationGroup, x_star.1 k 0 = P.p0 k) ∧
        (∀ k : PopulationGroup, x_star.2 k ⟨2, by decide⟩ = 0) ∧
        (∀ x₀ ∈ discreteAlgoDomain 2 M,
          Tendsto (fun j ↦ (algoVaccStep 2 P lam dt zero_le_one)^[j] x₀) atTop (𝓝 x_star))) ∧
      (∀ eps > 0, ∀ x₀ ∈ discreteAlgoDomain 2 M, ∃ J : ℕ, ∀ j ≥ J,
        ‖(algoVaccStep 2 P lam dt zero_le_one)^[j + 1] x₀ -
          (algoVaccStep 2 P lam dt zero_le_one)^[j] x₀‖ ≤ eps) := by
  intro P lam M; have hP := isAdmissibleParams_calibratedSIRParams
  have hlam := isContinuousPolicy_permissivePolicy 1
  have := maxBeta_pos hP; have := maxKappa_nonneg hP; have := maxGamma_pos hP
  have := maxEta_nonneg hP; have := maxCostWeight_pos hP
  have := discreteAlgoSweepCoeff_nonneg hP 1 1 M
  let D : ℝ := 3 + maxBeta P + maxKappa P + maxGamma P + maxEta P +
    8 * maxCostWeight P + 2 * discreteAlgoSweepCoeff P 1 1 M
  have hD : 0 < D := by dsimp only [D]; positivity
  let dt : ℝ := 1 / D; have hdt : 0 < dt := one_div_pos.mpr hD
  have hdt_le {a : ℝ} (ha : a ≤ D) : a * dt ≤ 1 := by
    dsimp only [dt]; rw [mul_one_div, div_le_one hD]; exact ha
  have hNdt : (2 : ℝ) * dt ≤ 1 := hdt_le (by dsimp only [D]; linarith)
  have hcfl : discreteAlgoCFL P dt 1 := by
    rw [discreteAlgoCFL_iff]; refine ⟨?_, ?_, ?_⟩ <;> rw [mul_comm dt] <;>
      exact hdt_le (by dsimp only [D]; linarith)
  have hM : discreteAlgoValueBound P 2 dt 1 ≤ M := by
    rw [discreteAlgoValueBound_def]; dsimp only [M]; push_cast
    rw [show 2 * (2 * dt * (maxCostWeight P * (1 + (1 : ℝ) ^ 2))) = (8 * maxCostWeight P) * dt by
      ring]; exact hdt_le (by dsimp only [D]; linarith)
  have hcontr : (2 : ℝ) * dt * discreteAlgoSweepCoeff P 1 1 M < 1 := by
    dsimp only [dt]; rw [show (2 : ℝ) * (1 / D) * discreteAlgoSweepCoeff P 1 1 M =
        (2 * discreteAlgoSweepCoeff P 1 1 M) / D by ring, div_lt_one hD]; dsimp only [D]; linarith
  have hNdt' : (2 : ℕ) * dt ≤ 1 := by simpa only [Nat.cast_ofNat] using hNdt
  have hcontr' : (2 : ℕ) * dt * discreteAlgoSweepCoeff P 1 1 M < 1 := by
    simpa only [Nat.cast_ofNat] using hcontr
  obtain ⟨x_star, hx_mem, hfix, huniq, hconv⟩ := existsUnique_fixedPoint_algoVaccStep hP hlam
    hdt.le hNdt' hNdt' zero_le_one hcfl hM hcontr'
  obtain ⟨hp0, huN, -, -⟩ := fixedPoint_algoVaccStep_euler_equations zero_le_one hfix
  refine ⟨dt, hdt, hNdt, hcfl, hM, hcontr, ⟨x_star, hx_mem, hfix, huniq, hp0, huN,
    fun x₀ hx₀ ↦ (hconv x₀ hx₀).2⟩, fun eps heps x₀ hx₀ ↦ ?_⟩
  obtain ⟨J, -, hJ⟩ := algoVaccStep_finite_termination hP hlam hdt.le hNdt' hNdt' zero_le_one hcfl
    hM hcontr' heps hx₀; exact ⟨J, fun j hj ↦ (hJ j hj).1⟩

end Papers.arxiv_2512_23188
