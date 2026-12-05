/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Francesco Micheli, Anastasios Tsiamis, and John Lygeros, "Semismooth Newton
Methods for Risk-Averse Markov Decision Processes", arXiv:2501.13612v1 (2025-01-23),
https://arxiv.org/abs/2501.13612. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DampedStochastic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import PaperLib.Probability.SublinearExpectation.Duality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Risk-Averse Markov Decision Processes and Bellman Operators

Foundational theory for discounted infinite-horizon risk-averse Markov decision processes on
finite state and action spaces with stationary Markov coherent risk measures:

1. **Coherent risk-transition maps and dual representation**: `IsRiskTransitionMap`,
   `dualRiskSet`, `dualRiskArgmax`, `supportRiskMap`, exact dual attainment
   `χ v q = max_{p ∈ dualRiskSet χ q} ⟨v, p⟩`, compactness and convexity of `dualRiskSet`, and
   exact converse bijection `dualRiskSet (supportRiskMap 𝒫) q = 𝒫 q`.
2. **Risk-averse Bellman operators and trajectory nested Markov risk**: admissible stationary
   deterministic policies `RiskPolicy`, policy operator `policyRiskOp` (`D_π`), optimal operator
   `optRiskOp` (`D`), greedy policies `IsRiskGreedyPolicy`, finite-horizon trajectory Markov risk
   `trajRisk` and discounted trajectory cost `horizonCost`, recursive unrolling, and convergence to
   the infinite-horizon fixed point.
3. **Contraction, fixed points, constant shift, and risk-neutral bridge**: monotonicity,
   `γ`-contractivity in `‖·‖`, unique fixed points `policyRiskValue` and `optRiskValue`,
   superharmonic/subharmonic verification principles, policy improvement, constant-shift
   equivariance for iterates of `D` and `D_π`, and exact specialization to
   `ProbabilityTheory.policyValue` and `ProbabilityTheory.optValue`.

## Main declarations

- `Papers.arxiv_2501_13612.IsRiskTransitionMap`,
  `Papers.arxiv_2501_13612.dualRiskSet`,
  `Papers.arxiv_2501_13612.dualRiskArgmax`,
  `Papers.arxiv_2501_13612.supportRiskMap`,
  `Papers.arxiv_2501_13612.expectedRisk`,
  `Papers.arxiv_2501_13612.exists_mem_dualRiskSet_dotProduct_eq`,
  `Papers.arxiv_2501_13612.dualRiskSet_supportRiskMap`.
- `Papers.arxiv_2501_13612.RiskPolicy`,
  `Papers.arxiv_2501_13612.riskActionVal`,
  `Papers.arxiv_2501_13612.policyRiskOp`,
  `Papers.arxiv_2501_13612.optRiskOp`,
  `Papers.arxiv_2501_13612.IsRiskGreedyPolicy`,
  `Papers.arxiv_2501_13612.trajRisk`,
  `Papers.arxiv_2501_13612.horizonCost`,
  `Papers.arxiv_2501_13612.trajRisk_horizonCost_eq_iterate`,
  `Papers.arxiv_2501_13612.tendsto_trajRisk_horizonCost`.
- `Papers.arxiv_2501_13612.policyRiskOp_mono`,
  `Papers.arxiv_2501_13612.optRiskOp_mono`,
  `Papers.arxiv_2501_13612.norm_policyRiskOp_sub_le`,
  `Papers.arxiv_2501_13612.norm_optRiskOp_sub_le`,
  `Papers.arxiv_2501_13612.policyRiskValue`,
  `Papers.arxiv_2501_13612.optRiskValue`,
  `Papers.arxiv_2501_13612.exists_policyRiskValue_eq_optRiskValue`,
  `Papers.arxiv_2501_13612.iterate_optRiskOp_add_const`,
  `Papers.arxiv_2501_13612.iterate_policyRiskOp_add_const`,
  `Papers.arxiv_2501_13612.isRiskGreedyPolicy_add_const`.

## Source correspondence

Formalizes Section 2 (`\label{sec:problem_setting}`) of
`autosam.tex`:
- `(1)` (`\label{eq:risk-neutral_DP_of}`): `policyRiskOp_expectedRisk`,
  `policyRiskValue_expectedRisk`, `optRiskOp_expectedRisk_univ`, `optRiskValue_expectedRisk_univ`.
- `(2)`–`(4)` (`\label{eq:obj_fun}`, `\label{eq:sigma_equivalence}`, `\label{eq:markovian_rho}`):
  `trajRisk`, `horizonCost`, `trajRisk_one_eq`, `trajRisk_horizonCost_eq_iterate`,
  `tendsto_trajRisk_horizonCost`.
- `(5)` (`\label{eq:dual_rewrite}`): `dualRiskSet`, `exists_mem_dualRiskSet_dotProduct_eq`,
  `dualRiskSet_attains_sup`, `eq_sSup_dualRiskSet`, `supportRiskMap`, `dualRiskSet_supportRiskMap`.
- `(6)`–`(7)` (`\label{eq:risk-averse_BE_pi}`, `\label{eq:risk-averse_BE}`): `policyRiskOp`,
  `optRiskOp`, `isLeast_range_policyRiskOp`.
- Lemma 2.1 (`\label{lemma:fundamental_properties_D}`): `policyRiskOp_mono`, `optRiskOp_mono`,
  `norm_policyRiskOp_sub_le`, `norm_optRiskOp_sub_le`, `contractingWith_policyRiskOp`,
  `contractingWith_optRiskOp`, `policyRiskValue`, `optRiskValue`, `optRiskValue_unique`,
  `policyRiskValue_unique`, `exists_policyRiskValue_eq_optRiskValue`.
- Lemma 2.2 (`\label{lm:constant_shift_D}`, `(8)`–`(9)`): `iterate_optRiskOp_add_const`,
  `iterate_policyRiskOp_add_const`, `isRiskGreedyPolicy_add_const`.
- `(11)`–`(12)` (`\label{eq:compact_riskaverse_BE}` and risk-averse value iteration):
  `optRiskOp_eq_self_iff_eq_optRiskValue`, `norm_iterate_optRiskOp_sub_optRiskValue_le`.
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2501_13612

/-! ### Coherent Risk-Transition Maps and Dual Representation -/

section RiskTransitionBasic

variable {S : Type*}

/-- A risk-transition mapping `χ : (S → ℝ) → PMF S → ℝ` induces a coherent risk measure on
`S → ℝ` relative to the constant unit vector `1` for every transition distribution `q : PMF S`. -/
def IsRiskTransitionMap (χ : (S → ℝ) → PMF S → ℝ) : Prop :=
  ∀ q : PMF S, IsCoherentRiskMeasure (1 : S → ℝ) (fun v ↦ χ v q)

/-- Definitional unfolding of `IsRiskTransitionMap`. -/
theorem isRiskTransitionMap_def (χ : (S → ℝ) → PMF S → ℝ) :
    IsRiskTransitionMap χ = ∀ q : PMF S, IsCoherentRiskMeasure (1 : S → ℝ) (fun v ↦ χ v q) := rfl

/-- Equivalence characterization of `IsRiskTransitionMap`. -/
@[simp, grind =]
theorem isRiskTransitionMap_iff {χ : (S → ℝ) → PMF S → ℝ} :
    IsRiskTransitionMap χ ↔ ∀ q : PMF S, IsCoherentRiskMeasure (1 : S → ℝ) (fun v ↦ χ v q) :=
  Iff.rfl

theorem IsRiskTransitionMap.isCoherentRiskMeasure {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) :
    IsCoherentRiskMeasure (1 : S → ℝ) (fun v ↦ χ v q) :=
  hχ q

theorem IsRiskTransitionMap.isSublinearExpectation {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) :
    IsSublinearExpectation (1 : S → ℝ) (fun v ↦ χ v q) :=
  (hχ q).isSublinearExpectation

theorem IsRiskTransitionMap.isConvexRiskMeasure {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) :
    IsConvexRiskMeasure (1 : S → ℝ) (fun v ↦ χ v q) :=
  (hχ q).isConvexRiskMeasure

theorem IsRiskTransitionMap.monotone {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) : Monotone (fun v ↦ χ v q) :=
  (hχ q).monotone

theorem IsRiskTransitionMap.map_add_const {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v : S → ℝ) (c : ℝ) :
    χ (v + Function.const S c) q = χ v q + c := by
  have h : v + Function.const S c = v + c • (1 : S → ℝ) := by ext s; simp
  rw [h]
  exact (hχ q).map_add_smul v c

theorem IsRiskTransitionMap.map_smul_of_nonneg {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) {c : ℝ} (hc : 0 ≤ c) (v : S → ℝ) :
    χ (c • v) q = c * χ v q :=
  (hχ q).map_smul_of_nonneg hc v

theorem IsRiskTransitionMap.map_add_le {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v w : S → ℝ) :
    χ (v + w) q ≤ χ v q + χ w q :=
  (hχ q).map_add_le v w

theorem IsRiskTransitionMap.map_zero {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) : χ 0 q = 0 :=
  (hχ q).map_zero

end RiskTransitionBasic

section RiskTransitionDual

variable {S : Type*} [Fintype S]

theorem IsRiskTransitionMap.abs_sub_le_norm {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v w : S → ℝ) :
    |χ v q - χ w q| ≤ ‖v - w‖ := by
  refine (hχ.isSublinearExpectation q).abs_sub_le_norm (fun z s ↦ ?_) v w
  change z s ≤ ‖z‖ * 1
  rw [mul_one]
  exact (le_abs_self (z s)).trans (norm_le_pi_norm z s)

theorem IsRiskTransitionMap.lipschitzWith {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) : LipschitzWith 1 (fun v ↦ χ v q) :=
  LipschitzWith.of_dist_le_mul fun v w ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hχ.abs_sub_le_norm q v w

end RiskTransitionDual

section RiskTransitionContinuous

theorem IsRiskTransitionMap.continuous {S : Type*} [Finite S] {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) : Continuous (fun v ↦ χ v q) :=
  have : Fintype S := Fintype.ofFinite S
  (hχ.lipschitzWith q).continuous

end RiskTransitionContinuous

section RiskTransitionDual

variable {S : Type*} [Fintype S]

/-- The credal dual set of probability vectors `p` on `S` dominated by `v ↦ χ v q`:
`dualRiskSet χ q = {p : S → ℝ | Matrix.IsProbVec p ∧ ∀ v : S → ℝ, v ⬝ᵥ p ≤ χ v q}`. -/
def dualRiskSet (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) : Set (S → ℝ) :=
  {p : S → ℝ | Matrix.IsProbVec p ∧ ∀ v : S → ℝ, v ⬝ᵥ p ≤ χ v q}

/-- Definitional unfolding of `dualRiskSet`. -/
theorem dualRiskSet_def (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) :
    dualRiskSet χ q = {p : S → ℝ | Matrix.IsProbVec p ∧ ∀ v : S → ℝ, v ⬝ᵥ p ≤ χ v q} := rfl

/-- Membership characterization for `dualRiskSet`. -/
@[simp, grind =]
theorem mem_dualRiskSet_iff {χ : (S → ℝ) → PMF S → ℝ} {q : PMF S} {p : S → ℝ} :
    p ∈ dualRiskSet χ q ↔ Matrix.IsProbVec p ∧ ∀ v : S → ℝ, v ⬝ᵥ p ≤ χ v q :=
  Iff.rfl

theorem dualRiskSet_subset_isProbVec (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) :
    dualRiskSet χ q ⊆ {p : S → ℝ | Matrix.IsProbVec p} := fun _ hp ↦ hp.1

theorem convex_isProbVec : Convex ℝ {p : S → ℝ | Matrix.IsProbVec p} := by
  rintro u hu v hv a b ha hb hab
  exact hu.convexComb hv ha hb hab

theorem isClosed_isProbVec : IsClosed {p : S → ℝ | Matrix.IsProbVec p} := by
  have heq : {p : S → ℝ | Matrix.IsProbVec p} =
      (⋂ s : S, {p : S → ℝ | 0 ≤ p s}) ∩ {p : S → ℝ | ∑ s : S, p s = 1} := by
    ext p; simp [Matrix.isProbVec_iff]
  rw [heq]
  refine (isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_eq ?_ continuous_const)
  fun_prop

theorem isCompact_isProbVec : IsCompact {p : S → ℝ | Matrix.IsProbVec p} := by
  refine (isCompact_univ_pi fun _ : S ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_isProbVec fun p hp s _ ↦ ⟨hp.nonneg s, hp.le_one s⟩

private lemma dotProduct_smul_add_smul (v p₁ p₂ : S → ℝ) (a b : ℝ) :
    v ⬝ᵥ (a • p₁ + b • p₂) = a * (v ⬝ᵥ p₁) + b * (v ⬝ᵥ p₂) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring

theorem convex_dualRiskSet (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) :
    Convex ℝ (dualRiskSet χ q) := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hp₁.1.convexComb hp₂.1 ha hb hab, fun v ↦ ?_⟩
  rw [dotProduct_smul_add_smul]
  calc a * (v ⬝ᵥ p₁) + b * (v ⬝ᵥ p₂)
      ≤ a * χ v q + b * χ v q :=
        add_le_add (mul_le_mul_of_nonneg_left (hp₁.2 v) ha) (mul_le_mul_of_nonneg_left (hp₂.2 v) hb)
    _ = (a + b) * χ v q := by ring
    _ = χ v q := by rw [hab, one_mul]

theorem isClosed_dualRiskSet (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) :
    IsClosed (dualRiskSet χ q) := by
  have heq : dualRiskSet χ q =
      {p : S → ℝ | Matrix.IsProbVec p} ∩ ⋂ v : S → ℝ, {p : S → ℝ | v ⬝ᵥ p ≤ χ v q} := by
    ext p; simp [mem_dualRiskSet_iff]
  rw [heq]
  refine isClosed_isProbVec.inter (isClosed_iInter fun v ↦ isClosed_le ?_ continuous_const)
  change Continuous fun p : S → ℝ ↦ ∑ s : S, v s * p s
  fun_prop

theorem isCompact_dualRiskSet (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) :
    IsCompact (dualRiskSet χ q) :=
  isCompact_isProbVec.of_isClosed_subset (isClosed_dualRiskSet χ q)
    (dualRiskSet_subset_isProbVec χ q)

private lemma sum_pi_single_mul [DecidableEq S] (v : S → ℝ) :
    v = ∑ s : S, v s • Pi.single s (1 : ℝ) := by
  ext s'
  simp [Finset.sum_apply, Pi.single_apply]

private lemma sum_pi_single_one [DecidableEq S] :
    (1 : S → ℝ) = ∑ s : S, Pi.single s (1 : ℝ) := by
  ext s'
  simp [Finset.sum_apply, Pi.single_apply]

/-- Dual representation attainment for coherent risk-transition mappings: for any `q : PMF S` and
`v : S → ℝ`, there exists `p ∈ dualRiskSet χ q` such that `v ⬝ᵥ p = χ v q`. -/
theorem exists_mem_dualRiskSet_dotProduct_eq {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v : S → ℝ) :
    ∃ p ∈ dualRiskSet χ q, v ⬝ᵥ p = χ v q := by
  classical
  obtain ⟨φ, hφ_mem, hφ_eq⟩ :=
    (hχ.isSublinearExpectation q).exists_mem_dominatingExpectations_apply_eq v
  obtain ⟨hφ_unit, hφ_le⟩ := (mem_dominatingExpectations_iff).1 hφ_mem
  let p : S → ℝ := fun s ↦ φ (Pi.single s 1)
  have heval : ∀ w : S → ℝ, w ⬝ᵥ p = φ w := fun w ↦ by
    conv_rhs => rw [sum_pi_single_mul w, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [p, smul_eq_mul]
  have hp_prob : Matrix.IsProbVec p := by
    refine ⟨fun s ↦ ?_, ?_⟩
    · have h0 : (0 : S → ℝ) ≤ Pi.single s (1 : ℝ) := fun t ↦ by
        by_cases hts : t = s
        · subst hts; simp
        · simp [hts]
      simpa [p] using OrderHomClass.mono φ h0
    · calc ∑ s : S, p s = ∑ s : S, φ (Pi.single s 1) := rfl
        _ = φ (∑ s : S, Pi.single s 1) := (map_sum φ _ _).symm
        _ = φ (1 : S → ℝ) := by rw [← sum_pi_single_one]
        _ = 1 := hφ_unit
  exact ⟨p, ⟨hp_prob, fun w ↦ (heval w).trans_le (hφ_le w)⟩, (heval v).trans hφ_eq⟩

theorem nonempty_dualRiskSet {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) : (dualRiskSet χ q).Nonempty :=
  let ⟨p, hp, _⟩ := exists_mem_dualRiskSet_dotProduct_eq hχ q 0; ⟨p, hp⟩

/-- Dual supremum attainment `IsGreatest ((v ⬝ᵥ ·) '' dualRiskSet χ q) (χ v q)`. -/
theorem dualRiskSet_attains_sup {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v : S → ℝ) :
    IsGreatest ((fun p ↦ v ⬝ᵥ p) '' dualRiskSet χ q) (χ v q) := by
  obtain ⟨p, hp, hpeq⟩ := exists_mem_dualRiskSet_dotProduct_eq hχ q v
  refine ⟨⟨p, hp, hpeq⟩, ?_⟩
  rintro _ ⟨p', hp', rfl⟩
  exact hp'.2 v

/-- Dual supremum representation: `χ v q = sSup ((v ⬝ᵥ ·) '' dualRiskSet χ q)`. -/
theorem eq_sSup_dualRiskSet {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v : S → ℝ) :
    χ v q = sSup ((fun p ↦ v ⬝ᵥ p) '' dualRiskSet χ q) :=
  (dualRiskSet_attains_sup hχ q v).csSup_eq.symm

/-- Worst-case dual probability vectors maximizing `p ↦ v ⬝ᵥ p` over `dualRiskSet χ q`. -/
def dualRiskArgmax (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) (v : S → ℝ) : Set (S → ℝ) :=
  {p ∈ dualRiskSet χ q | v ⬝ᵥ p = χ v q}

/-- Definitional unfolding of `dualRiskArgmax`. -/
theorem dualRiskArgmax_def (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) (v : S → ℝ) :
    dualRiskArgmax χ q v = {p ∈ dualRiskSet χ q | v ⬝ᵥ p = χ v q} := rfl

@[simp, grind =]
theorem mem_dualRiskArgmax_iff {χ : (S → ℝ) → PMF S → ℝ} {q : PMF S} {v p : S → ℝ} :
    p ∈ dualRiskArgmax χ q v ↔ p ∈ dualRiskSet χ q ∧ v ⬝ᵥ p = χ v q :=
  Iff.rfl

theorem nonempty_dualRiskArgmax {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) (v : S → ℝ) : (dualRiskArgmax χ q v).Nonempty :=
  exists_mem_dualRiskSet_dotProduct_eq hχ q v

theorem convex_dualRiskArgmax (χ : (S → ℝ) → PMF S → ℝ) (q : PMF S) (v : S → ℝ) :
    Convex ℝ (dualRiskArgmax χ q v) := by
  rintro p₁ ⟨hp₁, he₁⟩ p₂ ⟨hp₂, he₂⟩ a b ha hb hab
  refine ⟨convex_dualRiskSet χ q hp₁ hp₂ ha hb hab, ?_⟩
  rw [dotProduct_smul_add_smul, he₁, he₂, ← add_mul, hab, one_mul]

/-- Support-function risk-transition mapping associated with a family of dual sets
`Pset : PMF S → Set (S → ℝ)`. -/
noncomputable def supportRiskMap (Pset : PMF S → Set (S → ℝ)) (v : S → ℝ) (q : PMF S) : ℝ :=
  sSup ((fun p ↦ v ⬝ᵥ p) '' Pset q)

theorem supportRiskMap_def (Pset : PMF S → Set (S → ℝ)) (v : S → ℝ) (q : PMF S) :
    supportRiskMap Pset v q = sSup ((fun p ↦ v ⬝ᵥ p) '' Pset q) := rfl

private lemma bddAbove_dotProduct_image {Pset : Set (S → ℝ)}
    (hsub : Pset ⊆ {p : S → ℝ | Matrix.IsProbVec p}) (v : S → ℝ) :
    BddAbove ((fun p ↦ v ⬝ᵥ p) '' Pset) := by
  refine ⟨∑ s : S, |v s|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hpv : Matrix.IsProbVec p := hsub hp
  calc v ⬝ᵥ p = ∑ s : S, v s * p s := rfl
    _ ≤ ∑ s : S, |v s| := Finset.sum_le_sum fun s _ ↦ by
        calc v s * p s ≤ |v s| * 1 :=
            mul_le_mul (le_abs_self _) (hpv.le_one s) (hpv.nonneg s) (abs_nonneg _)
          _ = |v s| := mul_one _

/-- Converse envelope theorem: for any nonempty family `Pset q ⊆ {p | Matrix.IsProbVec p}`,
`supportRiskMap Pset` is a coherent risk-transition mapping. -/
theorem isRiskTransitionMap_supportRiskMap {Pset : PMF S → Set (S → ℝ)}
    (hne : ∀ q : PMF S, (Pset q).Nonempty)
    (hsub : ∀ q : PMF S, Pset q ⊆ {p : S → ℝ | Matrix.IsProbVec p}) :
    IsRiskTransitionMap (supportRiskMap Pset) := by
  intro q
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  have himg_ne : ∀ v : S → ℝ, ((fun p ↦ v ⬝ᵥ p) '' Pset q).Nonempty := fun v ↦ (hne q).image _
  have himg_bdd : ∀ v : S → ℝ, BddAbove ((fun p ↦ v ⬝ᵥ p) '' Pset q) :=
    fun v ↦ bddAbove_dotProduct_image (hsub q) v
  refine ⟨⟨fun v w hvw ↦ ?_, fun v c ↦ ?_⟩, fun c hc v ↦ ?_, fun v w ↦ ?_⟩
  · refine csSup_le (himg_ne v) ?_
    rintro _ ⟨p, hp, rfl⟩
    have hpv : Matrix.IsProbVec p := hsub q hp
    have hdot : v ⬝ᵥ p ≤ w ⬝ᵥ p := Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_right (hvw s) (hpv.nonneg s)
    exact hdot.trans (le_csSup (himg_bdd w) ⟨p, hp, rfl⟩)
  · have hshift : ∀ p ∈ Pset q, (v + c • (1 : S → ℝ)) ⬝ᵥ p = v ⬝ᵥ p + c := fun p hp ↦ by
      have hpv : Matrix.IsProbVec p := hsub q hp
      calc (v + c • (1 : S → ℝ)) ⬝ᵥ p = v ⬝ᵥ p + (c • (1 : S → ℝ)) ⬝ᵥ p :=
            add_dotProduct v (c • (1 : S → ℝ)) p
        _ = v ⬝ᵥ p + c * ∑ s : S, p s := by simp [dotProduct, ← Finset.mul_sum]
        _ = v ⬝ᵥ p + c := by rw [hpv.sum_eq_one, mul_one]
    apply le_antisymm
    · refine csSup_le (himg_ne _) ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hshift p hp]
      exact add_le_add (le_csSup (himg_bdd v) ⟨p, hp, rfl⟩) le_rfl
    · rw [← le_sub_iff_add_le]
      refine csSup_le (himg_ne v) ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [le_sub_iff_add_le, ← hshift p hp]
      exact le_csSup (himg_bdd _) ⟨p, hp, rfl⟩
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · obtain ⟨p₀, hp₀⟩ := hne q
      have hzero : ((fun p ↦ ((0 : ℝ) • v) ⬝ᵥ p) '' Pset q) = {0} := by
        ext t; simp only [zero_smul, zero_dotProduct, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨p₀, hp₀, h.symm⟩⟩
      rw [supportRiskMap_def, hzero, csSup_singleton, zero_mul]
    · apply le_antisymm
      · refine csSup_le (himg_ne _) ?_
        rintro _ ⟨p, hp, rfl⟩
        dsimp only
        rw [smul_dotProduct, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (le_csSup (himg_bdd v) ⟨p, hp, rfl⟩) hc
      · have hle : supportRiskMap Pset v q ≤ c⁻¹ * supportRiskMap Pset (c • v) q := by
          refine csSup_le (himg_ne v) ?_
          rintro _ ⟨p, hp, rfl⟩
          have hp_smul : c * (v ⬝ᵥ p) ≤ supportRiskMap Pset (c • v) q := by
            have heq : (c • v) ⬝ᵥ p = c * (v ⬝ᵥ p) := by rw [smul_dotProduct, smul_eq_mul]
            exact heq ▸ le_csSup (himg_bdd (c • v)) ⟨p, hp, rfl⟩
          exact (le_inv_mul_iff₀ hc_pos).2 hp_smul
        exact (le_inv_mul_iff₀ hc_pos).1 hle
  · refine csSup_le (himg_ne _) ?_
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [add_dotProduct]
    exact add_le_add (le_csSup (himg_bdd v) ⟨p, hp, rfl⟩) (le_csSup (himg_bdd w) ⟨p, hp, rfl⟩)

/-- Exact duality bijection: for any nonempty closed convex subset `Pset q ⊆ {p | IsProbVec p}`,
`dualRiskSet (supportRiskMap Pset) q = Pset q`. -/
theorem dualRiskSet_supportRiskMap {Pset : PMF S → Set (S → ℝ)}
    (hne : ∀ q : PMF S, (Pset q).Nonempty)
    (hconv : ∀ q : PMF S, Convex ℝ (Pset q))
    (hclosed : ∀ q : PMF S, IsClosed (Pset q))
    (hsub : ∀ q : PMF S, Pset q ⊆ {p : S → ℝ | Matrix.IsProbVec p})
    (q : PMF S) : dualRiskSet (supportRiskMap Pset) q = Pset q := by
  classical
  apply Set.Subset.antisymm
  · intro p₀ hp₀
    by_contra hp₀_not
    obtain ⟨f, u, hflt, hugt⟩ :=
      geometric_hahn_banach_closed_point (hconv q) (hclosed q) hp₀_not
    let v : S → ℝ := fun s ↦ f (Pi.single s 1)
    have hdot : ∀ p : S → ℝ, v ⬝ᵥ p = f p := fun p ↦ by
      conv_rhs => rw [sum_pi_single_mul p, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [v, smul_eq_mul, mul_comm]
    have hsup_le : supportRiskMap Pset v q ≤ u := by
      refine csSup_le ((hne q).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hdot p]
      exact (hflt p hp).le
    have hlt : supportRiskMap Pset v q < v ⬝ᵥ p₀ := hsup_le.trans_lt (hdot p₀ ▸ hugt)
    exact hlt.not_ge (hp₀.2 v)
  · intro p hp
    refine ⟨hsub q hp, fun v ↦ ?_⟩
    exact le_csSup (bddAbove_dotProduct_image (hsub q) v) ⟨p, hp, rfl⟩

/-- The risk-neutral expectation transition mapping `expectedRisk v q = ∑ s, v s * (q s).toReal`. -/
noncomputable def expectedRisk (v : S → ℝ) (q : PMF S) : ℝ :=
  ∑ s : S, v s * (q s).toReal

theorem expectedRisk_def (v : S → ℝ) (q : PMF S) :
    expectedRisk v q = ∑ s : S, v s * (q s).toReal := rfl

/-- Risk-neutral expectation `expectedRisk` is a coherent risk-transition mapping. -/
theorem isRiskTransitionMap_expectedRisk : IsRiskTransitionMap (expectedRisk (S := S)) := by
  intro q
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun v w hvw ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_right (hvw s) ENNReal.toReal_nonneg, fun v c ↦ ?_⟩,
    fun c _ v ↦ ?_, fun v w ↦ ?_⟩
  · simp [expectedRisk, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one]
  · simp [expectedRisk, Finset.mul_sum]; ring_nf
  · simp [expectedRisk, add_mul, Finset.sum_add_distrib]

/-- The dual credal set of `expectedRisk` is the singleton `{q}`. -/
theorem dualRiskSet_expectedRisk (q : PMF S) :
    dualRiskSet expectedRisk q = {fun s : S ↦ (q s).toReal} := by
  classical
  ext p; constructor
  · intro hp
    ext s
    have h1 := hp.2 (Pi.single s 1)
    have h2 := hp.2 (-Pi.single s 1)
    have hdot1 : (Pi.single s (1 : ℝ) : S → ℝ) ⬝ᵥ p = p s := by
      simp [dotProduct, Pi.single_apply]
    have hexp1 : expectedRisk (Pi.single s (1 : ℝ)) q = (q s).toReal := by
      simp [expectedRisk, Pi.single_apply]
    have hdot2 : (-Pi.single s (1 : ℝ) : S → ℝ) ⬝ᵥ p = -p s := by
      simp [dotProduct, Pi.single_apply]
    have hexp2 : expectedRisk (-Pi.single s (1 : ℝ)) q = -(q s).toReal := by
      simp [expectedRisk, Pi.single_apply]
    rw [hdot1, hexp1] at h1
    rw [hdot2, hexp2] at h2
    linarith
  · rintro rfl
    refine ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one q⟩, fun v ↦ le_rfl⟩

end RiskTransitionDual

/-! ### Admissible Policies, Risk-Averse Bellman Operators, and Trajectory Risk -/

section RiskBellmanDefs

variable {S A : Type*}

/-- Admissible stationary deterministic policies mapping each state `s : S` into `avail s`. -/
abbrev RiskPolicy (avail : S → Finset A) : Type _ :=
  ∀ s : S, {a : A // a ∈ avail s}

/-- The underlying action chosen by an admissible policy `π` at state `s`. -/
def RiskPolicy.act {avail : S → Finset A} (π : RiskPolicy avail) (s : S) : A := (π s).1

theorem RiskPolicy.mem {avail : S → Finset A} (π : RiskPolicy avail) (s : S) :
    π.act s ∈ avail s := (π s).2

theorem nonempty_riskPolicy {avail : S → Finset A} (hAvail : ∀ s : S, (avail s).Nonempty) :
    Nonempty (RiskPolicy avail) :=
  ⟨fun s ↦ ⟨(hAvail s).choose, (hAvail s).choose_spec⟩⟩

end RiskBellmanDefs

section ActionValAndOperators

variable {S A : Type*}

/-- State-action risk-averse Bellman evaluation `g(s, a) + γ * χ(v, P(s, a))`. -/
def riskActionVal (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (γ : ℝ) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  g s a + γ * χ v (P s a)

theorem riskActionVal_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (γ : ℝ) (v : S → ℝ) (s : S) (a : A) :
    riskActionVal χ P g γ v s a = g s a + γ * χ v (P s a) := rfl

lemma riskActionVal_add_const (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (hχ : IsRiskTransitionMap χ) (γ : ℝ) (v : S → ℝ) (b : ℝ) (s : S) (a : A) :
    riskActionVal χ P g γ (v + Function.const S b) s a =
      riskActionVal χ P g γ v s a + γ * b := by
  rw [riskActionVal_def, riskActionVal_def, hχ.map_add_const (P s a) v b]
  ring

lemma riskActionVal_mono (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {v w : S → ℝ} (hvw : v ≤ w) (s : S) (a : A) :
    riskActionVal χ P g γ v s a ≤ riskActionVal χ P g γ w s a := by
  rw [riskActionVal_def, riskActionVal_def]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hχ.monotone (P s a) hvw) hγ₀)

lemma abs_riskActionVal_sub_le [Fintype S] (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v w : S → ℝ) (s : S) (a : A) :
    |riskActionVal χ P g γ v s a - riskActionVal χ P g γ w s a| ≤ γ * ‖v - w‖ := by
  rw [riskActionVal_def, riskActionVal_def]
  calc |(g s a + γ * χ v (P s a)) - (g s a + γ * χ w (P s a))|
      = |γ * (χ v (P s a) - χ w (P s a))| := by ring_nf
    _ = γ * |χ v (P s a) - χ w (P s a)| := by rw [abs_mul, abs_of_nonneg hγ₀]
    _ ≤ γ * ‖v - w‖ := mul_le_mul_of_nonneg_left (hχ.abs_sub_le_norm (P s a) v w) hγ₀

/-- Risk-averse Bellman operator `D_π` associated with admissible stationary policy `π`. -/
def policyRiskOp (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) : S → ℝ :=
  fun s ↦ riskActionVal χ P g γ v s (π.act s)

theorem policyRiskOp_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) :
    policyRiskOp χ P g avail γ π v = fun s ↦ riskActionVal χ P g γ v s (π.act s) := rfl

@[simp, grind =]
theorem policyRiskOp_apply (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) (s : S) :
    policyRiskOp χ P g avail γ π v s = g s (π.act s) + γ * χ v (P s (π.act s)) := rfl

/-- Optimal risk-averse Bellman operator `(D v)(s) = min_{a ∈ avail s} {g(s, a) + γ χ(v, P(s, a))}`.
-/
def optRiskOp (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) : S → ℝ :=
  fun s ↦ (avail s).inf' (hAvail s) (fun a ↦ riskActionVal χ P g γ v s a)

theorem optRiskOp_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    optRiskOp χ P g avail γ hAvail v =
      fun s ↦ (avail s).inf' (hAvail s) (fun a ↦ riskActionVal χ P g γ v s a) := rfl

@[simp, grind =]
theorem optRiskOp_apply (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (s : S) :
    optRiskOp χ P g avail γ hAvail v s =
      (avail s).inf' (hAvail s) (fun a ↦ riskActionVal χ P g γ v s a) := rfl

theorem optRiskOp_le_riskActionVal (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (s : S) {a : A} (ha : a ∈ avail s) :
    optRiskOp χ P g avail γ hAvail v s ≤ riskActionVal χ P g γ v s a :=
  Finset.inf'_le _ ha

theorem le_optRiskOp_iff (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (w v : S → ℝ) :
    w ≤ optRiskOp χ P g avail γ hAvail v ↔
      ∀ s : S, ∀ a ∈ avail s, w s ≤ riskActionVal χ P g γ v s a :=
  ⟨fun h s _ ha ↦ (h s).trans (optRiskOp_le_riskActionVal χ P g avail γ hAvail v s ha),
    fun h s ↦ Finset.le_inf' (hAvail s) _ (h s)⟩

theorem optRiskOp_le_policyRiskOp (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v : S → ℝ) :
    optRiskOp χ P g avail γ hAvail v ≤ policyRiskOp χ P g avail γ π v :=
  fun s ↦ optRiskOp_le_riskActionVal χ P g avail γ hAvail v s (π.mem s)

/-- Minimizing over admissible actions statewise equals minimizing over all policies in `Π`. -/
theorem isLeast_range_policyRiskOp (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (s : S) :
    IsLeast (Set.range fun π : RiskPolicy avail ↦ policyRiskOp χ P g avail γ π v s)
      (optRiskOp χ P g avail γ hAvail v s) := by
  classical
  have hact : ∀ t : S, ∃ a ∈ avail t,
      riskActionVal χ P g γ v t a = optRiskOp χ P g avail γ hAvail v t := fun t ↦ by
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' (hAvail t)
      (fun a ↦ riskActionVal χ P g γ v t a)
    exact ⟨a, ha, heq.symm⟩
  choose a_opt ha_mem ha_eq using hact
  let π₀ : RiskPolicy avail := fun t ↦ ⟨a_opt t, ha_mem t⟩
  refine ⟨⟨π₀, ha_eq s⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact optRiskOp_le_policyRiskOp χ P g avail γ hAvail π v s

/-- A policy `π` is risk-averse greedy with respect to `v` if `D_π v = D v`. -/
def IsRiskGreedyPolicy (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (π : RiskPolicy avail) : Prop :=
  policyRiskOp χ P g avail γ π v = optRiskOp χ P g avail γ hAvail v

theorem isRiskGreedyPolicy_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (π : RiskPolicy avail) :
    IsRiskGreedyPolicy χ P g avail γ hAvail v π =
      (policyRiskOp χ P g avail γ π v = optRiskOp χ P g avail γ hAvail v) := rfl

@[simp, grind =]
theorem isRiskGreedyPolicy_iff (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (π : RiskPolicy avail) :
    IsRiskGreedyPolicy χ P g avail γ hAvail v π ↔
      policyRiskOp χ P g avail γ π v = optRiskOp χ P g avail γ hAvail v := Iff.rfl

theorem isRiskGreedyPolicy_iff_forall (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) (π : RiskPolicy avail) :
    IsRiskGreedyPolicy χ P g avail γ hAvail v π ↔
      ∀ s : S, ∀ a ∈ avail s,
        riskActionVal χ P g γ v s (π.act s) ≤ riskActionVal χ P g γ v s a := by
  rw [isRiskGreedyPolicy_iff, funext_iff]
  refine ⟨fun h s a ha ↦ ?_, fun h s ↦
    le_antisymm ?_ (optRiskOp_le_policyRiskOp χ P g avail γ hAvail π v s)⟩
  · change policyRiskOp χ P g avail γ π v s ≤ _
    rw [h s]
    exact optRiskOp_le_riskActionVal χ P g avail γ hAvail v s ha
  · exact Finset.le_inf' (hAvail s) _ (h s)

/-- Canonical greedy policy for `optRiskOp` at value vector `v`. -/
noncomputable def riskGreedyPolicy (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) : RiskPolicy avail :=
  fun s ↦
    let h := Finset.exists_mem_eq_inf' (hAvail s) (fun a ↦ riskActionVal χ P g γ v s a)
    ⟨h.choose, h.choose_spec.1⟩

theorem isRiskGreedyPolicy_riskGreedyPolicy (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) :
    IsRiskGreedyPolicy χ P g avail γ hAvail v (riskGreedyPolicy χ P g avail γ hAvail v) := by
  rw [isRiskGreedyPolicy_iff]
  ext s
  exact (Finset.exists_mem_eq_inf' (hAvail s)
    (fun a ↦ riskActionVal χ P g γ v s a)).choose_spec.2.symm

theorem exists_isRiskGreedyPolicy (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : S → ℝ) :
    ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail v π :=
  ⟨riskGreedyPolicy χ P g avail γ hAvail v,
    isRiskGreedyPolicy_riskGreedyPolicy χ P g avail γ hAvail v⟩

/-! #### Finite-Horizon Trajectory Nested Markov Risk -/

/-- Canonical nested finite-horizon Markov risk functional `μ_π^H(· | s₀)` induced by the
stationary Markov risk-transition mapping `χ` on `H`-step trajectory payoffs
`X : (Fin H → S) → ℝ`. -/
def trajRisk (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (avail : S → Finset A)
    (π : RiskPolicy avail) : ∀ (H : ℕ), S → ((Fin H → S) → ℝ) → ℝ
  | 0, _, X => X (fun k ↦ nomatch k)
  | n + 1, s, X =>
    χ (fun s' ↦ trajRisk χ P avail π n s' (fun tail ↦ X (Fin.cons s' tail))) (P s (π.act s))

/-- Single-step Markov risk evaluation identity: `trajRisk` at horizon `1` reduces to
`χ v (P s (π.act s))`. -/
theorem trajRisk_one_eq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (avail : S → Finset A)
    (π : RiskPolicy avail) (s : S) (v : S → ℝ) :
    trajRisk χ P avail π 1 s (fun tail ↦ v (tail 0)) = χ v (P s (π.act s)) := by
  simp [trajRisk]

/-- Discounted finite-horizon trajectory stage cost `∑_{t=0}^{H-1} γ^t g(s_t, π(s_t))` starting
from `s₀` with continuation states `tail : Fin H → S`. -/
def horizonCost (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) :
    ∀ (H : ℕ), S → (Fin H → S) → ℝ
  | 0, _, _ => 0
  | n + 1, s₀, tail => g s₀ (π.act s₀) + γ * horizonCost g avail γ π n (tail 0) (Fin.tail tail)

theorem horizonCost_eq_sum (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ)
    (π : RiskPolicy avail) (H : ℕ) (s₀ : S) (tail : Fin H → S) :
    horizonCost g avail γ π H s₀ tail =
      ∑ t : Fin H, γ ^ (t : ℕ) * g ((Fin.cons s₀ tail : Fin (H + 1) → S) t.castSucc)
        (π.act ((Fin.cons s₀ tail : Fin (H + 1) → S) t.castSucc)) := by
  induction H generalizing s₀ with
  | zero => simp [horizonCost]
  | succ n ih =>
    rw [horizonCost, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.castSucc_zero, Fin.cons_zero]
    congr 1
    rw [ih (tail 0) (Fin.tail tail), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcons : (Fin.cons s₀ tail : Fin (n + 2) → S) t.succ.castSucc =
        (Fin.cons (tail 0) (Fin.tail tail) : Fin (n + 1) → S) t.castSucc := by
      cases n with
      | zero => exact Fin.elim0 t
      | succ m =>
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
        · rfl
        · rfl
    rw [hcons, Fin.val_succ, pow_succ', mul_assoc]

/-- Positive homogeneity and cash-translation equivariance of finite-horizon trajectory Markov risk.
-/
theorem trajRisk_const_add_mul (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (avail : S → Finset A) (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : RiskPolicy avail) (H : ℕ) (s : S) (c : ℝ) (X : (Fin H → S) → ℝ) :
    trajRisk χ P avail π H s (fun tail ↦ c + γ * X tail) =
      c + γ * trajRisk χ P avail π H s X := by
  induction H generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [trajRisk]
    have hfun : (fun s' ↦ trajRisk χ P avail π n s' (fun tail ↦ c + γ * X (Fin.cons s' tail))) =
        γ • (fun s' ↦ trajRisk χ P avail π n s' (fun tail ↦ X (Fin.cons s' tail))) +
          Function.const S c := by
      ext s'
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply, ih s', add_comm c]
    rw [hfun, hχ.map_add_const (P s (π.act s)) _ c,
      hχ.map_smul_of_nonneg (P s (π.act s)) hγ₀, add_comm c]

/-- Finite-horizon nested Markov risk recursion: evaluating `trajRisk` on the discounted
trajectory sum equals iterating `policyRiskOp` `H` times starting at `0`. -/
theorem trajRisk_horizonCost_eq_iterate (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : RiskPolicy avail) (H : ℕ) (s₀ : S) :
    trajRisk χ P avail π H s₀ (horizonCost g avail γ π H s₀) =
      (policyRiskOp χ P g avail γ π)^[H] 0 s₀ := by
  induction H generalizing s₀ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', policyRiskOp_apply, trajRisk]
    have hstep : (fun s' ↦ trajRisk χ P avail π n s'
        (fun tail ↦ horizonCost g avail γ π (n + 1) s₀ (Fin.cons s' tail))) =
        (fun s' ↦ g s₀ (π.act s₀) + γ * (policyRiskOp χ P g avail γ π)^[n] 0 s') := by
      ext s'
      have hhor : (fun tail : Fin n → S ↦ horizonCost g avail γ π (n + 1) s₀ (Fin.cons s' tail)) =
          fun tail ↦ g s₀ (π.act s₀) + γ * horizonCost g avail γ π n s' tail := by
        ext tail; simp [horizonCost]
      rw [hhor, trajRisk_const_add_mul χ P avail hχ hγ₀ π n s', ih s']
    have hconst_fn : (fun s' : S ↦ g s₀ (π.act s₀) +
        γ * (policyRiskOp χ P g avail γ π)^[n] 0 s') =
        γ • (policyRiskOp χ P g avail γ π)^[n] 0 + Function.const S (g s₀ (π.act s₀)) := by
      ext s'; simp [add_comm]
    rw [hstep, hconst_fn, hχ.map_add_const (P s₀ (π.act s₀)),
      hχ.map_smul_of_nonneg (P s₀ (π.act s₀)) hγ₀, add_comm]

end ActionValAndOperators

/-! ### Monotonicity, Contraction, Fixed Points, and Constant Shift -/

section ContractionHelpers

variable {S : Type*} [Fintype S]

private lemma norm_op_sub_le_of_mono_add_const {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (v w : S → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).2 fun s ↦ ?_
  have hvw : v ≤ w + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : |v s' - w s'| ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (v s' - w s')]
  have hwv : w ≤ v + Function.const S ‖v - w‖ := fun s' ↦ by
    have hn : |v s' - w s'| ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s'
    rw [abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (w s' - v s')]
  have hup := hmono hvw s
  have hlo := hmono hwv s
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma contractingWith_of_norm_sub_le {T : (S → ℝ) → (S → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ v w : S → ℝ, ‖T v - T w‖ ≤ γ * ‖v - w‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.2 hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (T v) (T w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using hnorm v w

private lemma fixedPoint_le_of_op_le {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : S → ℝ} (hv : T v ≤ v) :
    hf.fixedPoint T ≤ v := by
  have hiter : ∀ n : ℕ, T^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ (hmono ih).trans hv
  exact fun s ↦ le_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s

private lemma le_fixedPoint_of_le_op {T : (S → ℝ) → (S → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {v : S → ℝ} (hv : v ≤ T v) :
    v ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, v ≤ T^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n v ▸ hv.trans (hmono ih)
  exact fun s ↦ ge_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint v)) fun n ↦ hiter n s

end ContractionHelpers

section Lemma1And2

variable {S A : Type*} (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
  (g : S → A → ℝ) (avail : S → Finset A)

/-- For `0 ≤ γ`, the policy risk-averse Bellman operator `D_π` is monotone. -/
theorem policyRiskOp_mono (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : RiskPolicy avail) : Monotone (policyRiskOp χ P g avail γ π) :=
  fun _ _ hvw s ↦ riskActionVal_mono χ P g hχ hγ₀ hvw s (π.act s)

/-- Constant-shift equivariance `D_π(v + b·1) = D_π v + γ b·1`. -/
theorem policyRiskOp_add_const (hχ : IsRiskTransitionMap χ) (γ : ℝ) (π : RiskPolicy avail)
    (v : S → ℝ) (b : ℝ) :
    policyRiskOp χ P g avail γ π (v + Function.const S b) =
      policyRiskOp χ P g avail γ π v + Function.const S (γ * b) :=
  funext fun s ↦ riskActionVal_add_const χ P g hχ γ v b s (π.act s)

/-- Supremum-norm `γ`-Lipschitz bound `‖D_π v - D_π w‖ ≤ γ * ‖v - w‖`. -/
theorem norm_policyRiskOp_sub_le [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (π : RiskPolicy avail) (v w : S → ℝ) :
    ‖policyRiskOp χ P g avail γ π v - policyRiskOp χ P g avail γ π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (policyRiskOp_mono χ P g avail hχ hγ₀ π)
    (policyRiskOp_add_const χ P g avail hχ γ π) v w

/-- For `0 ≤ γ < 1`, `policyRiskOp` is a Banach `γ`-contraction on `S → ℝ`. -/
theorem contractingWith_policyRiskOp [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (policyRiskOp χ P g avail γ π) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_policyRiskOp_sub_le χ P g avail hχ hγ₀ π)

/-- Unique infinite-horizon risk-averse policy cost `v^π` solving `D_π v^π = v^π`. -/
noncomputable def policyRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) : S → ℝ :=
  (contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π).fixedPoint
    (policyRiskOp χ P g avail γ π)

theorem policyRiskValue_def [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    policyRiskValue χ P g avail hχ hγ₀ hγ₁ π =
      (contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π).fixedPoint
        (policyRiskOp χ P g avail γ π) := rfl

@[simp, grind =]
theorem policyRiskOp_policyRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    policyRiskOp χ P g avail γ π (policyRiskValue χ P g avail hχ hγ₀ hγ₁ π) =
      policyRiskValue χ P g avail hχ hγ₀ hγ₁ π :=
  (contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π).fixedPoint_isFixedPt

/-- Uniqueness of `policyRiskValue` among fixed points of `policyRiskOp`. -/
theorem policyRiskValue_unique [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) {v : S → ℝ}
    (hv : policyRiskOp χ P g avail γ π v = v) :
    v = policyRiskValue χ P g avail hχ hγ₀ hγ₁ π :=
  (contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π).fixedPoint_unique hv

/-- Superharmonic verification principle for `D_π`: `D_π v ≤ v → v^π ≤ v`. -/
theorem policyRiskValue_le_of_policyRiskOp_le [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) {v : S → ℝ}
    (hv : policyRiskOp χ P g avail γ π v ≤ v) :
    policyRiskValue χ P g avail hχ hγ₀ hγ₁ π ≤ v :=
  fixedPoint_le_of_op_le (policyRiskOp_mono χ P g avail hχ hγ₀ π)
    (contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π) hv

/-- Subharmonic verification principle for `D_π`: `v ≤ D_π v → v ≤ v^π`. -/
theorem le_policyRiskValue_of_le_policyRiskOp [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) {v : S → ℝ}
    (hv : v ≤ policyRiskOp χ P g avail γ π v) :
    v ≤ policyRiskValue χ P g avail hχ hγ₀ hγ₁ π :=
  le_fixedPoint_of_le_op (policyRiskOp_mono χ P g avail hχ hγ₀ π)
    (contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π) hv

/-- Convergence of finite-horizon trajectory nested Markov risk to the infinite-horizon
policy risk value `policyRiskValue`. -/
theorem tendsto_trajRisk_horizonCost [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) (s₀ : S) :
    Tendsto (fun H ↦ trajRisk χ P avail π H s₀ (horizonCost g avail γ π H s₀)) atTop
      (𝓝 (policyRiskValue χ P g avail hχ hγ₀ hγ₁ π s₀)) := by
  have hlim := (continuous_apply s₀).tendsto _ |>.comp
    ((contractingWith_policyRiskOp χ P g avail hχ hγ₀ hγ₁ π).tendsto_iterate_fixedPoint 0)
  refine hlim.congr fun H ↦ (trajRisk_horizonCost_eq_iterate χ P g avail hχ hγ₀ π H s₀).symm

/-- Constant-shift equivariance for finite iterates of `policyRiskOp`. -/
theorem iterate_policyRiskOp_add_const (hχ : IsRiskTransitionMap χ) (γ : ℝ)
    (π : RiskPolicy avail) (k : ℕ) (v : S → ℝ) (b : ℝ) :
    (policyRiskOp χ P g avail γ π)^[k] (v + Function.const S b) =
      (policyRiskOp χ P g avail γ π)^[k] v + Function.const S (γ ^ k * b) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v,
      policyRiskOp_add_const χ P g avail hχ γ π, pow_succ', mul_assoc]

/-- For `0 ≤ γ`, the optimal risk-averse Bellman operator `D` is monotone. -/
theorem optRiskOp_mono (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    Monotone (optRiskOp χ P g avail γ hAvail) :=
  fun _ _ hvw s ↦ Finset.le_inf' (hAvail s) _ fun a ha ↦
    (optRiskOp_le_riskActionVal χ P g avail γ hAvail _ s ha).trans
      (riskActionVal_mono χ P g hχ hγ₀ hvw s a)

/-- Constant-shift equivariance `D(v + b·1) = D v + γ b·1`. -/
theorem optRiskOp_add_const (hχ : IsRiskTransitionMap χ) (γ : ℝ)
    (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) (b : ℝ) :
    optRiskOp χ P g avail γ hAvail (v + Function.const S b) =
      optRiskOp χ P g avail γ hAvail v + Function.const S (γ * b) := by
  ext s
  apply le_antisymm
  · obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' (hAvail s)
      (fun a ↦ riskActionVal χ P g γ v s a)
    calc optRiskOp χ P g avail γ hAvail (v + Function.const S b) s
        ≤ riskActionVal χ P g γ (v + Function.const S b) s a :=
          optRiskOp_le_riskActionVal χ P g avail γ hAvail _ s ha
      _ = riskActionVal χ P g γ v s a + γ * b :=
          riskActionVal_add_const χ P g hχ γ v b s a
      _ = optRiskOp χ P g avail γ hAvail v s + γ * b := by
          rw [optRiskOp_apply, heq]
  · rw [Pi.add_apply, Function.const_apply]
    refine Finset.le_inf' (hAvail s) _ fun a ha ↦ ?_
    rw [riskActionVal_add_const χ P g hχ γ v b s a]
    exact add_le_add (optRiskOp_le_riskActionVal χ P g avail γ hAvail v s ha) le_rfl

/-- Supremum-norm `γ`-Lipschitz bound `‖D v - D w‖ ≤ γ * ‖v - w‖`. -/
theorem norm_optRiskOp_sub_le [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hAvail : ∀ s : S, (avail s).Nonempty) (v w : S → ℝ) :
    ‖optRiskOp χ P g avail γ hAvail v - optRiskOp χ P g avail γ hAvail w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (optRiskOp_mono χ P g avail hχ hγ₀ hAvail)
    (optRiskOp_add_const χ P g avail hχ γ hAvail) v w

/-- For `0 ≤ γ < 1`, `optRiskOp` is a Banach `γ`-contraction on `S → ℝ`. -/
theorem contractingWith_optRiskOp [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (optRiskOp χ P g avail γ hAvail) :=
  contractingWith_of_norm_sub_le hγ₀ hγ₁ (norm_optRiskOp_sub_le χ P g avail hχ hγ₀ hAvail)

/-- Unique optimal infinite-horizon risk-averse value vector `v*` solving `D v* = v*`. -/
noncomputable def optRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) : S → ℝ :=
  (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail).fixedPoint
    (optRiskOp χ P g avail γ hAvail)

theorem optRiskValue_def [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail =
      (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail).fixedPoint
        (optRiskOp χ P g avail γ hAvail) := rfl

@[simp, grind =]
theorem optRiskOp_optRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    optRiskOp χ P g avail γ hAvail (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) =
      optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail :=
  (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail).fixedPoint_isFixedPt

/-- Uniqueness of `optRiskValue` among fixed points of `optRiskOp`. -/
theorem optRiskValue_unique [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) {v : S → ℝ}
    (hv : optRiskOp χ P g avail γ hAvail v = v) :
    v = optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail :=
  (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail).fixedPoint_unique hv

/-- Characterization `D v = v ↔ v = v*`. -/
theorem optRiskOp_eq_self_iff_eq_optRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    optRiskOp χ P g avail γ hAvail v = v ↔ v = optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail :=
  ⟨optRiskValue_unique χ P g avail hχ hγ₀ hγ₁ hAvail,
    fun h ↦ h ▸ optRiskOp_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail⟩

/-- Superharmonic verification principle for `D`: `D v ≤ v → v* ≤ v`. -/
theorem optRiskValue_le_of_optRiskOp_le [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) {v : S → ℝ}
    (hv : optRiskOp χ P g avail γ hAvail v ≤ v) :
    optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail ≤ v :=
  fixedPoint_le_of_op_le (optRiskOp_mono χ P g avail hχ hγ₀ hAvail)
    (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail) hv

/-- Subharmonic verification principle for `D`: `v ≤ D v → v ≤ v*`. -/
theorem le_optRiskValue_of_le_optRiskOp [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) {v : S → ℝ}
    (hv : v ≤ optRiskOp χ P g avail γ hAvail v) :
    v ≤ optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail :=
  le_fixedPoint_of_le_op (optRiskOp_mono χ P g avail hχ hγ₀ hAvail)
    (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail) hv

/-- Geometric convergence rate of risk-averse value iteration `v_{k+1} = D v_k`. -/
theorem norm_iterate_optRiskOp_sub_optRiskValue_le [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v₀ : S → ℝ) (k : ℕ) :
    ‖(optRiskOp χ P g avail γ hAvail)^[k] v₀ - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ ≤
      γ ^ k / (1 - γ) * ‖optRiskOp χ P g avail γ hAvail v₀ - v₀‖ := by
  have h := ContractingWith.apriori_dist_iterate_fixedPoint_le
    (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail) v₀ k
  rw [dist_eq_norm, dist_comm v₀, dist_eq_norm] at h
  change ‖(optRiskOp χ P g avail γ hAvail)^[k] v₀ -
      optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ ≤
    ‖optRiskOp χ P g avail γ hAvail v₀ - v₀‖ * γ ^ k / (1 - γ) at h
  exact h.trans_eq (by ring)

/-- Every admissible policy satisfies `v* ≤ v^π`. -/
theorem optRiskValue_le_policyRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) :
    optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail ≤ policyRiskValue χ P g avail hχ hγ₀ hγ₁ π :=
  optRiskValue_le_of_optRiskOp_le χ P g avail hχ hγ₀ hγ₁ hAvail
    ((optRiskOp_le_policyRiskOp χ P g avail γ hAvail π _).trans_eq
      (policyRiskOp_policyRiskValue χ P g avail hχ hγ₀ hγ₁ π))

/-- Any greedy policy at `v*` attains `v^π = v*`. -/
theorem policyRiskValue_eq_optRiskValue_of_isRiskGreedyPolicy [Fintype S]
    (hχ : IsRiskTransitionMap χ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) {π : RiskPolicy avail}
    (hπ : IsRiskGreedyPolicy χ P g avail γ hAvail (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) π) :
    policyRiskValue χ P g avail hχ hγ₀ hγ₁ π = optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail := by
  symm
  refine policyRiskValue_unique χ P g avail hχ hγ₀ hγ₁ π ?_
  rw [isRiskGreedyPolicy_iff] at hπ
  rw [hπ, optRiskOp_optRiskValue]

/-- Existence of an optimal admissible stationary deterministic policy attaining `v*`. -/
theorem exists_policyRiskValue_eq_optRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    ∃ π : RiskPolicy avail,
      policyRiskValue χ P g avail hχ hγ₀ hγ₁ π = optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail :=
  ⟨riskGreedyPolicy χ P g avail γ hAvail (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail),
    policyRiskValue_eq_optRiskValue_of_isRiskGreedyPolicy χ P g avail hχ hγ₀ hγ₁ hAvail
      (isRiskGreedyPolicy_riskGreedyPolicy χ P g avail γ hAvail _)⟩

/-- Pointwise statewise optimality `v*(s) = min_{π ∈ Π} v^π(s)`. -/
theorem isLeast_range_policyRiskValue [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (s : S) :
    IsLeast (Set.range fun π : RiskPolicy avail ↦ policyRiskValue χ P g avail hχ hγ₀ hγ₁ π s)
      (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail s) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨π, hπ⟩ := exists_policyRiskValue_eq_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    exact ⟨π, congrFun hπ s⟩
  · rintro _ ⟨π, rfl⟩
    exact optRiskValue_le_policyRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail π s

/-- Risk-averse policy improvement step: if `D_{π'} v^π ≤ v^π`, then `v^{π'} ≤ v^π`. -/
theorem policyRiskValue_le_of_policyRiskOp_le_fixed [Fintype S] (hχ : IsRiskTransitionMap χ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π π' : RiskPolicy avail}
    (himp : policyRiskOp χ P g avail γ π' (policyRiskValue χ P g avail hχ hγ₀ hγ₁ π) ≤
      policyRiskValue χ P g avail hχ hγ₀ hγ₁ π) :
    policyRiskValue χ P g avail hχ hγ₀ hγ₁ π' ≤ policyRiskValue χ P g avail hχ hγ₀ hγ₁ π :=
  policyRiskValue_le_of_policyRiskOp_le χ P g avail hχ hγ₀ hγ₁ π' himp

/-- Constant-shift equivariance for finite iterates of `optRiskOp`. -/
theorem iterate_optRiskOp_add_const (hχ : IsRiskTransitionMap χ) (γ : ℝ)
    (hAvail : ∀ s : S, (avail s).Nonempty) (k : ℕ) (v : S → ℝ) (b : ℝ) :
    (optRiskOp χ P g avail γ hAvail)^[k] (v + Function.const S b) =
      (optRiskOp χ P g avail γ hAvail)^[k] v + Function.const S (γ ^ k * b) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v,
      optRiskOp_add_const χ P g avail hχ γ hAvail, pow_succ', mul_assoc]

/-- Shifting a value vector by a constant preserves greedy policies. -/
theorem isRiskGreedyPolicy_add_const (hχ : IsRiskTransitionMap χ) (γ : ℝ)
    (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) (b : ℝ) (π : RiskPolicy avail) :
    IsRiskGreedyPolicy χ P g avail γ hAvail (v + Function.const S b) π ↔
      IsRiskGreedyPolicy χ P g avail γ hAvail v π := by
  rw [isRiskGreedyPolicy_iff, isRiskGreedyPolicy_iff,
    policyRiskOp_add_const χ P g avail hχ γ π,
    optRiskOp_add_const χ P g avail hχ γ hAvail]
  constructor
  · intro h
    ext s
    have hs := congrFun h s
    simp only [Pi.add_apply, Function.const_apply] at hs
    linarith
  · intro h
    rw [h]

end Lemma1And2

/-! ### Specialization Bridge to Risk-Neutral Discounted MDPs -/

section RiskNeutralBridge

variable {S A : Type*} [Fintype S] (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)

/-- Under the risk-neutral expected value `expectedRisk`, `policyRiskOp` agrees up to sign reversal
with `ProbabilityTheory.policyBellmanOp` for reward `-g`. -/
theorem policyRiskOp_expectedRisk (γ : ℝ) (π : RiskPolicy avail) (v : S → ℝ) :
    policyRiskOp expectedRisk P g avail γ π v =
      -policyBellmanOp P (-g) γ π.act (-v) := by
  ext s
  simp only [policyRiskOp_apply, Pi.neg_apply, policyBellmanOp_apply, bellmanActionVal_def,
    expectedRisk_def, mul_neg, Finset.sum_neg_distrib]
  ring_nf
  congr 2
  exact Finset.sum_congr rfl fun s' _ ↦ mul_comm _ _

/-- Under `expectedRisk`, `policyRiskValue` equals `-ProbabilityTheory.policyValue P (-g)`. -/
theorem policyRiskValue_expectedRisk {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : RiskPolicy avail) :
    policyRiskValue expectedRisk P g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ π =
      -policyValue P (-g) hγ₀ hγ₁ π.act := by
  symm
  refine policyRiskValue_unique expectedRisk P g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ π ?_
  rw [policyRiskOp_expectedRisk]
  simp [neg_neg, policyBellmanOp_policyValue]

/-- When all actions are allowed (`avail s = Finset.univ`), `optRiskOp` under `expectedRisk` equals
`-ProbabilityTheory.optBellmanOp P (-g)` at `-v`. -/
theorem optRiskOp_expectedRisk_univ [Fintype A] [Nonempty A] (γ : ℝ)
    (hAll : ∀ s : S, avail s = Finset.univ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    optRiskOp expectedRisk P g avail γ hAvail v = -optBellmanOp P (-g) γ (-v) := by
  ext s
  apply le_antisymm
  · rw [Pi.neg_apply, optBellmanOp_apply, le_neg]
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a ↦ bellmanActionVal P (-g) γ (-v) s a)
    rw [ha]
    have hle := optRiskOp_le_riskActionVal expectedRisk P g avail γ hAvail v s
      (by rw [hAll s]; exact Finset.mem_univ a)
    simp only [riskActionVal_def, expectedRisk_def, bellmanActionVal_def, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] at hle ⊢
    rw [Finset.sum_congr rfl fun s' _ ↦ mul_comm (v s') ((P s a s').toReal)] at hle
    linarith
  · rw [Pi.neg_apply, optRiskOp_apply]
    refine Finset.le_inf' (hAvail s) _ fun a _ ↦ ?_
    have hle : -optBellmanOp P (-g) γ (-v) s ≤ -bellmanActionVal P (-g) γ (-v) s a :=
      neg_le_neg (bellmanActionVal_le_optBellmanOp P (-g) γ (-v) s a)
    simp only [riskActionVal_def, expectedRisk_def, bellmanActionVal_def, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib] at hle ⊢
    rw [Finset.sum_congr rfl fun s' _ ↦ mul_comm (v s') ((P s a s').toReal)]
    linarith

/-- When `avail s = Finset.univ`, `optRiskValue` under `expectedRisk` equals
`-ProbabilityTheory.optValue P (-g)`. -/
theorem optRiskValue_expectedRisk_univ [Fintype A] [Nonempty A] {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAll : ∀ s : S, avail s = Finset.univ)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    optRiskValue expectedRisk P g avail isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail =
      -optValue P (-g) hγ₀ hγ₁ := by
  symm
  refine optRiskValue_unique expectedRisk P g avail isRiskTransitionMap_expectedRisk
    hγ₀ hγ₁ hAvail ?_
  rw [optRiskOp_expectedRisk_univ P g avail γ hAll hAvail]
  simp [neg_neg, optBellmanOp_optValue]

end RiskNeutralBridge

end Papers.arxiv_2501_13612
