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

public import PaperLib.Optimization.PiecewiseLinear.BoxMinCost
public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import Papers.arxiv_2501_13612.Algorithms

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Value-at-Risk MDPs, Piecewise Affinity, and Quadratic Convergence

Formalization of `Proposition 9` (`\label{prop:cvar_pa}`) in Section 6 and Section 8
(`\label{sec:numerical-experiments}`, `(64)`–`(66)`) of *Semismooth Newton Methods for Risk-Averse
Markov Decision Processes*:

1. **CVaR risk-transition mapping `(64)` and dual polytope `(66)`**:
   - `cvarRUObj` and `cvarRiskMap`, bridged via `Optimization.boxMinLine` and
     `Optimization.boxMinCost` (`exists_cvarRUObj_eq_cvarRiskMap`), strong LP duality
     (`cvarRiskMap_eq_supportRiskMap`), coherence (`isRiskTransitionMap_cvarRiskMap`), and exact
     dual identification `dualRiskSet (cvarRiskMap ζ) q = cvarDualSet ζ q`.
   - Exact specialization to `ProbabilityTheory.discreteRUObj` and
     `ProbabilityTheory.discreteCVaR` on uniform finite distributions (`cvarRUObj_uniform`,
     `cvarRiskMap_uniform`).
   - Concrete `Fin 2` counterexample `exists_literal_eq_65_counterexample_fin_two` showing why the
     reweighting range `[1, 1/ζ]^n` in `(65)` must be `[0, 1/ζ]^n` (`cvarRepairedPerturbedSet`),
     together with `cvarRepairedPerturbedSet_eq_cvarDualSet`.
2. **`Proposition 9` (`\label{prop:cvar_pa}`): Vertex representation and piecewise affinity**:
   - Explicit greedy permutation vertices `cvarGreedyVertex` and proof of
     `cvarRiskMap_eq_sup'_greedyVertex` (`(63)`, `χ_CVaR(v, q) = max_{σ} ⟨v, p_σ⟩`), establishing
     global piecewise affinity and `Optimization.IsPiecewiseC1At` for `cvarRiskMap`,
     `policyRiskOp`, `optRiskOp`, `auxOptRiskOp`, and `auxPolicyRiskOp`.
3. **Exact local quadratic and superlinear convergence on CVaR MDPs**:
   - Complementary-slackness dual face stability (`exists_ball_dualRiskArgmax_cvar_subset`) and
     exact local vanishing of `(40)`, `(56)`, `(58)` with `C₁ = C₂ = C₃ = 0`
     (`exists_ball_cvar_exact_aux`), yielding local Q-quadratic convergence for SNMI, SNMII, and
     SNMIII (`snm1_cvar_local_quadratic`, `snm2_cvar_local_quadratic`, `snm3_cvar_local_quadratic`)
     as well as local Q-superlinear convergence (`snm3_cvar_local_q_superlinear`).
   - Concrete `Fin 2 × Fin 2` joint intended-domain non-vacuity theorem
     `cvar_mdp_joint_nonvacuity_fin_two` exercising SNMI, SNMII, OPI, SNMIII, and local quadratic
     convergence simultaneously on a nontrivial CVaR MDP.

## Main declarations

- `Papers.arxiv_2501_13612.cvarRUObj`,
  `Papers.arxiv_2501_13612.cvarRiskMap`,
  `Papers.arxiv_2501_13612.cvarDualSet`,
  `Papers.arxiv_2501_13612.isLeast_range_cvarRUObj`,
  `Papers.arxiv_2501_13612.isRiskTransitionMap_cvarRiskMap`,
  `Papers.arxiv_2501_13612.dualRiskSet_cvarRiskMap`,
  `Papers.arxiv_2501_13612.cvarRiskMap_uniform`.
- `Papers.arxiv_2501_13612.cvarLiteralPerturbedSet`,
  `Papers.arxiv_2501_13612.cvarRepairedPerturbedSet`,
  `Papers.arxiv_2501_13612.cvarRepairedPerturbedSet_eq_cvarDualSet`,
  `Papers.arxiv_2501_13612.exists_literal_eq_65_counterexample_fin_two`.
- `Papers.arxiv_2501_13612.cvarGreedyVertex`,
  `Papers.arxiv_2501_13612.cvarRiskMap_eq_sup'_greedyVertex`,
  `Papers.arxiv_2501_13612.isPiecewiseC1At_cvarRiskMap`,
  `Papers.arxiv_2501_13612.isPiecewiseC1At_optRiskOp_cvar`.
- `Papers.arxiv_2501_13612.exists_ball_dualRiskArgmax_cvar_subset`,
  `Papers.arxiv_2501_13612.exists_ball_cvar_exact_aux`,
  `Papers.arxiv_2501_13612.snm1_cvar_local_quadratic`,
  `Papers.arxiv_2501_13612.snm2_cvar_local_quadratic`,
  `Papers.arxiv_2501_13612.snm3_cvar_local_quadratic`,
  `Papers.arxiv_2501_13612.snm3_cvar_local_q_superlinear`,
  `Papers.arxiv_2501_13612.cvar_mdp_joint_nonvacuity_fin_two`.

## Source correspondence

Formalizes `Proposition 6.2` (`\label{prop:cvar_pa}`) in Section 6 and Section 8
(`\label{sec:numerical-experiments}`) of `autosam.tex`:
- `(64)` (`\label{eq:cvar_risktransitionmap}`): `cvarRUObj`, `cvarRiskMap`,
  `isLeast_range_cvarRUObj`, `isRiskTransitionMap_cvarRiskMap`.
- `(65)` (`\label{eq:perturbed_distribution_set}`): `cvarLiteralPerturbedSet`,
  `cvarRepairedPerturbedSet`, `cvarRepairedPerturbedSet_eq_cvarDualSet`,
  `exists_literal_eq_65_counterexample_fin_two`.
- `(66)`: `cvarDualSet`, `dualRiskSet_cvarRiskMap`.
- Proposition 6.2 (`\label{prop:cvar_pa}`, `(63)`) and quadratic convergence conclusion (`(40)`,
  `(56)`, `(58)`): `cvarGreedyVertex`, `cvarRiskMap_eq_sup'_greedyVertex`,
  `isPiecewiseC1At_cvarRiskMap`, `snm1_cvar_local_quadratic`, `snm2_cvar_local_quadratic`,
  `snm3_cvar_local_quadratic`, `snm3_cvar_local_q_superlinear`.
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2501_13612

/-! ### CVaR Risk-Transition Map, LP Duality, and Perturbation Polytope -/

section CVaRHelpers

private lemma nonempty_of_pmf {S : Type*} (q : PMF S) : Nonempty S := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h : ∑' s : S, q s = 1 := q.tsum_coe
  simp at h

private lemma cvar_cap_nonneg {S : Type*} {ζ : ℝ} (hζ₀ : 0 < ζ) (q : PMF S) (s : S) :
    0 ≤ (q s).toReal / ζ :=
  div_nonneg ENNReal.toReal_nonneg hζ₀.le

end CVaRHelpers

section CVaRDefsAndDuality

variable {S : Type*} [Fintype S]

/-- Rockafellar–Uryasev variational objective for CVaR risk-transition evaluation at confidence
level `ζ`: `z ↦ z + ζ⁻¹ * ∑ s, max (v s - z) 0 * (q s).toReal`. -/
noncomputable def cvarRUObj (ζ : ℝ) (v : S → ℝ) (q : PMF S) (z : ℝ) : ℝ :=
  z + ζ⁻¹ * ∑ s : S, max (v s - z) 0 * (q s).toReal

theorem cvarRUObj_def (ζ : ℝ) (v : S → ℝ) (q : PMF S) (z : ℝ) :
    cvarRUObj ζ v q z = z + ζ⁻¹ * ∑ s : S, max (v s - z) 0 * (q s).toReal := rfl

@[simp, grind =]
theorem cvarRUObj_apply (ζ : ℝ) (v : S → ℝ) (q : PMF S) (z : ℝ) :
    cvarRUObj ζ v q z = z + ζ⁻¹ * ∑ s : S, max (v s - z) 0 * (q s).toReal := rfl

/-- Conditional Value-at-Risk transition map defined via the Rockafellar–Uryasev infimum:
`sInf (Set.range (cvarRUObj ζ v q))`. -/
noncomputable def cvarRiskMap (ζ : ℝ) (v : S → ℝ) (q : PMF S) : ℝ :=
  sInf (Set.range (cvarRUObj ζ v q))

theorem cvarRiskMap_def (ζ : ℝ) (v : S → ℝ) (q : PMF S) :
    cvarRiskMap ζ v q = sInf (Set.range (cvarRUObj ζ v q)) := rfl

/-- Dual LP polytope for CVaR at level `ζ` and nominal distribution `q`:
`{p : S → ℝ | (∀ s, 0 ≤ p s ∧ p s ≤ (q s).toReal / ζ) ∧ ∑ s, p s = 1}`. -/
noncomputable def cvarDualSet (ζ : ℝ) (q : PMF S) : Set (S → ℝ) :=
  {p : S → ℝ | (∀ s : S, 0 ≤ p s ∧ p s ≤ (q s).toReal / ζ) ∧ ∑ s : S, p s = 1}

theorem cvarDualSet_def (ζ : ℝ) (q : PMF S) :
    cvarDualSet ζ q =
      {p : S → ℝ | (∀ s : S, 0 ≤ p s ∧ p s ≤ (q s).toReal / ζ) ∧ ∑ s : S, p s = 1} := rfl

@[simp, grind =]
theorem mem_cvarDualSet_iff {ζ : ℝ} {q : PMF S} {p : S → ℝ} :
    p ∈ cvarDualSet ζ q ↔
      (∀ s : S, 0 ≤ p s ∧ p s ≤ (q s).toReal / ζ) ∧ ∑ s : S, p s = 1 := Iff.rfl

private lemma cvarRUObj_eq_neg_boxMinLine (ζ : ℝ) (v : S → ℝ) (q : PMF S) (z : ℝ) :
    cvarRUObj ζ v q z =
      -Optimization.boxMinLine Finset.univ (-v) (fun s ↦ (q s).toReal / ζ) (-z) 1 := by
  rw [cvarRUObj_apply, Optimization.boxMinLine_def]
  simp only [mul_one, Pi.neg_apply, neg_sub_neg, Finset.mul_sum]
  have hsum : ∑ s : S, ζ⁻¹ * (max (v s - z) 0 * (q s).toReal) =
      ∑ s : S, max 0 (v s - z) * ((q s).toReal / ζ) :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [max_comm, div_eq_mul_inv]
      ring
  rw [hsum]
  ring

private lemma cvarDualSet_eq_isBoxSumFeasible (ζ : ℝ) (q : PMF S) (p : S → ℝ) :
    p ∈ cvarDualSet ζ q ↔
      Optimization.IsBoxSumFeasible Finset.univ (fun s ↦ (q s).toReal / ζ) 1 p := by
  rw [mem_cvarDualSet_iff, Optimization.isBoxSumFeasible_iff]
  simp

private lemma cvarDualSet_subset_isProbVec (ζ : ℝ) (q : PMF S) :
    cvarDualSet ζ q ⊆ {p : S → ℝ | Matrix.IsProbVec p} := fun _ hp ↦
  ⟨fun s ↦ (hp.1 s).1, hp.2⟩

private lemma cvar_one_le_sum_cap {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (q : PMF S) :
    (1 : ℝ) ≤ ∑ s : S, (q s).toReal / ζ := by
  rw [← Finset.sum_div, PMF.sum_toReal_eq_one q, one_div]
  exact (one_le_inv₀ hζ₀).2 hζ₁

/-- Strong duality and attainment for the CVaR Rockafellar–Uryasev objective: for `0 < ζ ≤ 1`,
`cvarRUObj ζ v q` attains its global minimum `-boxMinCost ...` at some state value `v s₀`. -/
theorem isLeast_range_cvarRUObj {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ) (q : PMF S) :
    IsLeast (Set.range (cvarRUObj ζ v q))
      (-Optimization.boxMinCost Finset.univ (-v) (fun s ↦ (q s).toReal / ζ) 1) := by
  have hne : Nonempty S := nonempty_of_pmf q
  let cap : S → ℝ := fun s ↦ (q s).toReal / ζ
  have hcap : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ cap s := fun s _ ↦ cvar_cap_nonneg hζ₀ q s
  have hcap_sum : (1 : ℝ) ≤ ∑ s ∈ (Finset.univ : Finset S), cap s :=
    cvar_one_le_sum_cap hζ₀ hζ₁ q
  obtain ⟨s₀, _, hs₀⟩ := Optimization.exists_boxMinCost_eq Finset.univ_nonempty (-v) cap 1
  refine ⟨⟨v s₀, ?_⟩, ?_⟩
  · rw [cvarRUObj_eq_neg_boxMinLine, hs₀]
    rfl
  · rintro _ ⟨z, rfl⟩
    rw [cvarRUObj_eq_neg_boxMinLine, neg_le_neg_iff]
    exact Optimization.boxMinLine_le_boxMinCost_of_mem_Icc hcap zero_le_one hcap_sum (-z)

/-- Exact identity expressing `cvarRiskMap` via `Optimization.boxMinCost`. -/
theorem cvarRiskMap_eq_neg_boxMinCost {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ)
    (q : PMF S) :
    cvarRiskMap ζ v q =
      -Optimization.boxMinCost Finset.univ (-v) (fun s ↦ (q s).toReal / ζ) 1 := by
  rw [cvarRiskMap_def]
  exact (isLeast_range_cvarRUObj hζ₀ hζ₁ v q).csInf_eq

/-- Attainment of the CVaR Rockafellar–Uryasev infimum at some threshold `z = v s₀`. -/
theorem exists_cvarRUObj_eq_cvarRiskMap {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ)
    (q : PMF S) : ∃ s₀ : S, cvarRUObj ζ v q (v s₀) = cvarRiskMap ζ v q := by
  have hne : Nonempty S := nonempty_of_pmf q
  obtain ⟨s₀, _, hs₀⟩ := Optimization.exists_boxMinCost_eq Finset.univ_nonempty (-v)
    (fun s ↦ (q s).toReal / ζ) 1
  refine ⟨s₀, ?_⟩
  rw [cvarRiskMap_eq_neg_boxMinCost hζ₀ hζ₁, cvarRUObj_eq_neg_boxMinLine, hs₀]
  rfl

/-- Lower bound `cvarRiskMap ζ v q ≤ cvarRUObj ζ v q z` for every threshold `z : ℝ`. -/
theorem cvarRiskMap_le_cvarRUObj {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ) (q : PMF S)
    (z : ℝ) : cvarRiskMap ζ v q ≤ cvarRUObj ζ v q z :=
  (cvarRiskMap_eq_neg_boxMinCost hζ₀ hζ₁ v q).symm ▸
    (isLeast_range_cvarRUObj hζ₀ hζ₁ v q).2 ⟨z, rfl⟩

/-- Exact dual attainment over `cvarDualSet ζ q`: `IsGreatest ((v ⬝ᵥ ·) '' cvarDualSet ζ q)
(cvarRiskMap ζ v q)`. -/
theorem cvarDualSet_attains_sup {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ) (q : PMF S) :
    IsGreatest ((fun p ↦ v ⬝ᵥ p) '' cvarDualSet ζ q) (cvarRiskMap ζ v q) := by
  let cap : S → ℝ := fun s ↦ (q s).toReal / ζ
  have hcap : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ cap s := fun s _ ↦ cvar_cap_nonneg hζ₀ q s
  have hcap_sum : (1 : ℝ) ≤ ∑ s ∈ (Finset.univ : Finset S), cap s :=
    cvar_one_le_sum_cap hζ₀ hζ₁ q
  obtain ⟨p, hp_feas, hp_cost⟩ :=
    Optimization.exists_isBoxSumFeasible_cost_eq_boxMinCost (c := -v) hcap zero_le_one hcap_sum
  have hneg_dot : ∀ φ : S → ℝ, ∑ s : S, (-v s) * φ s = -(v ⬝ᵥ φ) := fun φ ↦ by
    simp [dotProduct, Finset.sum_neg_distrib]
  rw [cvarRiskMap_eq_neg_boxMinCost hζ₀ hζ₁]
  refine ⟨⟨p, (cvarDualSet_eq_isBoxSumFeasible ζ q p).2 hp_feas, ?_⟩, ?_⟩
  · have hp_eq : -(v ⬝ᵥ p) = Optimization.boxMinCost Finset.univ (-v) cap 1 :=
      (hneg_dot p).symm.trans hp_cost
    linarith
  · rintro _ ⟨p', hp', rfl⟩
    have hle := Optimization.boxMinCost_le_sum_mul (c := -v)
      ((cvarDualSet_eq_isBoxSumFeasible ζ q p').1 hp')
    have hcost : ∑ j : S, (-v) j * p' j = -(v ⬝ᵥ p') := hneg_dot p'
    rw [hcost] at hle
    exact le_neg.mp hle

/-- Strong LP duality for CVaR: `cvarRiskMap ζ` equals `supportRiskMap (cvarDualSet ζ)`. -/
theorem cvarRiskMap_eq_supportRiskMap {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ)
    (q : PMF S) :
    cvarRiskMap ζ v q = supportRiskMap (cvarDualSet ζ) v q := by
  rw [supportRiskMap_def]
  exact (cvarDualSet_attains_sup hζ₀ hζ₁ v q).csSup_eq.symm

/-- `cvarDualSet ζ q` is nonempty whenever `0 < ζ ≤ 1` (it contains `q`). -/
theorem pmf_mem_cvarDualSet {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (q : PMF S) :
    (fun s : S ↦ (q s).toReal) ∈ cvarDualSet ζ q := by
  refine ⟨fun s ↦ ⟨ENNReal.toReal_nonneg, ?_⟩, PMF.sum_toReal_eq_one q⟩
  calc (q s).toReal = (q s).toReal / 1 := (div_one _).symm
    _ ≤ (q s).toReal / ζ :=
        div_le_div_of_nonneg_left ENNReal.toReal_nonneg hζ₀ hζ₁

/-- `cvarDualSet ζ q` is convex. -/
theorem convex_cvarDualSet (ζ : ℝ) (q : PMF S) : Convex ℝ (cvarDualSet ζ q) := by
  rintro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨fun s ↦ ⟨add_nonneg (mul_nonneg ha (hp₁.1 s).1) (mul_nonneg hb (hp₂.1 s).1), ?_⟩, ?_⟩
  · calc (a • p₁ + b • p₂) s
        = a * p₁ s + b * p₂ s := rfl
      _ ≤ a * ((q s).toReal / ζ) + b * ((q s).toReal / ζ) :=
          add_le_add (mul_le_mul_of_nonneg_left (hp₁.1 s).2 ha)
            (mul_le_mul_of_nonneg_left (hp₂.1 s).2 hb)
      _ = (a + b) * ((q s).toReal / ζ) := by ring
      _ = (q s).toReal / ζ := by rw [hab, one_mul]
  · calc ∑ s : S, (a • p₁ + b • p₂) s
        = a * ∑ s : S, p₁ s + b * ∑ s : S, p₂ s := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = a * 1 + b * 1 := by rw [hp₁.2, hp₂.2]
      _ = 1 := by linarith

/-- `cvarDualSet ζ q` is closed in `S → ℝ`. -/
theorem isClosed_cvarDualSet (ζ : ℝ) (q : PMF S) : IsClosed (cvarDualSet ζ q) := by
  have heq : cvarDualSet ζ q =
      ((⋂ s : S, {p : S → ℝ | 0 ≤ p s}) ∩ ⋂ s : S, {p : S → ℝ | p s ≤ (q s).toReal / ζ}) ∩
        {p : S → ℝ | ∑ s : S, p s = 1} := by
    ext p
    simp [mem_cvarDualSet_iff, forall_and, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_iInter fun s ↦ isClosed_le (continuous_apply s) continuous_const)).inter
    (isClosed_eq ?_ continuous_const)
  fun_prop

/-- For `0 < ζ ≤ 1`, `cvarRiskMap ζ` is a coherent risk-transition mapping. -/
theorem isRiskTransitionMap_cvarRiskMap {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) :
    IsRiskTransitionMap (cvarRiskMap (S := S) ζ) := by
  have heq : cvarRiskMap (S := S) ζ = supportRiskMap (cvarDualSet ζ) := by
    ext v q
    exact cvarRiskMap_eq_supportRiskMap hζ₀ hζ₁ v q
  rw [heq]
  exact isRiskTransitionMap_supportRiskMap (fun q ↦ ⟨_, pmf_mem_cvarDualSet hζ₀ hζ₁ q⟩)
    (fun q ↦ cvarDualSet_subset_isProbVec ζ q)

/-- For `0 < ζ ≤ 1`, the credal dual set of `cvarRiskMap ζ` at `q` equals `cvarDualSet ζ q`. -/
theorem dualRiskSet_cvarRiskMap {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (q : PMF S) :
    dualRiskSet (cvarRiskMap ζ) q = cvarDualSet ζ q := by
  have hfn : ∀ w : S → ℝ, cvarRiskMap ζ w q = supportRiskMap (cvarDualSet ζ) w q := fun w ↦
    cvarRiskMap_eq_supportRiskMap hζ₀ hζ₁ w q
  have hdual_eq :
      dualRiskSet (cvarRiskMap ζ) q = dualRiskSet (supportRiskMap (cvarDualSet ζ)) q := by
    ext p
    simp [mem_dualRiskSet_iff, hfn]
  rw [hdual_eq]
  exact dualRiskSet_supportRiskMap (fun q' ↦ ⟨_, pmf_mem_cvarDualSet hζ₀ hζ₁ q'⟩)
    (convex_cvarDualSet ζ) (isClosed_cvarDualSet ζ) (cvarDualSet_subset_isProbVec ζ) q

/-- Exact dual attainment in `cvarDualSet ζ q` for `0 < ζ ≤ 1`. -/
theorem exists_mem_cvarDualSet_dotProduct_eq {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (v : S → ℝ)
    (q : PMF S) :
    ∃ p ∈ cvarDualSet ζ q, v ⬝ᵥ p = cvarRiskMap ζ v q :=
  (cvarDualSet_attains_sup hζ₀ hζ₁ v q).1

/-- Specialization bridge from `cvarRUObj` on the uniform distribution on `Fin K` to
`ProbabilityTheory.discreteRUObj`. -/
theorem cvarRUObj_uniform {K : ℕ} (k : Fin K) (q : PMF (Fin K))
    (hq : ∀ j : Fin K, q j = (K : ℝ≥0∞)⁻¹) (x : Fin K → ℝ) (η : ℝ) :
    cvarRUObj (((K : ℝ) - (k.1 : ℝ)) / (K : ℝ)) x q η = discreteRUObj k x η := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 k.pos
  have hKk : (0 : ℝ) < (K : ℝ) - (k.1 : ℝ) := sub_pos.2 (Nat.cast_lt.2 k.isLt)
  rw [cvarRUObj_apply, discreteRUObj_apply]
  have hq_real : ∀ j : Fin K, (q j).toReal = (K : ℝ)⁻¹ := fun j ↦ by
    rw [hq j, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hq_real, ← Finset.sum_mul, inv_div]
  have hmul : (K : ℝ) / ((K : ℝ) - (k.1 : ℝ)) *
      ((∑ j : Fin K, max (x j - η) 0) * (K : ℝ)⁻¹) =
      ((K : ℝ) - (k.1 : ℝ))⁻¹ * ∑ j : Fin K, max (x j - η) 0 := by
    field_simp [hK.ne', hKk.ne']
  rw [hmul]

/-- Specialization bridge from `cvarRiskMap` on the uniform distribution on `Fin K` to
`ProbabilityTheory.discreteCVaR`. -/
theorem cvarRiskMap_uniform {K : ℕ} (k : Fin K) (q : PMF (Fin K))
    (hq : ∀ j : Fin K, q j = (K : ℝ≥0∞)⁻¹) (x : Fin K → ℝ) :
    cvarRiskMap (((K : ℝ) - (k.1 : ℝ)) / (K : ℝ)) x q = discreteCVaR k x := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 k.pos
  have hζ₀ : 0 < ((K : ℝ) - (k.1 : ℝ)) / (K : ℝ) :=
    div_pos (sub_pos.2 (Nat.cast_lt.2 k.isLt)) hK
  have hζ₁ : ((K : ℝ) - (k.1 : ℝ)) / (K : ℝ) ≤ 1 :=
    (div_le_one hK).2 (sub_le_self _ (Nat.cast_nonneg k.1))
  have hr1 : IsLeast (Set.range (cvarRUObj (((K : ℝ) - (k.1 : ℝ)) / (K : ℝ)) x q))
      (cvarRiskMap (((K : ℝ) - (k.1 : ℝ)) / (K : ℝ)) x q) := by
    rw [cvarRiskMap_eq_neg_boxMinCost hζ₀ hζ₁]
    exact isLeast_range_cvarRUObj hζ₀ hζ₁ x q
  have hr2 : IsLeast (Set.range (discreteRUObj k x)) (discreteCVaR k x) :=
    isLeast_range_discreteRUObj k x
  have hrange : Set.range (cvarRUObj (((K : ℝ) - (k.1 : ℝ)) / (K : ℝ)) x q) =
      Set.range (discreteRUObj k x) := by
    ext y
    refine exists_congr fun η ↦ ?_
    rw [cvarRUObj_uniform k q hq]
  rw [hrange] at hr1
  exact hr1.unique hr2

/-- Multiplicative probability-vector perturbation set using multipliers `ξ ∈ [1, 1 / ζ]`. -/
def cvarLiteralPerturbedSet (ζ : ℝ) (q : PMF S) : Set (S → ℝ) :=
  {p : S → ℝ | Matrix.IsProbVec p ∧
    ∃ ξ : S → ℝ, (∀ s : S, ξ s ∈ Set.Icc (1 : ℝ) (1 / ζ)) ∧ ∀ s : S, p s = (q s).toReal * ξ s}

/-- Multiplicative probability-vector perturbation set using multipliers `ξ ∈ [0, 1 / ζ]`. -/
def cvarRepairedPerturbedSet (ζ : ℝ) (q : PMF S) : Set (S → ℝ) :=
  {p : S → ℝ | Matrix.IsProbVec p ∧
    ∃ ξ : S → ℝ, (∀ s : S, ξ s ∈ Set.Icc (0 : ℝ) (1 / ζ)) ∧ ∀ s : S, p s = (q s).toReal * ξ s}

theorem cvarLiteralPerturbedSet_def (ζ : ℝ) (q : PMF S) :
    cvarLiteralPerturbedSet ζ q =
      {p : S → ℝ | Matrix.IsProbVec p ∧
        ∃ ξ : S → ℝ, (∀ s : S, ξ s ∈ Set.Icc (1 : ℝ) (1 / ζ)) ∧
          ∀ s : S, p s = (q s).toReal * ξ s} := rfl

theorem cvarRepairedPerturbedSet_def (ζ : ℝ) (q : PMF S) :
    cvarRepairedPerturbedSet ζ q =
      {p : S → ℝ | Matrix.IsProbVec p ∧
        ∃ ξ : S → ℝ, (∀ s : S, ξ s ∈ Set.Icc (0 : ℝ) (1 / ζ)) ∧
          ∀ s : S, p s = (q s).toReal * ξ s} := rfl

/-- Under `0 < ζ`, the perturbation set `cvarRepairedPerturbedSet ζ q` with multipliers in
`[0, 1 / ζ]` coincides identically with the dual polytope `cvarDualSet ζ q`. -/
theorem cvarRepairedPerturbedSet_eq_cvarDualSet {ζ : ℝ} (hζ₀ : 0 < ζ) (q : PMF S) :
    cvarRepairedPerturbedSet ζ q = cvarDualSet ζ q := by
  classical
  ext p
  rw [cvarRepairedPerturbedSet_def, Set.mem_ofPred_eq, mem_cvarDualSet_iff]
  constructor
  · rintro ⟨hp, ξ, hξ, hmul⟩
    refine ⟨fun s ↦ ⟨hp.nonneg s, ?_⟩, hp.sum_eq_one⟩
    rw [hmul s, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left (hξ s).2 ENNReal.toReal_nonneg
  · rintro ⟨hbounds, hsum⟩
    refine ⟨⟨fun s ↦ (hbounds s).1, hsum⟩,
      fun s ↦ if (q s).toReal = 0 then 0 else p s / (q s).toReal, fun s ↦ ?_, fun s ↦ ?_⟩
    · by_cases hq0 : (q s).toReal = 0
      · simp only [hq0, ↓reduceIte, Set.mem_Icc]
        exact ⟨le_rfl, div_nonneg zero_le_one hζ₀.le⟩
      · have hqpos : 0 < (q s).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
        simp only [hq0, ↓reduceIte, Set.mem_Icc]
        refine ⟨div_nonneg (hbounds s).1 hqpos.le, ?_⟩
        rw [div_le_div_iff₀ hqpos hζ₀, one_mul]
        exact (le_div_iff₀ hζ₀).1 (hbounds s).2
    · by_cases hq0 : (q s).toReal = 0
      · simp only [hq0, ↓reduceIte, mul_zero]
        have hp_le : p s ≤ 0 := by simpa [hq0] using (hbounds s).2
        exact le_antisymm hp_le (hbounds s).1
      · simp only [hq0, ↓reduceIte]
        exact (mul_div_cancel₀ (p s) hq0).symm

/-- Counterexample on `Fin 2` showing that restricting perturbation multipliers to
`ξ ∈ [1, 1 / ζ]` collapses `cvarLiteralPerturbedSet` to `{q}`: for `ζ = 1 / 2`, uniform
`q = (1 / 2, 1 / 2)`, and `v = ![0, 1]`, `sSup ((v ⬝ᵥ ·) '' cvarLiteralPerturbedSet ζ q) = 1 / 2`
while `cvarRiskMap (1 / 2) v q = 1`. -/
theorem exists_literal_eq_65_counterexample_fin_two :
    let ζ : ℝ := 1 / 2
    let q : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
      (by simp [ENNReal.mul_inv_cancel])
    let v : Fin 2 → ℝ := ![0, 1]
    cvarLiteralPerturbedSet ζ q = {fun s : Fin 2 ↦ (q s).toReal} ∧
      sSup ((fun p ↦ v ⬝ᵥ p) '' cvarLiteralPerturbedSet ζ q) = 1 / 2 ∧
      cvarRiskMap ζ v q = 1 ∧
      sSup ((fun p ↦ v ⬝ᵥ p) '' cvarLiteralPerturbedSet ζ q) ≠ cvarRiskMap ζ v q := by
  intro ζ q v
  have hq_val : ∀ s : Fin 2, (q s).toReal = 1 / 2 := fun s ↦ by
    simp [q, ENNReal.toReal_inv]
  have hset : cvarLiteralPerturbedSet ζ q = {fun s : Fin 2 ↦ (q s).toReal} := by
    ext p
    rw [cvarLiteralPerturbedSet_def, Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hp, ξ, hξ, hmul⟩
      have hge : ∀ s : Fin 2, (q s).toReal ≤ p s := fun s ↦ by
        rw [hmul s]
        exact le_mul_of_one_le_right ENNReal.toReal_nonneg (hξ s).1
      have heq_sum : ∑ s : Fin 2, (q s).toReal = ∑ s : Fin 2, p s := by
        rw [PMF.sum_toReal_eq_one q, hp.sum_eq_one]
      have hcoord := (Finset.sum_eq_sum_iff_of_le (fun s _ ↦ hge s)).1 heq_sum
      ext s
      exact (hcoord s (Finset.mem_univ s)).symm
    · rintro rfl
      refine ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one q⟩,
        fun _ ↦ 1, fun _ ↦ ⟨le_rfl, by norm_num [ζ]⟩, fun s ↦ (mul_one _).symm⟩
  have hsup : sSup ((fun p ↦ v ⬝ᵥ p) '' cvarLiteralPerturbedSet ζ q) = 1 / 2 := by
    rw [hset, image_singleton, csSup_singleton, dotProduct, Fin.sum_univ_two, hq_val 0, hq_val 1]
    simp [v]
  have hcvar : cvarRiskMap ζ v q = 1 := by
    rw [cvarRiskMap_eq_neg_boxMinCost (by norm_num) (by norm_num)]
    have hcost : Optimization.boxMinCost Finset.univ (-v) (fun s ↦ (q s).toReal / ζ) 1 = -1 := by
      refine le_antisymm ?_ ?_
      · rw [Optimization.boxMinCost_le_iff Finset.univ_nonempty]
        intro j _
        fin_cases j <;> simp [Optimization.boxMinLine_def, Fin.sum_univ_two, hq_val, v, ζ]
      · refine le_trans ?_ (Optimization.boxMinLine_le_boxMinCost
          (Finset.mem_univ (1 : Fin 2)) (-v) (fun s ↦ (q s).toReal / ζ) 1)
        simp [Optimization.boxMinLine_def, Fin.sum_univ_two, hq_val, v, ζ]
    rw [hcost]
    norm_num
  refine ⟨hset, hsup, hcvar, ?_⟩
  rw [hsup, hcvar]
  norm_num

end CVaRDefsAndDuality

/-! ### Proposition 9: Greedy Vertex Representation and Piecewise Affinity -/

section Proposition9PiecewiseAffine

variable {S : Type*} [Fintype S]

private lemma min_sub_max_zero_eq_sub_min {a b : ℝ} (hab : a ≤ b) :
    min (b - a) (max 0 (1 - a)) = min b 1 - min a 1 := by
  rcases le_total a 1 with ha1 | ha1
  · rcases le_total b 1 with hb1 | hb1
    · rw [max_eq_right (sub_nonneg.2 ha1), min_eq_left (by linarith),
        min_eq_left hb1, min_eq_left ha1]
    · rw [max_eq_right (sub_nonneg.2 ha1), min_eq_right (by linarith),
        min_eq_right hb1, min_eq_left ha1]
  · rw [max_eq_left (sub_nonpos.2 ha1), min_eq_right (sub_nonneg.2 hab),
      min_eq_right (ha1.trans hab), min_eq_right ha1, sub_self]

/-- Canonical greedy CVaR dual vertex `cvarGreedyVertex ζ q σ` associated with a permutation
`σ : Equiv.Perm S`, filling capacities `(q s).toReal / ζ` from the highest-ranked state
downward. -/
noncomputable def cvarGreedyVertex (ζ : ℝ) (q : PMF S) (σ : Equiv.Perm S) (s : S) : ℝ :=
  let e := (Fintype.equivFin S).symm
  let tail := ∑ j : Fin (Fintype.card S),
    if (Fintype.equivFin S) (σ.symm s) < j then (q (σ (e j))).toReal / ζ else 0
  min ((q s).toReal / ζ) (max 0 (1 - tail))

/-- Explicit vertex index formulation on `Fin n` used for greedy sorting and summation. -/
private noncomputable def finGreedyWeights {n : ℕ} (cap : Fin n → ℝ) (i : Fin n) : ℝ :=
  min (cap i) (max 0 (1 - ∑ j : Fin n, if i < j then cap j else 0))

private lemma finGreedyWeights_nonneg {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ i, 0 ≤ cap i)
    (i : Fin n) : 0 ≤ finGreedyWeights cap i :=
  le_min (hcap i) (le_max_left _ _)

private lemma finGreedyWeights_le_cap {n : ℕ} (cap : Fin n → ℝ) (i : Fin n) :
    finGreedyWeights cap i ≤ cap i :=
  min_le_left _ _

private lemma finGreedyWeights_sum_eq_one {n : ℕ} {cap : Fin n → ℝ} (hcap : ∀ i, 0 ≤ cap i)
    (hsum : 1 ≤ ∑ i : Fin n, cap i) : ∑ i : Fin n, finGreedyWeights cap i = 1 := by
  let tail : ℕ → ℝ := fun m ↦ ∑ j : Fin n, if m ≤ j.1 then cap j else 0
  have htail_step : ∀ i : Fin n,
      tail i.1 = cap i + tail (i.1 + 1) := fun i ↦ by
    have hsplit : ∀ j : Fin n,
        (if i.1 ≤ j.1 then cap j else 0) =
          (if j = i then cap i else 0) + (if i.1 + 1 ≤ j.1 then cap j else 0) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · have hne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
        by_cases hle : i.1 ≤ j.1
        · have hlt : i.1 + 1 ≤ j.1 := by omega
          simp [hji, hle, hlt]
        · have hnot : ¬ i.1 + 1 ≤ j.1 := by omega
          simp [hji, hle, hnot]
    simp only [tail]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hterm : ∀ i : Fin n,
      finGreedyWeights cap i = min (tail i.1) 1 - min (tail (i.1 + 1)) 1 := fun i ↦ by
    have htail_i : (∑ j : Fin n, if i < j then cap j else 0) = tail (i.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : i < j ↔ i.1 + 1 ≤ j.1 := by simp only [Fin.lt_def]; omega
      simp only [hiff]
    rw [finGreedyWeights, htail_i]
    have hsub : tail i.1 - tail (i.1 + 1) = cap i := by linarith [htail_step i]
    have hle : tail (i.1 + 1) ≤ tail i.1 := by linarith [htail_step i, hcap i]
    simpa [hsub] using min_sub_max_zero_eq_sub_min hle
  simp_rw [hterm]
  have htele : ∑ i : Fin n, (min (tail i.1) 1 - min (tail (i.1 + 1)) 1) =
      min (tail 0) 1 - min (tail n) 1 := by
    clear hsum hterm htail_step hcap
    induction n with
    | zero => simp [tail]
    | succ m _ =>
      have hfun : ∀ k : ℕ, k ≤ m + 1 →
          ∑ i : Fin (m + 1), (if i.1 < k then min (tail i.1) 1 - min (tail (i.1 + 1)) 1 else 0) =
            min (tail 0) 1 - min (tail k) 1 := by
        intro k hk
        induction k with
        | zero => simp
        | succ r ih =>
          have hr_lt : r < m + 1 := hk
          let ir : Fin (m + 1) := ⟨r, hr_lt⟩
          have hsplit : ∀ i : Fin (m + 1),
              (if i.1 < r + 1 then min (tail i.1) 1 - min (tail (i.1 + 1)) 1 else 0) =
                (if i.1 < r then min (tail i.1) 1 - min (tail (i.1 + 1)) 1 else 0) +
                (if i = ir then min (tail r) 1 - min (tail (r + 1)) 1 else 0) := fun i ↦ by
            by_cases hir : i = ir
            · subst hir; simp [ir]
            · have hne : i.1 ≠ r := fun h ↦ hir (Fin.ext h)
              have hiff : i.1 < r + 1 ↔ i.1 < r := by omega
              simp [hir, hiff]
          simp_rw [hsplit, Finset.sum_add_distrib]
          rw [ih (Nat.le_of_succ_le hk), Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          ring
      have hfull := hfun (m + 1) le_rfl
      simpa only [Fin.isLt, ↓reduceIte] using hfull
  rw [htele]
  have ht0 : tail 0 = ∑ j : Fin n, cap j := by simp [tail]
  have htn : tail n = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : ¬ n ≤ j.1 := Nat.not_le_of_gt j.isLt
    simp [hnot]
  rw [ht0, htn, min_eq_right hsum, min_eq_left zero_le_one, sub_zero]

private lemma cvarGreedyVertex_eq_finGreedyWeights (ζ : ℝ) (q : PMF S) (σ : Equiv.Perm S)
    (k : Fin (Fintype.card S)) :
    cvarGreedyVertex ζ q σ (σ ((Fintype.equivFin S).symm k)) =
      finGreedyWeights (fun i ↦ (q (σ ((Fintype.equivFin S).symm i))).toReal / ζ) k := by
  dsimp only [cvarGreedyVertex, finGreedyWeights]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Every greedy vertex `cvarGreedyVertex ζ q σ` belongs to `cvarDualSet ζ q` when `0 < ζ ≤ 1`.
-/
theorem cvarGreedyVertex_mem_cvarDualSet {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (q : PMF S)
    (σ : Equiv.Perm S) : cvarGreedyVertex ζ q σ ∈ cvarDualSet ζ q := by
  let e := (Fintype.equivFin S).symm
  let cap : Fin (Fintype.card S) → ℝ := fun i ↦ (q (σ (e i))).toReal / ζ
  have hcap : ∀ i, 0 ≤ cap i := fun i ↦ cvar_cap_nonneg hζ₀ q _
  have hsum : 1 ≤ ∑ i, cap i := by
    have heq : ∑ i : Fin (Fintype.card S), cap i = ∑ s : S, (q s).toReal / ζ := by
      exact (Equiv.sum_comp e (fun s ↦ (q (σ s)).toReal / ζ)).trans
        (Equiv.sum_comp σ (fun s ↦ (q s).toReal / ζ))
    rw [heq]
    exact cvar_one_le_sum_cap hζ₀ hζ₁ q
  refine ⟨fun s ↦ ?_, ?_⟩
  · let k : Fin (Fintype.card S) := (Fintype.equivFin S) (σ.symm s)
    have hs_eq : σ (e k) = s := by simp [k, e]
    rw [← hs_eq, cvarGreedyVertex_eq_finGreedyWeights]
    exact ⟨finGreedyWeights_nonneg hcap k, finGreedyWeights_le_cap cap k⟩
  · have hbij1 : ∑ s : S, cvarGreedyVertex ζ q σ s =
        ∑ s : S, cvarGreedyVertex ζ q σ (σ s) :=
      (Equiv.sum_comp σ (cvarGreedyVertex ζ q σ)).symm
    have hbij2 : ∑ s : S, cvarGreedyVertex ζ q σ (σ s) =
        ∑ k : Fin (Fintype.card S), cvarGreedyVertex ζ q σ (σ (e k)) :=
      (Equiv.sum_comp e (fun s ↦ cvarGreedyVertex ζ q σ (σ s))).symm
    rw [hbij1, hbij2]
    dsimp only [e]
    rw [Finset.sum_congr rfl fun k _ ↦ cvarGreedyVertex_eq_finGreedyWeights ζ q σ k]
    exact finGreedyWeights_sum_eq_one hcap hsum

/-- Greedy vertex representation of CVaR: for `0 < ζ ≤ 1`, `cvarRiskMap ζ v q` equals the
finite maximum of `v ⬝ᵥ cvarGreedyVertex ζ q σ` over all permutations `σ : Equiv.Perm S`. -/
theorem cvarRiskMap_eq_sup'_greedyVertex [DecidableEq S] {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (v : S → ℝ) (q : PMF S) :
    cvarRiskMap ζ v q = Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Equiv.Perm S ↦ v ⬝ᵥ cvarGreedyVertex ζ q σ) := by
  apply le_antisymm
  · let e := (Fintype.equivFin S).symm
    have hne : Nonempty S := nonempty_of_pmf q
    have hcard_pos : 0 < Fintype.card S := Fintype.card_pos
    let π_sort : Equiv.Perm (Fin (Fintype.card S)) := Tuple.sort (v ∘ e)
    let σ : Equiv.Perm S := ((Fintype.equivFin S).trans π_sort).trans e
    have hσ_e : ∀ i : Fin (Fintype.card S), σ (e i) = e (π_sort i) := fun i ↦ by
      simp [σ, e]
    let p : S → ℝ := cvarGreedyVertex ζ q σ
    have hp_mem : p ∈ cvarDualSet ζ q := cvarGreedyVertex_mem_cvarDualSet hζ₀ hζ₁ q σ
    let cap : Fin (Fintype.card S) → ℝ := fun i ↦ (q (e (π_sort i))).toReal / ζ
    let tail : Fin (Fintype.card S) → ℝ := fun i ↦ ∑ j, if i < j then cap j else 0
    let idxSet : Finset (Fin (Fintype.card S)) := Finset.univ.filter fun i ↦ tail i < 1
    have hlast_mem : ⟨Fintype.card S - 1, Nat.pred_lt hcard_pos.ne'⟩ ∈ idxSet := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : tail ⟨Fintype.card S - 1, Nat.pred_lt hcard_pos.ne'⟩ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬ (⟨Fintype.card S - 1, Nat.pred_lt hcard_pos.ne'⟩ :
            Fin (Fintype.card S)) < j := by
          simp only [Fin.lt_def]
          omega
        simp [hnot]
      rw [h0]
      exact zero_lt_one
    let i₀ : Fin (Fintype.card S) := idxSet.min' ⟨_, hlast_mem⟩
    have hi₀_mem : i₀ ∈ idxSet := Finset.min'_mem idxSet ⟨_, hlast_mem⟩
    have hi₀_tail : tail i₀ < 1 := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lb : 1 ≤ tail i₀ + cap i₀ := by
      by_cases hi0 : i₀.1 = 0
      · have hsum_all : ∑ j : Fin (Fintype.card S), cap j = tail i₀ + cap i₀ := by
          have hsplit : ∀ j : Fin (Fintype.card S),
              cap j = (if i₀ < j then cap j else 0) + (if j = i₀ then cap i₀ else 0) := fun j ↦ by
            by_cases hji : j = i₀
            · subst hji; simp
            · have hlt : i₀ < j := by
                simp only [Fin.lt_def, hi0]
                have hne : j.1 ≠ 0 := fun h ↦ hji (Fin.ext (by simp [hi0, h]))
                omega
              simp [hji, hlt]
          rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, tail]
        have h1_le : 1 ≤ ∑ j : Fin (Fintype.card S), cap j := by
          have heq : ∑ j : Fin (Fintype.card S), cap j = ∑ s : S, (q s).toReal / ζ := by
            have h1 := Equiv.sum_comp π_sort (fun j ↦ (q (e j)).toReal / ζ)
            exact h1.trans (Equiv.sum_comp e (fun s ↦ (q s).toReal / ζ))
          rw [heq]
          exact cvar_one_le_sum_cap hζ₀ hζ₁ q
        linarith
      · let i' : Fin (Fintype.card S) := ⟨i₀.1 - 1, by omega⟩
        have hi'_lt : i' < i₀ := by simp only [i', Fin.lt_def]; omega
        have hi'_not : i' ∉ idxSet := fun hm ↦
          (Finset.min'_le idxSet i' hm).not_gt hi'_lt
        rw [Finset.mem_filter] at hi'_not
        push Not at hi'_not
        have hge1 : 1 ≤ tail i' := hi'_not (Finset.mem_univ i')
        have htail_eq : tail i' = tail i₀ + cap i₀ := by
          have hsplit : ∀ j : Fin (Fintype.card S),
              (if i' < j then cap j else 0) =
                (if i₀ < j then cap j else 0) + (if j = i₀ then cap i₀ else 0) := fun j ↦ by
            by_cases hji : j = i₀
            · subst hji; simp [hi'_lt]
            · have hiff : i' < j ↔ i₀ < j := by
                simp only [Fin.lt_def, i']
                have hne : j.1 ≠ i₀.1 := fun h ↦ hji (Fin.ext h)
                omega
              simp [hji, hiff]
          simp only [tail]
          rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
        linarith
    let z₀ : ℝ := v (e (π_sort i₀))
    have hcomp_slack : ∀ s : S,
        (-z₀ < -v s → p s = 0) ∧ (-v s < -z₀ → p s = (q s).toReal / ζ) := fun s ↦ by
      let k : Fin (Fintype.card S) := π_sort.symm ((Fintype.equivFin S) s)
      have hs_eq : e (π_sort k) = s := by simp [k, e]
      have hp_eq : p s = finGreedyWeights cap k := by
        have heq := cvarGreedyVertex_eq_finGreedyWeights ζ q σ k
        change p (σ (e k)) = finGreedyWeights (fun i ↦ (q (σ (e i))).toReal / ζ) k at heq
        simpa only [hσ_e, hs_eq] using heq
      have hk_mono : Monotone (fun i ↦ v (e (π_sort i))) := Tuple.monotone_sort (v ∘ e)
      constructor
      · intro hlt
        have hvlt : v (e (π_sort k)) < v (e (π_sort i₀)) := by rw [hs_eq]; linarith
        have hk_lt : k < i₀ := by
          by_contra hge
          push Not at hge
          exact hvlt.not_ge (hk_mono hge)
        have htail_ge : 1 ≤ tail k := by
          have hsplit : tail i₀ + cap i₀ ≤ tail k := by
            calc tail i₀ + cap i₀
                = ∑ j : Fin (Fintype.card S),
                    ((if i₀ < j then cap j else 0) + if j = i₀ then cap i₀ else 0) := by
                    simp [tail, Finset.sum_add_distrib]
              _ ≤ ∑ j : Fin (Fintype.card S), if k < j then cap j else 0 := by
                    refine Finset.sum_le_sum fun j _ ↦ ?_
                    by_cases hji : j = i₀
                    · subst hji; simp [hk_lt]
                    · have hki : i₀ < j → k < j := fun h ↦ hk_lt.trans h
                      by_cases hij : i₀ < j
                      · simp [hji, hij, hki hij]
                      · simp only [hji, hij, ↓reduceIte, add_zero]
                        split_ifs
                        · exact cvar_cap_nonneg hζ₀ q _
                        · exact le_rfl
          exact hi₀_lb.trans hsplit
        rw [hp_eq, finGreedyWeights]
        have hmax0 : max 0 (1 - ∑ j : Fin (Fintype.card S), if k < j then cap j else 0) = 0 :=
          max_eq_left (sub_nonpos.2 htail_ge)
        rw [hmax0, min_eq_right (cvar_cap_nonneg hζ₀ q _)]
      · intro hlt
        have hvgt : v (e (π_sort i₀)) < v (e (π_sort k)) := by rw [hs_eq]; linarith
        have hk_gt : i₀ < k := by
          by_contra hle
          push Not at hle
          exact hvgt.not_ge (hk_mono hle)
        have htail_sum : (∑ j : Fin (Fintype.card S), if k < j then cap j else 0) + cap k ≤
            tail i₀ := by
          calc (∑ j : Fin (Fintype.card S), if k < j then cap j else 0) + cap k
              = ∑ j : Fin (Fintype.card S),
                  ((if k < j then cap j else 0) + if j = k then cap k else 0) := by
                  simp [Finset.sum_add_distrib]
            _ ≤ tail i₀ := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  by_cases hjk : j = k
                  · subst hjk; simp [hk_gt]
                  · have hkj : k < j → i₀ < j := fun h ↦ hk_gt.trans h
                    by_cases hkj' : k < j
                    · simp [hjk, hkj', hkj hkj']
                    · simp only [hjk, hkj', ↓reduceIte, add_zero]
                      split_ifs
                      · exact cvar_cap_nonneg hζ₀ q _
                      · exact le_rfl
        rw [hp_eq, finGreedyWeights, ← hs_eq]
        change min (cap k) (max 0 (1 - tail k)) = cap k
        rw [min_eq_left (le_max_of_le_right (by linarith))]
    have hline_eq := (Optimization.boxMinLine_eq_sum_mul_iff (-z₀)
      ((cvarDualSet_eq_isBoxSumFeasible ζ q p).1 hp_mem) (c := -v)).2 (fun s _ ↦ hcomp_slack s)
    have hcvar_eq : cvarRiskMap ζ v q = v ⬝ᵥ p := by
      have hge := cvarRiskMap_le_cvarRUObj hζ₀ hζ₁ v q z₀
      have hle : v ⬝ᵥ p ≤ cvarRiskMap ζ v q :=
        (cvarDualSet_attains_sup hζ₀ hζ₁ v q).2 ⟨p, hp_mem, rfl⟩
      have hru : cvarRUObj ζ v q z₀ = v ⬝ᵥ p := by
        rw [cvarRUObj_eq_neg_boxMinLine, hline_eq]
        simp [dotProduct, Finset.sum_neg_distrib]
      linarith
    rw [hcvar_eq]
    exact Finset.le_sup' (fun τ : Equiv.Perm S ↦ v ⬝ᵥ cvarGreedyVertex ζ q τ) (Finset.mem_univ σ)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ ↦ ?_
    exact (cvarDualSet_attains_sup hζ₀ hζ₁ v q).2
      ⟨cvarGreedyVertex ζ q σ, cvarGreedyVertex_mem_cvarDualSet hζ₀ hζ₁ q σ, rfl⟩

/-- Local `PC¹` regularity of CVaR: for `0 < ζ ≤ 1` and any `q : PMF S`, `v ↦ cvarRiskMap ζ v q`
is locally `PC¹` everywhere on `S → ℝ`. -/
theorem isPiecewiseC1At_cvarRiskMap {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (q : PMF S)
    (v : S → ℝ) :
    Optimization.IsPiecewiseC1At (fun u : S → ℝ ↦ cvarRiskMap ζ u q) v := by
  have hne : Nonempty S := nonempty_of_pmf q
  have hfun : (fun u : S → ℝ ↦ cvarRiskMap ζ u q) =
      fun u ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : S ↦
        u j + ∑ k : S, max 0 (u k - u j) * ((q k).toReal / ζ)) := by
    ext u
    rw [cvarRiskMap_eq_neg_boxMinCost hζ₀ hζ₁,
      Optimization.boxMinCost_of_nonempty Finset.univ_nonempty]
    have hneg_sup : -Finset.univ.sup' Finset.univ_nonempty (fun j : S ↦
        Optimization.boxMinLine Finset.univ (-u) (fun k ↦ (q k).toReal / ζ) ((-u) j) 1) =
        Finset.univ.inf' Finset.univ_nonempty (fun j : S ↦
          -Optimization.boxMinLine Finset.univ (-u) (fun k ↦ (q k).toReal / ζ) ((-u) j) 1) := by
      apply le_antisymm
      · refine Finset.le_inf' Finset.univ_nonempty _ fun j hj ↦ ?_
        exact neg_le_neg (Finset.le_sup' (fun k : S ↦
          Optimization.boxMinLine Finset.univ (-u) (fun t ↦ (q t).toReal / ζ) ((-u) k) 1) hj)
      · rw [le_neg]
        refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
        rw [le_neg]
        exact Finset.inf'_le (fun k : S ↦
          -Optimization.boxMinLine Finset.univ (-u) (fun t ↦ (q t).toReal / ζ) ((-u) k) 1) hj
    rw [hneg_sup]
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    have hz : (-u) j = -u j := rfl
    rw [hz, ← cvarRUObj_eq_neg_boxMinLine, cvarRUObj_apply]
    simp only [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [max_comm, div_eq_mul_inv]
      ring
  rw [hfun]
  refine Optimization.IsPiecewiseC1At.finset_inf' Finset.univ_nonempty fun j _ ↦ ?_
  have hproj : ∀ t : S, Optimization.IsPiecewiseC1At (fun u : S → ℝ ↦ u t) v := fun t ↦ by
    simpa only [ContinuousLinearMap.proj_apply, add_zero] using
      Optimization.isPiecewiseC1At_affine (ContinuousLinearMap.proj (R := ℝ) t) 0 v
  suffices hsum : ∀ s : Finset S, Optimization.IsPiecewiseC1At
      (fun u : S → ℝ ↦ ∑ k ∈ s, max 0 (u k - u j) * ((q k).toReal / ζ)) v by
    exact (hproj j).add (hsum Finset.univ)
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Optimization.isPiecewiseC1At_const (0 : ℝ) v
  | @insert k s hks ih =>
    have heq : (fun u : S → ℝ ↦ ∑ t ∈ insert k s, max 0 (u t - u j) * ((q t).toReal / ζ)) =
        fun u ↦ max 0 (u k - u j) * ((q k).toReal / ζ) +
          ∑ t ∈ s, max 0 (u t - u j) * ((q t).toReal / ζ) := funext fun u ↦
      Finset.sum_insert hks
    rw [heq]
    have hk_sub : Optimization.IsPiecewiseC1At (fun u : S → ℝ ↦ u k - u j) v :=
      (hproj k).sub (hproj j)
    have hk_max : Optimization.IsPiecewiseC1At (fun u : S → ℝ ↦ Max.max 0 (u k - u j)) v :=
      (Optimization.isPiecewiseC1At_const 0 v).max hk_sub
    have hk_mul : Optimization.IsPiecewiseC1At
        (fun u : S → ℝ ↦ ((q k).toReal / ζ) • Max.max 0 (u k - u j)) v :=
      hk_max.smul ((q k).toReal / ζ)
    have hmul_comm : ∀ u : S → ℝ, max 0 (u k - u j) * ((q k).toReal / ζ) =
        ((q k).toReal / ζ) • Max.max 0 (u k - u j) := fun u ↦ by
      simp [smul_eq_mul, mul_comm]
    simp_rw [hmul_comm]
    exact hk_mul.add ih

/-- Local `PC¹` regularity of the CVaR Bellman operator `D` everywhere on `S → ℝ`. -/
theorem isPiecewiseC1At_optRiskOp_cvar {A : Type*} {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ)
    (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    Optimization.IsPiecewiseC1At (optRiskOp (cvarRiskMap ζ) P g avail γ hAvail) v := by
  have heq : optRiskOp (cvarRiskMap ζ) P g avail γ hAvail =
      fun u s ↦ (avail s).inf' (hAvail s) (fun a ↦ g s a + γ * cvarRiskMap ζ u (P s a)) := by
    ext u s
    simp_rw [optRiskOp_apply, riskActionVal_def]
  rw [heq]
  refine Optimization.IsPiecewiseC1At.pi fun s ↦ ?_
  refine Optimization.IsPiecewiseC1At.finset_inf' (hAvail s) fun a _ ↦ ?_
  have h1 : Optimization.IsPiecewiseC1At (fun _ : S → ℝ ↦ g s a) v :=
    Optimization.isPiecewiseC1At_const _ v
  have h2 : Optimization.IsPiecewiseC1At (fun u : S → ℝ ↦ γ • cvarRiskMap ζ u (P s a)) v :=
    (isPiecewiseC1At_cvarRiskMap hζ₀ hζ₁ (P s a) v).smul γ
  simpa only [smul_eq_mul] using h1.add h2

end Proposition9PiecewiseAffine

/-! ### Exact Local Face Stability and Q-Quadratic Convergence on CVaR MDPs -/

section CVaRLocalQuadratic

variable {S A : Type*} [Fintype S]

private lemma exists_ball_dualRiskArgmax_cvar_single {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (q : PMF S) (vStar : S → ℝ) :
    ∃ ρ > 0, ∀ v ∈ Metric.ball vStar ρ,
      dualRiskArgmax (cvarRiskMap ζ) q v ⊆ dualRiskArgmax (cvarRiskMap ζ) q vStar := by
  classical
  let diffs : Finset (S × S) :=
    Finset.univ.filter fun p : S × S ↦ vStar p.1 < vStar p.2
  by_cases hne : diffs.Nonempty
  · let δ : ℝ := diffs.inf' hne fun p ↦ vStar p.2 - vStar p.1
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).2 fun p hp ↦
      sub_pos.2 (Finset.mem_filter.mp hp).2
    refine ⟨δ / 3, by positivity, fun v hv p hp ↦ ?_⟩
    have hv_norm : ‖v - vStar‖ < δ / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hp_dual : p ∈ cvarDualSet ζ q := (dualRiskSet_cvarRiskMap hζ₀ hζ₁ q) ▸ hp.1
    have hp_feas := (cvarDualSet_eq_isBoxSumFeasible ζ q p).1 hp_dual
    obtain ⟨j, hj⟩ := exists_cvarRUObj_eq_cvarRiskMap hζ₀ hζ₁ v q
    have hline_v : Optimization.boxMinLine Finset.univ (-v) (fun s ↦ (q s).toReal / ζ) (-v j) 1 =
        ∑ s : S, (-v s) * p s := by
      have hru_v : cvarRUObj ζ v q (v j) = v ⬝ᵥ p := hj.trans hp.2.symm
      rw [cvarRUObj_eq_neg_boxMinLine] at hru_v
      simp only [dotProduct] at hru_v
      have hneg : ∑ s : S, (-v s) * p s = -∑ s : S, v s * p s := by
        simp [Finset.sum_neg_distrib]
      linarith
    have hcs_v := (Optimization.boxMinLine_eq_sum_mul_iff (-v j) hp_feas (c := -v)).1 hline_v
    have hcs_vStar : ∀ k ∈ (Finset.univ : Finset S),
        (-vStar j < -vStar k → p k = 0) ∧ (-vStar k < -vStar j → p k = (q k).toReal / ζ) := by
      intro k _
      constructor
      · intro hlt
        have hlt' : vStar k < vStar j := by linarith
        have hmem : (k, j) ∈ diffs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩
        have hgap : δ ≤ vStar j - vStar k :=
          Finset.inf'_le (fun p : S × S ↦ vStar p.2 - vStar p.1) hmem
        have hk_n : |v k - vStar k| < δ / 3 := (norm_le_pi_norm (v - vStar) k).trans_lt hv_norm
        have hj_n : |v j - vStar j| < δ / 3 := (norm_le_pi_norm (v - vStar) j).trans_lt hv_norm
        have hvk_lt : -v j < -v k := by
          linarith [(abs_lt.1 hk_n).2, (abs_lt.1 hj_n).1]
        exact (hcs_v k (Finset.mem_univ k)).1 hvk_lt
      · intro hlt
        have hlt' : vStar j < vStar k := by linarith
        have hmem : (j, k) ∈ diffs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩
        have hgap : δ ≤ vStar k - vStar j :=
          Finset.inf'_le (fun p : S × S ↦ vStar p.2 - vStar p.1) hmem
        have hk_n : |v k - vStar k| < δ / 3 := (norm_le_pi_norm (v - vStar) k).trans_lt hv_norm
        have hj_n : |v j - vStar j| < δ / 3 := (norm_le_pi_norm (v - vStar) j).trans_lt hv_norm
        have hvk_gt : -v k < -v j := by
          linarith [(abs_lt.1 hk_n).1, (abs_lt.1 hj_n).2]
        exact (hcs_v k (Finset.mem_univ k)).2 hvk_gt
    have hline_vStar :=
      (Optimization.boxMinLine_eq_sum_mul_iff (-vStar j) hp_feas (c := -vStar)).2 hcs_vStar
    have hru_vStar : cvarRUObj ζ vStar q (vStar j) = vStar ⬝ᵥ p := by
      rw [cvarRUObj_eq_neg_boxMinLine, hline_vStar]
      simp [dotProduct, Finset.sum_neg_distrib]
    have hvStar_set : p ∈ dualRiskSet (cvarRiskMap ζ) q :=
      (dualRiskSet_cvarRiskMap hζ₀ hζ₁ q).symm ▸ hp_dual
    refine ⟨hvStar_set, le_antisymm (hvStar_set.2 vStar) ?_⟩
    rw [← hru_vStar]
    exact cvarRiskMap_le_cvarRUObj hζ₀ hζ₁ vStar q (vStar j)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun _ _ p hp ↦ ?_⟩
    have hp_dual : p ∈ cvarDualSet ζ q := (dualRiskSet_cvarRiskMap hζ₀ hζ₁ q) ▸ hp.1
    have hvStar_set : p ∈ dualRiskSet (cvarRiskMap ζ) q :=
      (dualRiskSet_cvarRiskMap hζ₀ hζ₁ q).symm ▸ hp_dual
    refine ⟨hvStar_set, le_antisymm (hvStar_set.2 vStar) ?_⟩
    have hconst : ∀ s t : S, vStar s = vStar t := fun s t ↦ by
      have h1 : (s, t) ∉ diffs := by rw [hne]; exact Finset.notMem_empty _
      have h2 : (t, s) ∉ diffs := by rw [hne]; exact Finset.notMem_empty _
      simp only [diffs, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1 h2
      exact le_antisymm h2 h1
    by_cases hneS : Nonempty S
    · obtain ⟨s₀⟩ := hneS
      have hdot : vStar ⬝ᵥ p = vStar s₀ := by
        calc vStar ⬝ᵥ p = ∑ s : S, vStar s * p s := rfl
          _ = ∑ s : S, vStar s₀ * p s := Finset.sum_congr rfl fun s _ ↦ by rw [hconst s s₀]
          _ = vStar s₀ * ∑ s : S, p s := (Finset.mul_sum _ _ _).symm
          _ = vStar s₀ := by rw [hp_dual.2, mul_one]
      have hru : cvarRUObj ζ vStar q (vStar s₀) = vStar s₀ := by
        simp [cvarRUObj_apply, hconst _ s₀]
      rw [hdot, ← hru]
      exact cvarRiskMap_le_cvarRUObj hζ₀ hζ₁ vStar q (vStar s₀)
    · exact False.elim ((hneS (nonempty_of_pmf q)))

/-- Complementary-slackness face stability for CVaR MDPs: on an open ball around `v*`, every
worst-case distribution at `(P s a, v)` (`a ∈ avail s`) remains a worst-case distribution at
`(P s a, v*)`. -/
theorem exists_ball_dualRiskArgmax_cvar_subset {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (P : S → A → PMF S) (avail : S → Finset A) (vStar : S → ℝ) :
    ∃ ρ > 0, ∀ v ∈ Metric.ball vStar ρ, ∀ s : S, ∀ a ∈ avail s,
      dualRiskArgmax (cvarRiskMap ζ) (P s a) v ⊆
        dualRiskArgmax (cvarRiskMap ζ) (P s a) vStar := by
  classical
  have hall : ∀ᶠ v in 𝓝 vStar, ∀ s : S, ∀ a ∈ avail s,
      dualRiskArgmax (cvarRiskMap ζ) (P s a) v ⊆
        dualRiskArgmax (cvarRiskMap ζ) (P s a) vStar := by
    refine Filter.eventually_all.2 fun s ↦ ?_
    have hs : ∀ a : avail s, ∀ᶠ v in 𝓝 vStar,
        dualRiskArgmax (cvarRiskMap ζ) (P s a.1) v ⊆
          dualRiskArgmax (cvarRiskMap ζ) (P s a.1) vStar := fun a ↦ by
      obtain ⟨ρa, hρa, ha⟩ := exists_ball_dualRiskArgmax_cvar_single hζ₀ hζ₁ (P s a.1) vStar
      exact Filter.mem_of_superset (Metric.ball_mem_nhds vStar hρa) ha
    exact (Filter.eventually_all.2 hs).mono fun v hv a ha ↦ hv ⟨a, ha⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hall
  exact ⟨ρ, hρ, fun v hv s a ha ↦ hball hv s a ha⟩

/-- Exact local vanishing of the auxiliary residual discrepancies (`C₁ = C₂ = C₃ = 0`) on an open
ball around `v*` for any CVaR MDP (`0 < ζ ≤ 1`). -/
theorem exists_ball_cvar_exact_aux {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    let hχ := isRiskTransitionMap_cvarRiskMap (S := S) hζ₀ hζ₁
    let vStar := optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v ∈ Metric.ball vStar ρ,
      (∀ K : S → A → PMF S, IsWorstCaseKernel (cvarRiskMap ζ) P avail v K →
        auxOptRiskOp K g avail γ hAvail vStar = vStar) ∧
      (∀ π : RiskPolicy avail, IsRiskGreedyPolicy (cvarRiskMap ζ) P g avail γ hAvail v π →
        policyRiskOp (cvarRiskMap ζ) P g avail γ π vStar = vStar) ∧
      (∀ (K : S → A → PMF S) (π : RiskPolicy avail),
        IsWorstCaseKernel (cvarRiskMap ζ) P avail v K →
        IsRiskGreedyPolicy (cvarRiskMap ζ) P g avail γ hAvail v π →
        auxPolicyRiskOp K g avail γ π vStar = vStar) := by
  classical
  intro hχ vStar
  obtain ⟨ρ₁, hρ₁, hdual⟩ := exists_ball_dualRiskArgmax_cvar_subset hζ₀ hζ₁ P avail vStar
  let subopt : Finset (S × A) :=
    Finset.univ.biUnion fun s : S ↦
      ((avail s).filter fun a ↦
        vStar s < riskActionVal (cvarRiskMap ζ) P g γ vStar s a).image (fun a ↦ (s, a))
  have hgreedy_ball : ∃ ρ₂ > 0, ∀ v ∈ Metric.ball vStar ρ₂, ∀ π : RiskPolicy avail,
      IsRiskGreedyPolicy (cvarRiskMap ζ) P g avail γ hAvail v π →
      IsRiskGreedyPolicy (cvarRiskMap ζ) P g avail γ hAvail vStar π := by
    by_cases hne : subopt.Nonempty
    · let gap : ℝ := subopt.inf' hne fun p ↦
        riskActionVal (cvarRiskMap ζ) P g γ vStar p.1 p.2 - vStar p.1
      have hgap : 0 < gap := (Finset.lt_inf'_iff hne).2 fun p hp ↦ by
        simp only [subopt, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and] at hp
        rcases hp with ⟨s, a, ⟨_, hlt⟩, rfl⟩
        exact sub_pos.2 hlt
      refine ⟨gap / 3, by positivity, fun v hv π hπ ↦ ?_⟩
      rw [isRiskGreedyPolicy_iff_forall]
      intro s a ha
      have hv_norm : ‖v - vStar‖ < gap / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hvStar_eq : optRiskOp (cvarRiskMap ζ) P g avail γ hAvail vStar s = vStar s :=
        congrFun (optRiskOp_optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail) s
      obtain ⟨a₀, ha₀_mem, ha₀_val⟩ := Finset.exists_mem_eq_inf' (hAvail s)
        (fun b ↦ riskActionVal (cvarRiskMap ζ) P g γ vStar s b)
      have ha₀_eq : riskActionVal (cvarRiskMap ζ) P g γ vStar s a₀ = vStar s := by
        simpa only [optRiskOp_apply] using ha₀_val.symm.trans hvStar_eq
      have hnot_lt : ¬ vStar s < riskActionVal (cvarRiskMap ζ) P g γ vStar s (π.act s) :=
        fun hlt ↦ by
          have hp_mem : (s, π.act s) ∈ subopt := by
            simp only [subopt, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
              Finset.mem_filter, true_and]
            exact ⟨s, π.act s, ⟨π.mem s, hlt⟩, rfl⟩
          have hgap_le : gap ≤ riskActionVal (cvarRiskMap ζ) P g γ vStar s (π.act s) - vStar s :=
            Finset.inf'_le (fun p : S × A ↦
              riskActionVal (cvarRiskMap ζ) P g γ vStar p.1 p.2 - vStar p.1) hp_mem
          have hdiff_a₀ : |riskActionVal (cvarRiskMap ζ) P g γ v s a₀ -
              riskActionVal (cvarRiskMap ζ) P g γ vStar s a₀| ≤ γ * ‖v - vStar‖ :=
            abs_riskActionVal_sub_le (cvarRiskMap ζ) P g hχ hγ₀ v vStar s a₀
          have hdiff_π : |riskActionVal (cvarRiskMap ζ) P g γ v s (π.act s) -
              riskActionVal (cvarRiskMap ζ) P g γ vStar s (π.act s)| ≤ γ * ‖v - vStar‖ :=
            abs_riskActionVal_sub_le (cvarRiskMap ζ) P g hχ hγ₀ v vStar s (π.act s)
          have hle_π : riskActionVal (cvarRiskMap ζ) P g γ v s (π.act s) ≤
              riskActionVal (cvarRiskMap ζ) P g γ v s a₀ :=
            (isRiskGreedyPolicy_iff_forall _ _ _ _ _ _ _ _).1 hπ s a₀ ha₀_mem
          have hγnorm : γ * ‖v - vStar‖ < gap / 3 := by
            calc γ * ‖v - vStar‖ ≤ 1 * ‖v - vStar‖ :=
                  mul_le_mul_of_nonneg_right hγ₁.le (norm_nonneg _)
              _ = ‖v - vStar‖ := one_mul _
              _ < gap / 3 := hv_norm
          linarith [(abs_le.1 hdiff_a₀).2, (abs_le.1 hdiff_π).1]
      have hact_le : riskActionVal (cvarRiskMap ζ) P g γ vStar s (π.act s) ≤ vStar s :=
        not_lt.1 hnot_lt
      have hv_le_a : vStar s ≤ riskActionVal (cvarRiskMap ζ) P g γ vStar s a := by
        rw [← hvStar_eq]
        exact optRiskOp_le_riskActionVal (cvarRiskMap ζ) P g avail γ hAvail vStar s ha
      exact hact_le.trans hv_le_a
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun _ _ π _ ↦ ?_⟩
      rw [isRiskGreedyPolicy_iff_forall]
      intro s a ha
      have hno : (s, π.act s) ∉ subopt := by rw [hne]; exact Finset.notMem_empty _
      simp only [subopt, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        true_and, not_exists, not_and, Prod.mk.injEq] at hno
      have hact_le : riskActionVal (cvarRiskMap ζ) P g γ vStar s (π.act s) ≤ vStar s := by
        by_contra hlt
        push Not at hlt
        exact hno s (π.act s) ⟨π.mem s, hlt⟩ rfl rfl
      have hvStar_eq : optRiskOp (cvarRiskMap ζ) P g avail γ hAvail vStar s = vStar s :=
        congrFun (optRiskOp_optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail) s
      exact hact_le.trans
        (hvStar_eq ▸ optRiskOp_le_riskActionVal (cvarRiskMap ζ) P g avail γ hAvail vStar s ha)
  obtain ⟨ρ₂, hρ₂, hgreedy⟩ := hgreedy_ball
  refine ⟨Min.min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun v hv ↦ ?_⟩
  have hv₁ : v ∈ Metric.ball vStar ρ₁ := Metric.ball_subset_ball (min_le_left _ _) hv
  have hv₂ : v ∈ Metric.ball vStar ρ₂ := Metric.ball_subset_ball (min_le_right _ _) hv
  have hK_vStar : ∀ K : S → A → PMF S, IsWorstCaseKernel (cvarRiskMap ζ) P avail v K →
      IsWorstCaseKernel (cvarRiskMap ζ) P avail vStar K := fun K hK s a ha ↦ by
    have hp : (fun s' ↦ (K s a s').toReal) ∈ dualRiskArgmax (cvarRiskMap ζ) (P s a) vStar :=
      hdual v hv₁ s a ha (hK s a ha)
    exact hp
  refine ⟨fun K hK ↦ ?_, fun π hπ ↦ ?_, fun K π hK hπ ↦ ?_⟩
  · rw [auxOptRiskOp_self_eq g avail γ hAvail (hK_vStar K hK)]
    exact optRiskOp_optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
  · rw [(isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 (hgreedy v hv₂ π hπ)]
    exact optRiskOp_optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
  · rw [auxPolicyRiskOp_self_eq g avail γ (hK_vStar K hK) π,
      (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 (hgreedy v hv₂ π hπ)]
    exact optRiskOp_optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail

private lemma cvar_quad_unpack {E : Type*} [NormedAddCommGroup E] {v : ℕ → E} {vStar : E}
    {ρ δ γ : ℝ}
    (h : (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖) ∧
      (∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ (1 - γ)⁻¹ * 0 * ‖v k - vStar‖ ^ 2) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar) :
    (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ 0 * ‖v k - vStar‖ ^ 2) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Optimization.ConvergesQSuperlinearlyTo v vStar :=
  ⟨h.1, fun k ↦ by simpa using h.2.2.2.1 k, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Local exact Q-quadratic convergence of SNMI on any CVaR MDP (`0 < ζ ≤ 1`). -/
theorem snm1_cvar_local_quadratic {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    (let hχ := isRiskTransitionMap_cvarRiskMap (S := S) hζ₀ hζ₁
    let vStar := optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v : ℕ → S → ℝ, IsSNMISeq (cvarRiskMap ζ) P g avail γ hAvail v →
      v 0 ∈ Metric.ball vStar ρ →
      (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ 0 * ‖v k - vStar‖ ^ 2) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar) := by
  intro hχ vStar
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_cvar_exact_aux hζ₀ hζ₁ P g avail hγ₀ hγ₁ hAvail
  exact ⟨ρ, hρ, fun v hv hv0 ↦ cvar_quad_unpack
    (snm1_local_quadratic_convergence hχ hγ₀ hγ₁ (U' := Metric.ball vStar ρ) Subset.rfl le_rfl
      (fun u hu K hK ↦ by rw [(hball u hu).1 K hK, sub_self, norm_zero, zero_mul])
      hv hv0 (by simp))⟩

/-- Local exact Q-quadratic convergence of SNMII on any CVaR MDP (`0 < ζ ≤ 1`). -/
theorem snm2_cvar_local_quadratic {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    (let hχ := isRiskTransitionMap_cvarRiskMap (S := S) hζ₀ hζ₁
    let vStar := optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v : ℕ → S → ℝ, IsSNMIISeq (cvarRiskMap ζ) P g avail γ hAvail v →
      v 0 ∈ Metric.ball vStar ρ →
      (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ 0 * ‖v k - vStar‖ ^ 2) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar) := by
  intro hχ vStar
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_cvar_exact_aux hζ₀ hζ₁ P g avail hγ₀ hγ₁ hAvail
  exact ⟨ρ, hρ, fun v hv hv0 ↦ cvar_quad_unpack
    (snm2_local_quadratic_convergence hχ hγ₀ hγ₁ (U' := Metric.ball vStar ρ) Subset.rfl le_rfl
      (fun u hu π hπ ↦ by rw [(hball u hu).2.1 π hπ, sub_self, norm_zero, zero_mul])
      hv hv0 (by simp))⟩

/-- Local exact Q-quadratic convergence of SNMIII on any CVaR MDP (`0 < ζ ≤ 1`). -/
theorem snm3_cvar_local_quadratic {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    (let hχ := isRiskTransitionMap_cvarRiskMap (S := S) hζ₀ hζ₁
    let vStar := optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v : ℕ → S → ℝ, IsSNMIIISeq (cvarRiskMap ζ) P g avail γ hAvail v →
      v 0 ∈ Metric.ball vStar ρ →
      (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ 0 * ‖v k - vStar‖ ^ 2) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar) := by
  intro hχ vStar
  obtain ⟨ρ, hρ, hball⟩ := exists_ball_cvar_exact_aux hζ₀ hζ₁ P g avail hγ₀ hγ₁ hAvail
  exact ⟨ρ, hρ, fun v hv hv0 ↦ cvar_quad_unpack
    (snm3_local_quadratic_convergence hχ hγ₀ hγ₁ (U' := Metric.ball vStar ρ) Subset.rfl le_rfl
      (fun u hu K π hK hπ ↦ by
        rw [(hball u hu).2.2 K π hK hπ, sub_self, norm_zero, zero_mul])
      hv hv0 (by simp))⟩

/-- Local Q-superlinear convergence of SNMIII on CVaR MDPs (`0 < ζ ≤ 1`) obtained from
`isPiecewiseC1At_cvarRiskMap` and `snm3_local_q_superlinear`. -/
theorem snm3_cvar_local_q_superlinear {ζ : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hAvail : ∀ s : S, (avail s).Nonempty) :
    let hχ := isRiskTransitionMap_cvarRiskMap (S := S) hζ₀ hζ₁
    let vStar := optRiskValue (cvarRiskMap ζ) P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v : ℕ → S → ℝ, IsSNMIIISeq (cvarRiskMap ζ) P g avail γ hAvail v →
      v 0 ∈ Metric.ball vStar ρ →
      (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar :=
  snm3_local_q_superlinear (isRiskTransitionMap_cvarRiskMap hζ₀ hζ₁) P g avail hγ₀ hγ₁ hAvail
    (fun s a _ ↦ isPiecewiseC1At_cvarRiskMap hζ₀ hζ₁ (P s a) _)

end CVaRLocalQuadratic

section CVaRWitness

open Filter Set
open scoped BigOperators ENNReal NNReal Matrix Topology

/-- Joint intended-domain witness on a nontrivial `Fin 2 × Fin 2` CVaR MDP (`ζ = 1 / 2`,
`γ = 1 / 2`, uniform transitions under action `0` in state `0` with cost `0`, deterministic
transition to `0` under action `1` with cost `1`, and deterministic transition to `0` with cost `2`
in state `1`): constructs explicit optimal value `vStar = ![4/3, 8/3]` with vanishing Bellman
residual, establishes `IsPiecewiseC1At` regularity at `vStar`, and produces convergent SNMI, SNMII,
OPI (`w k = 2`), and non-stationary (`v₃ 0 ≠ vStar`) Q-quadratically convergent SNMIII trajectories
inside the local convergence ball. -/
theorem cvar_mdp_joint_nonvacuity_fin_two :
    let ζ : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let qUnif : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
      (by simp [ENNReal.mul_inv_cancel])
    let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s a ↦
      if s = 0 then (if a = 0 then qUnif else PMF.pure 0) else PMF.pure 0
    let g : Fin 2 → Fin 2 → ℝ := fun s a ↦
      if s = 0 then (if a = 0 then 0 else 1) else 2
    let avail : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let hAvail : ∀ s : Fin 2, (avail s).Nonempty := fun _ ↦ ⟨0, Finset.mem_univ 0⟩
    let hχ := isRiskTransitionMap_cvarRiskMap (S := Fin 2) (ζ := ζ) (by norm_num) (by norm_num)
    let vStar := optRiskValue (cvarRiskMap ζ) P g avail hχ (γ := γ) (by norm_num) (by norm_num)
      hAvail
    vStar = ![(4 / 3 : ℝ), 8 / 3] ∧
      riskBellmanResidual (cvarRiskMap ζ) P g avail γ hAvail vStar = 0 ∧
      Optimization.IsPiecewiseC1At (optRiskOp (cvarRiskMap ζ) P g avail γ hAvail) vStar ∧
      (∃ v₁ : ℕ → Fin 2 → ℝ, v₁ 0 = 0 ∧ IsSNMISeq (cvarRiskMap ζ) P g avail γ hAvail v₁ ∧
        Tendsto v₁ atTop (𝓝 vStar)) ∧
      (∃ v₂ : ℕ → Fin 2 → ℝ, v₂ 0 = 0 ∧ IsSNMIISeq (cvarRiskMap ζ) P g avail γ hAvail v₂ ∧
        Tendsto v₂ atTop (𝓝 vStar)) ∧
      (∃ vOpi : ℕ → Fin 2 → ℝ, vOpi 0 = 0 ∧
        IsRiskOPISeq (cvarRiskMap ζ) P g avail γ hAvail (fun _ ↦ 2) vOpi ∧
        Tendsto vOpi atTop (𝓝 vStar)) ∧
      (∃ ρ > 0, ∃ v₃ : ℕ → Fin 2 → ℝ, v₃ 0 ≠ vStar ∧ v₃ 0 ∈ Metric.ball vStar ρ ∧
        IsSNMIIISeq (cvarRiskMap ζ) P g avail γ hAvail v₃ ∧
        (∀ k : ℕ, ‖v₃ (k + 1) - vStar‖ ≤ 0 * ‖v₃ k - vStar‖ ^ 2) ∧
        Tendsto v₃ atTop (𝓝 vStar) ∧
        Optimization.ConvergesQSuperlinearlyTo v₃ vStar) := by
  classical
  intro ζ γ qUnif P g avail hAvail hχ vStar
  have hζ₀ : 0 < ζ := by norm_num [ζ]
  have hζ₁ : ζ ≤ 1 := by norm_num [ζ]
  have hFin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hcvar_unif : ∀ u : Fin 2 → ℝ, cvarRiskMap ζ u qUnif = max (u 0) (u 1) := fun u ↦ by
    have hq : ∀ s : Fin 2, (qUnif s).toReal / ζ = 1 := fun s ↦ by
      simp [qUnif, ENNReal.toReal_inv, ζ]
    rw [cvarRiskMap_eq_neg_boxMinCost hζ₀ hζ₁]
    have hcost : Optimization.boxMinCost Finset.univ (-u)
        (fun s ↦ (qUnif s).toReal / ζ) 1 = -max (u 0) (u 1) := by
      refine le_antisymm ?_ ?_
      · rw [Optimization.boxMinCost_le_iff Finset.univ_nonempty]
        intro j _
        rcases hFin2 j with rfl | rfl
        · simp only [Optimization.boxMinLine_def, mul_one, Pi.neg_apply, hq, Fin.sum_univ_two,
            sub_self, max_self, zero_add]
          rcases le_total (u 0) (u 1) with h01 | h10
          · rw [max_eq_right h01, max_eq_right (by linarith : 0 ≤ -u 0 - -u 1)]; linarith
          · rw [max_eq_left h10, max_eq_left (by linarith : -u 0 - -u 1 ≤ 0)]; linarith
        · simp only [Optimization.boxMinLine_def, mul_one, Pi.neg_apply, hq, Fin.sum_univ_two,
            sub_self, max_self, add_zero]
          rcases le_total (u 0) (u 1) with h01 | h10
          · rw [max_eq_right h01, max_eq_left (by linarith : -u 1 - -u 0 ≤ 0)]; linarith
          · rw [max_eq_left h10, max_eq_right (by linarith : 0 ≤ -u 1 - -u 0)]; linarith
      · rcases le_total (u 0) (u 1) with h01 | h10
        · refine le_trans ?_ (Optimization.boxMinLine_le_boxMinCost
            (Finset.mem_univ (1 : Fin 2)) (-u) _ 1)
          simp only [Optimization.boxMinLine_def, mul_one, Pi.neg_apply, hq, Fin.sum_univ_two,
            sub_self, max_self, add_zero]
          rw [max_eq_right h01, max_eq_left (by linarith), sub_zero]
        · refine le_trans ?_ (Optimization.boxMinLine_le_boxMinCost
            (Finset.mem_univ (0 : Fin 2)) (-u) _ 1)
          simp only [Optimization.boxMinLine_def, mul_one, Pi.neg_apply, hq, Fin.sum_univ_two,
            sub_self, max_self, zero_add]
          rw [max_eq_left h10, max_eq_left (by linarith), sub_zero]
    rw [hcost, neg_neg]
  have hcvar_pure : ∀ (s₀ : Fin 2) (u : Fin 2 → ℝ),
      cvarRiskMap ζ u (PMF.pure s₀) = u s₀ := fun s₀ u ↦ by
    have hp : (fun s' : Fin 2 ↦ (PMF.pure s₀ s').toReal) ∈ cvarDualSet ζ (PMF.pure s₀) :=
      pmf_mem_cvarDualSet hζ₀ hζ₁ (PMF.pure s₀)
    have hdot : u ⬝ᵥ (fun s' ↦ (PMF.pure s₀ s').toReal) = u s₀ := by
      rw [dotProduct, Fin.sum_univ_two]
      rcases hFin2 s₀ with rfl | rfl <;> simp [PMF.pure_apply]
    refine le_antisymm ?_
      ((cvarDualSet_attains_sup hζ₀ hζ₁ u (PMF.pure s₀)).2 ⟨_, hp, hdot⟩)
    have hru := cvarRiskMap_le_cvarRUObj hζ₀ hζ₁ u (PMF.pure s₀) (u s₀)
    have hru_eq : cvarRUObj ζ u (PMF.pure s₀) (u s₀) = u s₀ := by
      rw [cvarRUObj_apply, Fin.sum_univ_two]
      rcases hFin2 s₀ with rfl | rfl <;> simp [PMF.pure_apply]
    exact hru.trans_eq hru_eq
  have hvStar_eq : vStar = ![(4 / 3 : ℝ), 8 / 3] := by
    symm
    refine optRiskValue_unique (cvarRiskMap ζ) P g avail hχ (γ := γ) (by norm_num) (by norm_num)
      hAvail ?_
    ext s
    rcases hFin2 s with rfl | rfl
    · have h0 : riskActionVal (cvarRiskMap ζ) P g γ ![(4 / 3 : ℝ), 8 / 3] 0 0 = 4 / 3 := by
        rw [riskActionVal_def]
        dsimp [P, g, γ]
        rw [hcvar_unif]
        norm_num
      have h1 : riskActionVal (cvarRiskMap ζ) P g γ ![(4 / 3 : ℝ), 8 / 3] 0 1 = 5 / 3 := by
        rw [riskActionVal_def]
        dsimp [P, g, γ]
        rw [hcvar_pure]
        norm_num
      rw [optRiskOp_apply]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq h0) ?_
      refine Finset.le_inf' (hAvail 0) _ fun a _ ↦ ?_
      rcases hFin2 a with rfl | rfl
      · exact h0.ge
      · exact h1.ge.trans' (by norm_num)
    · have ha : ∀ a : Fin 2,
          riskActionVal (cvarRiskMap ζ) P g γ ![(4 / 3 : ℝ), 8 / 3] 1 a = 8 / 3 := fun a ↦ by
        have hP1 : P 1 a = PMF.pure 0 := ite_eq_right (fun h ↦ absurd h (by decide))
        have hg1 : g 1 a = 2 := ite_eq_right (fun h ↦ absurd h (by decide))
        rw [riskActionVal_def, hP1, hg1, hcvar_pure]
        dsimp [γ]
        ring
      rw [optRiskOp_apply]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (ha 0)) ?_
      refine Finset.le_inf' (hAvail 1) _ fun a _ ↦ (ha a).ge
  have hres0 : riskBellmanResidual (cvarRiskMap ζ) P g avail γ hAvail vStar = 0 :=
    riskBellmanResidual_optRiskValue (cvarRiskMap ζ) P g avail hχ (by norm_num) (by norm_num) hAvail
  have hpc1 : Optimization.IsPiecewiseC1At (optRiskOp (cvarRiskMap ζ) P g avail γ hAvail) vStar :=
    isPiecewiseC1At_optRiskOp_cvar hζ₀ hζ₁ P g avail γ hAvail vStar
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_isSNMISeq hχ P g avail (γ := γ) (by norm_num) (by norm_num)
    hAvail 0
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_isSNMIISeq hχ P g avail (γ := γ) (by norm_num) (by norm_num)
    hAvail 0
  obtain ⟨vOpi, hvOpi0, hvOpi⟩ := exists_isRiskOPISeq (cvarRiskMap ζ) P g avail γ hAvail
    (fun _ ↦ 2) 0
  obtain ⟨ρ, hρ, hsnm3⟩ := snm3_cvar_local_quadratic (ζ := ζ) hζ₀ hζ₁
    P g avail (γ := γ) (by norm_num) (by norm_num) hAvail
  let v0_snm3 : Fin 2 → ℝ := vStar + fun i ↦ if i = 0 then ρ / 2 else 0
  have hv0_ne : v0_snm3 ≠ vStar := fun h ↦ by
    have h0 := congrFun h 0
    simp only [v0_snm3, Pi.add_apply, ↓reduceIte] at h0
    linarith
  have hv0_ball : v0_snm3 ∈ Metric.ball vStar ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : v0_snm3 - vStar = fun i ↦ if i = 0 then ρ / 2 else 0 :=
      add_sub_cancel_left vStar _
    have hdiff : ‖v0_snm3 - vStar‖ ≤ ρ / 2 := by
      rw [hsub]
      refine (pi_norm_le_iff_of_nonneg (half_pos hρ).le).2 fun i ↦ ?_
      fin_cases i
      · simp [abs_of_pos hρ]
      · simp [(half_pos hρ).le]
    linarith
  obtain ⟨v₃, hv₃0, hv₃⟩ := exists_isSNMIIISeq hχ P g avail (γ := γ) (by norm_num) (by norm_num)
    hAvail v0_snm3
  have hv₃_ne : v₃ 0 ≠ vStar := by rwa [hv₃0]
  have hv₃_ball : v₃ 0 ∈ Metric.ball vStar ρ := by rwa [hv₃0]
  obtain ⟨_, h₃quad, h₃lim, h₃sup⟩ := hsnm3 v₃ hv₃ hv₃_ball
  exact ⟨hvStar_eq, hres0, hpc1,
    ⟨v₁, hv₁0, hv₁, (snm1_convergence hχ (by norm_num) (by norm_num) hv₁).2.2⟩,
    ⟨v₂, hv₂0, hv₂, (snm2_convergence hχ (by norm_num) (by norm_num) hv₂).2.2.2.2.2⟩,
    ⟨vOpi, hvOpi0, hvOpi, riskOPI_convergence hχ (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
      hvOpi⟩,
    ⟨ρ, hρ, v₃, hv₃_ne, hv₃_ball, hv₃, h₃quad, h₃lim, h₃sup⟩⟩

end CVaRWitness

end Papers.arxiv_2501_13612
