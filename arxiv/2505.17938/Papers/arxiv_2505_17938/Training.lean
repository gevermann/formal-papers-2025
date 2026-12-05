module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyou Li, Haijun Zou, Jiayuan Wu, Zaiwen
   Wen, "LMask: Learn to Solve Constrained Routing Problems with Lazy Masking",
   arXiv:2505.17938, https://arxiv.org/abs/2505.17938. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_17938.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `ℓ₁` Penalty Formulation, Refinement Intensity Embedding Features, and Policy Gradient

This module formalizes the training objective, refinement intensity embedding (RIE) features, and
policy gradient estimator of Li, Zou, Wu, and Wen, *LMask: Learn to Solve Constrained Routing
Problems with Lazy Masking* (`arXiv:2505.17938`):

1. **`ℓ₁` penalty function** (`eq:l1-penalty`): total inequality violation
   `RoutingProblem.ineqViolation`, penalized route cost `RoutingProblem.l1Penalty`, exact
   feasibility characterization on inequality constraints, and coincidence of
   `RoutingProblem.penalizedEntropyLoss` with `RoutingProblem.entropyRegLoss` on policies
   supported in `RoutingProblem.feasibleSet`.
2. **Refinement intensity embedding (RIE) features**: local capped one-hot refinement count feature
   `rieLocalFeature`, global backtracking-budget indicator `rieGlobalFeature`, concatenated feature
   vector `rieFeature` in `Fin (N + 2) → ℝ`, normalization sums, exact equality characterizations,
   and strict separation between forward construction (`c = 0`) and backtracked refinement steps
   (`0 < c < N`).
3. **Policy gradient with baseline**: advantage function `advantage`, score-function normalization
   identity `sum_fderiv_eq_zero_of_sum_eq_one`, exact Fréchet derivative of the entropy-regularized
   objective `hasFDerivAt_entropyRegObjective`, specialization `hasFDerivAt_penalizedEntropyLoss`,
   Monte Carlo policy gradient estimator `mcPolicyGrad` with unbiasedness under i.i.d. sampling,
   and shared sample-mean baseline `sharedBaseline` with zero-sum centering and least-squares
   optimality.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17938.RoutingProblem.ineqViolation`, `l1Penalty`, `penalizedEntropyLoss`
- `Papers.arxiv_2505_17938.RoutingProblem.l1Penalty_eq_obj_iff`
- `Papers.arxiv_2505_17938.RoutingProblem.penalizedEntropyLoss_eq_entropyRegLoss_of_support`
- `Papers.arxiv_2505_17938.rieLocalFeature`, `rieGlobalFeature`, `rieFeature`
- `Papers.arxiv_2505_17938.rieFeature_ne_of_local_lt`
- `Papers.arxiv_2505_17938.advantage`, `sum_fderiv_eq_zero_of_sum_eq_one_on`
- `Papers.arxiv_2505_17938.hasFDerivAt_entropyRegObjective_on`, `hasFDerivAt_entropyRegObjective`
- `Papers.arxiv_2505_17938.RoutingProblem.hasFDerivAt_penalizedEntropyLoss`
- `Papers.arxiv_2505_17938.sharedBaseline`, `sum_sample_sub_sharedBaseline_eq_zero`
- `Papers.arxiv_2505_17938.mcPolicyGrad`, `expectation_mcPolicyGrad_eq`

## Source correspondence

- `camera_ready.tex`: Section 3.3, Section 3.4, Appendix B.1,
  Appendix B.2 (`eq:l1-penalty`), and Appendix C.3.
-/

public section

open Finset ProbabilityTheory

namespace Papers.arxiv_2505_17938

section L1Penalty

variable {n T J K : ℕ}

/-- Total inequality constraint violation `∑_{j=1}^J max(c_j(π; P), 0)` of a route `π`. -/
noncomputable def RoutingProblem.ineqViolation (P : RoutingProblem n T J K)
    (π : Fin T → Fin (n + 1)) : ℝ :=
  ∑ j : Fin J, max (P.ineq π j) 0

lemma RoutingProblem.ineqViolation_def (P : RoutingProblem n T J K)
    (π : Fin T → Fin (n + 1)) :
    P.ineqViolation π = ∑ j : Fin J, max (P.ineq π j) 0 := by rfl

/-- The total inequality constraint violation is always nonnegative. -/
theorem RoutingProblem.ineqViolation_nonneg (P : RoutingProblem n T J K)
    (π : Fin T → Fin (n + 1)) :
    0 ≤ P.ineqViolation π :=
  Finset.sum_nonneg fun j _ ↦ le_max_right (P.ineq π j) 0

/-- The total inequality violation vanishes iff every inequality constraint `c_j(π; P) ≤ 0`
holds. -/
theorem RoutingProblem.ineqViolation_eq_zero_iff (P : RoutingProblem n T J K)
    (π : Fin T → Fin (n + 1)) :
    P.ineqViolation π = 0 ↔ ∀ j : Fin J, P.ineq π j ≤ 0 := by
  rw [RoutingProblem.ineqViolation_def,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ le_max_right (P.ineq π j) 0]
  simp

/-- Every feasible route has zero inequality constraint violation. -/
theorem RoutingProblem.ineqViolation_of_mem_feasibleSet (P : RoutingProblem n T J K)
    {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.feasibleSet) :
    P.ineqViolation π = 0 :=
  (P.ineqViolation_eq_zero_iff π).mpr ((P.mem_feasibleSet_iff π).mp hπ).1

/-- The `ℓ₁` penalty function `Ψ_ρ(π; P) = f(π; P) + ρ ∑_{j=1}^J max(c_j(π; P), 0)`. -/
noncomputable def RoutingProblem.l1Penalty (P : RoutingProblem n T J K) (ρ : ℝ)
    (π : Fin T → Fin (n + 1)) : ℝ :=
  P.obj π + ρ * P.ineqViolation π

lemma RoutingProblem.l1Penalty_def (P : RoutingProblem n T J K) (ρ : ℝ)
    (π : Fin T → Fin (n + 1)) :
    P.l1Penalty ρ π = P.obj π + ρ * P.ineqViolation π := by rfl

/-- For any nonnegative penalty weight `ρ ≥ 0`, the `ℓ₁` penalty dominates the raw objective. -/
theorem RoutingProblem.obj_le_l1Penalty (P : RoutingProblem n T J K) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (π : Fin T → Fin (n + 1)) :
    P.obj π ≤ P.l1Penalty ρ π := by
  rw [RoutingProblem.l1Penalty_def]
  linarith [mul_nonneg hρ (P.ineqViolation_nonneg π)]

/-- The `ℓ₁` penalty is monotone nondecreasing in the penalty parameter `ρ`. -/
theorem RoutingProblem.l1Penalty_mono (P : RoutingProblem n T J K) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (π : Fin T → Fin (n + 1)) :
    P.l1Penalty ρ₁ π ≤ P.l1Penalty ρ₂ π := by
  rw [RoutingProblem.l1Penalty_def, RoutingProblem.l1Penalty_def]
  linarith [mul_le_mul_of_nonneg_right hρ (P.ineqViolation_nonneg π)]

/-- For strictly positive `ρ > 0`, the `ℓ₁` penalty equals the raw objective iff all inequality
constraints are satisfied. -/
theorem RoutingProblem.l1Penalty_eq_obj_iff (P : RoutingProblem n T J K) {ρ : ℝ} (hρ : 0 < ρ)
    (π : Fin T → Fin (n + 1)) :
    P.l1Penalty ρ π = P.obj π ↔ ∀ j : Fin J, P.ineq π j ≤ 0 := by
  rw [RoutingProblem.l1Penalty_def, add_eq_left, mul_eq_zero]
  simp [hρ.ne', P.ineqViolation_eq_zero_iff π]

/-- On every feasible route, the `ℓ₁` penalty coincides with the original objective `f(π; P)`. -/
theorem RoutingProblem.l1Penalty_eq_obj_of_mem_feasibleSet (P : RoutingProblem n T J K) (ρ : ℝ)
    {π : Fin T → Fin (n + 1)} (hπ : π ∈ P.feasibleSet) :
    P.l1Penalty ρ π = P.obj π := by
  rw [RoutingProblem.l1Penalty_def, P.ineqViolation_of_mem_feasibleSet hπ, mul_zero, add_zero]

/-- The entropy-regularized training objective with `ℓ₁` penalty,
`E_{π ~ p}[Ψ_ρ(π; P) + λ log p(π)]`. -/
noncomputable def RoutingProblem.penalizedEntropyLoss (P : RoutingProblem n T J K)
    (ρ lam : ℝ) (p : (Fin T → Fin (n + 1)) → ℝ) : ℝ :=
  ∑ π, p π * (P.l1Penalty ρ π + lam * Real.log (p π))

lemma RoutingProblem.penalizedEntropyLoss_def (P : RoutingProblem n T J K)
    (ρ lam : ℝ) (p : (Fin T → Fin (n + 1)) → ℝ) :
    P.penalizedEntropyLoss ρ lam p =
      ∑ π, p π * (P.l1Penalty ρ π + lam * Real.log (p π)) := by rfl

/-- Decomposition of the penalized training loss into the unpenalized entropy-regularized loss plus
`ρ` times the expected inequality constraint violation. -/
theorem RoutingProblem.penalizedEntropyLoss_eq_entropyRegLoss_add (P : RoutingProblem n T J K)
    (ρ lam : ℝ) (p : (Fin T → Fin (n + 1)) → ℝ) :
    P.penalizedEntropyLoss ρ lam p =
      P.entropyRegLoss lam p + ρ * ∑ π, p π * P.ineqViolation π := by
  rw [RoutingProblem.penalizedEntropyLoss_def, RoutingProblem.entropyRegLoss_def]
  have hterm : ∀ π, p π * (P.l1Penalty ρ π + lam * Real.log (p π)) =
      (p π * P.obj π + lam * (p π * Real.log (p π))) + ρ * (p π * P.ineqViolation π) := by
    intro π
    rw [RoutingProblem.l1Penalty_def]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- For a nonnegative policy weight vector `p` and `ρ ≥ 0`, the penalized training objective is at
least the unpenalized entropy-regularized loss. -/
theorem RoutingProblem.entropyRegLoss_le_penalizedEntropyLoss (P : RoutingProblem n T J K)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (lam : ℝ) {p : (Fin T → Fin (n + 1)) → ℝ}
    (hp : ∀ π, 0 ≤ p π) :
    P.entropyRegLoss lam p ≤ P.penalizedEntropyLoss ρ lam p := by
  rw [P.penalizedEntropyLoss_eq_entropyRegLoss_add ρ lam p]
  have hnn : 0 ≤ ∑ π, p π * P.ineqViolation π :=
    Finset.sum_nonneg fun π _ ↦ mul_nonneg (hp π) (P.ineqViolation_nonneg π)
  linarith [mul_nonneg hρ hnn]

/-- When a policy `p` is supported on `P.feasibleSet`, the penalized training objective coincides
with `P.entropyRegLoss lam p`. -/
theorem RoutingProblem.penalizedEntropyLoss_eq_entropyRegLoss_of_support
    (P : RoutingProblem n T J K) (ρ lam : ℝ) {p : (Fin T → Fin (n + 1)) → ℝ}
    (hsupp : ∀ π, p π ≠ 0 → π ∈ P.feasibleSet) :
    P.penalizedEntropyLoss ρ lam p = P.entropyRegLoss lam p := by
  rw [P.penalizedEntropyLoss_eq_entropyRegLoss_add ρ lam p]
  have hzero : ∑ π, p π * P.ineqViolation π = 0 := by
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    by_cases hp0 : p π = 0
    · simp [hp0]
    · rw [P.ineqViolation_of_mem_feasibleSet (hsupp π hp0), mul_zero]
  rw [hzero, mul_zero, add_zero]

end L1Penalty

section RIEFeatures

/-- Local refinement intensity feature `φ_t ∈ {0, 1}^N`, a capped one-hot vector whose active
coordinate is the 0-based index `min c (N - 1)` (corresponding to 1-based `min(c + 1, N)`). -/
def rieLocalFeature (N c : ℕ) (hN : 0 < N) : Fin N → ℝ :=
  fun i ↦ if i = ⟨min c (N - 1), by omega⟩ then 1 else 0

@[simp]
lemma rieLocalFeature_apply (N c : ℕ) (hN : 0 < N) (i : Fin N) :
    rieLocalFeature N c hN i = if i.1 = min c (N - 1) then 1 else 0 := by
  simp [rieLocalFeature, Fin.ext_iff]

/-- Every coordinate of `rieLocalFeature` is `0` or `1`. -/
theorem rieLocalFeature_eq_zero_or_one (N c : ℕ) (hN : 0 < N) (i : Fin N) :
    rieLocalFeature N c hN i = 0 ∨ rieLocalFeature N c hN i = 1 := by
  rw [rieLocalFeature_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The local refinement intensity feature is a one-hot vector summing to `1`. -/
theorem sum_rieLocalFeature (N c : ℕ) (hN : 0 < N) :
    ∑ i : Fin N, rieLocalFeature N c hN i = 1 := by
  unfold rieLocalFeature
  simp

/-- Two local RIE features agree iff their capped refinement counts `min c (N - 1)` coincide. -/
theorem rieLocalFeature_eq_iff (N c₁ c₂ : ℕ) (hN : 0 < N) :
    rieLocalFeature N c₁ hN = rieLocalFeature N c₂ hN ↔ min c₁ (N - 1) = min c₂ (N - 1) := by
  constructor
  · intro h
    have hval := congrFun h ⟨min c₁ (N - 1), by omega⟩
    simp only [rieLocalFeature_apply, ↓reduceIte] at hval
    by_contra hne
    simp [hne] at hval
  · intro h
    funext i
    simp [rieLocalFeature_apply, h]

/-- Global backtracking budget status feature `ξ_t ∈ {0, 1}²`, equal to `[1, 0]` when `u < R` and
`[0, 1]` when `u ≥ R`. -/
def rieGlobalFeature (R u : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if u < R then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)

@[simp]
lemma rieGlobalFeature_apply (R u : ℕ) (i : Fin 2) :
    rieGlobalFeature R u i =
      if u < R then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0) := by rfl

/-- Every coordinate of `rieGlobalFeature` is `0` or `1`. -/
theorem rieGlobalFeature_eq_zero_or_one (R u : ℕ) (i : Fin 2) :
    rieGlobalFeature R u i = 0 ∨ rieGlobalFeature R u i = 1 := by
  rw [rieGlobalFeature_apply]
  split_ifs <;> simp

/-- The global refinement status feature is a one-hot vector summing to `1`. -/
theorem sum_rieGlobalFeature (R u : ℕ) :
    ∑ i : Fin 2, rieGlobalFeature R u i = 1 := by
  rw [Fin.sum_univ_two]
  by_cases h : u < R <;> simp [rieGlobalFeature_apply, h]

/-- Two global RIE features agree iff they have the same budget-exhaustion status `u < R`. -/
theorem rieGlobalFeature_eq_iff (R u₁ u₂ : ℕ) :
    rieGlobalFeature R u₁ = rieGlobalFeature R u₂ ↔ (u₁ < R ↔ u₂ < R) := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [rieGlobalFeature_apply, ↓reduceIte, Fin.zero_ne_one] at h0
    by_cases h1 : u₁ < R <;> by_cases h2 : u₂ < R <;> simp [h1, h2] at h0 ⊢
  · intro h
    funext i
    simp [rieGlobalFeature_apply, h]

/-- Combined refinement intensity feature vector `ζ_t = [φ_t, ξ_t] ∈ ℝ^{N + 2}` obtained by
concatenating the local and global RIE features. -/
def rieFeature (N R c u : ℕ) (hN : 0 < N) : Fin (N + 2) → ℝ :=
  Fin.append (rieLocalFeature N c hN) (rieGlobalFeature R u)

lemma rieFeature_def (N R c u : ℕ) (hN : 0 < N) :
    rieFeature N R c u hN = Fin.append (rieLocalFeature N c hN) (rieGlobalFeature R u) := by rfl

@[simp]
lemma rieFeature_castAdd (N R c u : ℕ) (hN : 0 < N) (i : Fin N) :
    rieFeature N R c u hN (Fin.castAdd 2 i) = rieLocalFeature N c hN i := by
  exact Fin.append_left (rieLocalFeature N c hN) (rieGlobalFeature R u) i

@[simp]
lemma rieFeature_natAdd (N R c u : ℕ) (hN : 0 < N) (j : Fin 2) :
    rieFeature N R c u hN (Fin.natAdd N j) = rieGlobalFeature R u j := by
  exact Fin.append_right (rieLocalFeature N c hN) (rieGlobalFeature R u) j

/-- The concatenated refinement intensity feature `ζ_t ∈ {0, 1}^{N + 2}` sums to `2`. -/
theorem sum_rieFeature (N R c u : ℕ) (hN : 0 < N) :
    ∑ i : Fin (N + 2), rieFeature N R c u hN i = 2 := by
  rw [Fin.sum_univ_add]
  simp only [rieFeature_castAdd, rieFeature_natAdd, sum_rieLocalFeature, sum_rieGlobalFeature]
  norm_num

/-- Exact equality characterization for the concatenated RIE feature vector. -/
theorem rieFeature_eq_iff (N R c₁ c₂ u₁ u₂ : ℕ) (hN : 0 < N) :
    rieFeature N R c₁ u₁ hN = rieFeature N R c₂ u₂ hN ↔
      min c₁ (N - 1) = min c₂ (N - 1) ∧ (u₁ < R ↔ u₂ < R) := by
  constructor
  · intro h
    have hloc : rieLocalFeature N c₁ hN = rieLocalFeature N c₂ hN := by
      funext i
      have hi := congrFun h (Fin.castAdd 2 i)
      simpa [rieFeature_castAdd] using hi
    have hglob : rieGlobalFeature R u₁ = rieGlobalFeature R u₂ := by
      funext j
      have hj := congrFun h (Fin.natAdd N j)
      simpa [rieFeature_natAdd] using hj
    exact ⟨(rieLocalFeature_eq_iff N c₁ c₂ hN).mp hloc,
      (rieGlobalFeature_eq_iff R u₁ u₂).mp hglob⟩
  · rintro ⟨hc, hu⟩
    rw [rieFeature_def, rieFeature_def,
      (rieLocalFeature_eq_iff N c₁ c₂ hN).mpr hc,
      (rieGlobalFeature_eq_iff R u₁ u₂).mpr hu]

/-- Distinct uncapped local refinement counts `c₁ ≠ c₂` below `N` produce distinct RIE feature
vectors regardless of global budget counts `u₁, u₂`. -/
theorem rieFeature_ne_of_local_lt {N R c₁ c₂ u₁ u₂ : ℕ} (hN : 0 < N)
    (hc₁ : c₁ < N) (hc₂ : c₂ < N) (hne : c₁ ≠ c₂) :
    rieFeature N R c₁ u₁ hN ≠ rieFeature N R c₂ u₂ hN := by
  intro h
  have hmin := ((rieFeature_eq_iff N R c₁ c₂ u₁ u₂ hN).mp h).1
  have h1 : min c₁ (N - 1) = c₁ := Nat.min_eq_left (by omega)
  have h2 : min c₂ (N - 1) = c₂ := Nat.min_eq_left (by omega)
  exact hne (h1.symm.trans (hmin.trans h2))

/-- For `N > 1`, RIE strictly distinguishes forward construction (`c = 0`) from any backtracked
state with `0 < c < N`, resolving the representation ambiguity under backtracking. -/
theorem rieFeature_forward_ne_backtracked {N R c u₁ u₂ : ℕ} (hN : 1 < N)
    (hc0 : 0 < c) (hcN : c < N) :
    rieFeature N R 0 u₁ (by omega) ≠ rieFeature N R c u₂ (by omega) :=
  rieFeature_ne_of_local_lt (by omega) (by omega) hcN hc0.ne

/-- States strictly within the backtracking budget (`u₁ < R`) are strictly separated by RIE from
budget-exhausted states (`R ≤ u₂`). -/
theorem rieFeature_ne_of_global_budget {N R c₁ c₂ u₁ u₂ : ℕ} (hN : 0 < N)
    (hu₁ : u₁ < R) (hu₂ : R ≤ u₂) :
    rieFeature N R c₁ u₁ hN ≠ rieFeature N R c₂ u₂ hN := by
  intro h
  have hiff := ((rieFeature_eq_iff N R c₁ c₂ u₁ u₂ hN).mp h).2
  exact absurd (hiff.mp hu₁) (not_lt.mpr hu₂)

end RIEFeatures

section PolicyGradient

/-- Advantage function `A(x) = Ψ(x) - b + λ log p(x)` with `θ`-independent baseline `b`. -/
noncomputable def advantage {X : Type*} (Ψ : X → ℝ) (lam b : ℝ) (p : X → ℝ) (x : X) : ℝ :=
  Ψ x - b + lam * Real.log (p x)

lemma advantage_def {X : Type*} (Ψ : X → ℝ) (lam b : ℝ) (p : X → ℝ) (x : X) :
    advantage Ψ lam b p x = Ψ x - b + lam * Real.log (p x) := by rfl

/-- Fixed-support normalization zero-expectation identity: if `∑ x ∈ S, p θ x = 1` for all `θ` and
each `p · x` (`x ∈ S`) has Fréchet derivative `p' x` at `θ₀`, then `∑ x ∈ S, p' x = 0`. -/
theorem sum_fderiv_eq_zero_of_sum_eq_one_on {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset X) {p : E → X → ℝ} {p' : X → (E →L[ℝ] ℝ)} {θ₀ : E}
    (hsum : ∀ θ, ∑ x ∈ S, p θ x = 1)
    (hp' : ∀ x ∈ S, HasFDerivAt (fun θ ↦ p θ x) (p' x) θ₀) :
    ∑ x ∈ S, p' x = 0 := by
  have h1 : HasFDerivAt (fun θ ↦ ∑ x ∈ S, p θ x) (∑ x ∈ S, p' x) θ₀ :=
    HasFDerivAt.fun_sum fun x hx ↦ hp' x hx
  have h2 : HasFDerivAt (fun θ ↦ ∑ x ∈ S, p θ x) (0 : E →L[ℝ] ℝ) θ₀ := by
    have heq : (fun θ ↦ ∑ x ∈ S, p θ x) = fun _ ↦ (1 : ℝ) := funext hsum
    rw [heq]
    exact hasFDerivAt_const (1 : ℝ) θ₀
  exact h1.unique h2

/-- Normalization zero-expectation identity: if `∑ x, p θ x = 1` for all `θ` and each `p · x`
has Fréchet derivative `p' x` at `θ₀`, then `∑ x, p' x = 0`. -/
theorem sum_fderiv_eq_zero_of_sum_eq_one {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype X] {p : E → X → ℝ} {p' : X → (E →L[ℝ] ℝ)} {θ₀ : E}
    (hsum : ∀ θ, ∑ x : X, p θ x = 1)
    (hp' : ∀ x : X, HasFDerivAt (fun θ ↦ p θ x) (p' x) θ₀) :
    ∑ x : X, p' x = 0 :=
  sum_fderiv_eq_zero_of_sum_eq_one_on Finset.univ hsum fun x _ ↦ hp' x

/-- Score-function Fréchet derivative: if `p · x` is differentiable at `θ₀` with derivative `p' x`
and `p θ₀ x ≠ 0`, then `log (p · x)` has Fréchet derivative `(p θ₀ x)⁻¹ • p' x` at `θ₀`. -/
theorem hasFDerivAt_log_policy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {θ₀ : E}
    (hf : HasFDerivAt f f' θ₀) (hf0 : f θ₀ ≠ 0) :
    HasFDerivAt (fun θ ↦ Real.log (f θ)) ((f θ₀)⁻¹ • f') θ₀ :=
  hf.log hf0

/-- Exact policy gradient identity with baseline on a fixed finite support `S`: for a policy family
`p θ` supported on `S` (`∑ x ∈ S, p θ x = 1` and `p θ x = 0` for `x ∉ S`) that is strictly positive
and differentiable on `S` at `θ₀`, the Fréchet derivative of
`θ ↦ ∑ x, p θ x * (Ψ x + lam * log (p θ x))` at `θ₀` is
`∑ x ∈ S, (p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x)`. -/
theorem hasFDerivAt_entropyRegObjective_on {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype X] (S : Finset X) (Ψ : X → ℝ) (lam b : ℝ)
    {p : E → X → ℝ} {p' : X → (E →L[ℝ] ℝ)} {θ₀ : E}
    (hsum : ∀ θ, ∑ x ∈ S, p θ x = 1)
    (hsupp : ∀ θ, ∀ x ∉ S, p θ x = 0)
    (hpos : ∀ x ∈ S, 0 < p θ₀ x)
    (hp' : ∀ x ∈ S, HasFDerivAt (fun θ ↦ p θ x) (p' x) θ₀) :
    HasFDerivAt
      (fun θ ↦ ∑ x : X, p θ x * (Ψ x + lam * Real.log (p θ x)))
      (∑ x ∈ S, (p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x)) θ₀ := by
  have hsum_eq : (fun θ ↦ ∑ x : X, p θ x * (Ψ x + lam * Real.log (p θ x))) =
      fun θ ↦ ∑ x ∈ S, p θ x * (Ψ x + lam * Real.log (p θ x)) := by
    funext θ
    exact (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by simp [hsupp θ x hx]).symm
  rw [hsum_eq]
  have hsum_zero : ∑ x ∈ S, p' x = 0 := sum_fderiv_eq_zero_of_sum_eq_one_on S hsum hp'
  have hterm : ∀ x ∈ S, HasFDerivAt
      (fun θ ↦ p θ x * (Ψ x + lam * Real.log (p θ x)))
      (p θ₀ x • (lam • ((p θ₀ x)⁻¹ • p' x)) + (Ψ x + lam * Real.log (p θ₀ x)) • p' x) θ₀ := by
    intro x hx
    have hlog : HasFDerivAt (fun θ ↦ Real.log (p θ x)) ((p θ₀ x)⁻¹ • p' x) θ₀ :=
      hasFDerivAt_log_policy (hp' x hx) (hpos x hx).ne'
    have hinner : HasFDerivAt (fun θ ↦ Ψ x + lam * Real.log (p θ x))
        (lam • ((p θ₀ x)⁻¹ • p' x)) θ₀ :=
      (hlog.const_mul lam).const_add (Ψ x)
    exact (hp' x hx).mul hinner
  have hsum_deriv : HasFDerivAt
      (fun θ ↦ ∑ x ∈ S, p θ x * (Ψ x + lam * Real.log (p θ x)))
      (∑ x ∈ S, (p θ₀ x • (lam • ((p θ₀ x)⁻¹ • p' x)) +
        (Ψ x + lam * Real.log (p θ₀ x)) • p' x)) θ₀ :=
    HasFDerivAt.fun_sum fun x hx ↦ hterm x hx
  have hderiv_eq :
      (∑ x ∈ S, (p θ₀ x • (lam • ((p θ₀ x)⁻¹ • p' x)) +
        (Ψ x + lam * Real.log (p θ₀ x)) • p' x)) =
      ∑ x ∈ S, (p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x) := by
    have hcongr : ∀ x ∈ S,
        p θ₀ x • (lam • ((p θ₀ x)⁻¹ • p' x)) + (Ψ x + lam * Real.log (p θ₀ x)) • p' x =
          ((p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x) + b • p' x) +
            lam • p' x := by
      intro x hx
      have hne : p θ₀ x ≠ 0 := (hpos x hx).ne'
      have h1 : p θ₀ x • (lam • ((p θ₀ x)⁻¹ • p' x)) = lam • p' x := by
        rw [smul_smul, smul_smul]
        have hmul : p θ₀ x * lam * (p θ₀ x)⁻¹ = lam := by field_simp [hne]
        rw [hmul]
      have h2 : (p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x) + b • p' x =
          (Ψ x + lam * Real.log (p θ₀ x)) • p' x := by
        rw [smul_smul, advantage_def, ← add_smul]
        have hmul : p θ₀ x * (Ψ x - b + lam * Real.log (p θ₀ x)) * (p θ₀ x)⁻¹ + b =
            Ψ x + lam * Real.log (p θ₀ x) := by
          field_simp [hne]
          ring
        rw [hmul]
      rw [h1, h2, add_comm]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← Finset.smul_sum]
    simp [hsum_zero]
  rwa [hderiv_eq] at hsum_deriv

/-- Exact policy gradient identity with baseline: for a normalized differentiable policy family
`p θ` strictly positive at `θ₀`, any cost `Ψ`, entropy coefficient `lam`, and `θ`-independent
baseline `b`, the Fréchet derivative of `θ ↦ ∑ x, p θ x * (Ψ x + lam * log (p θ x))` at `θ₀` is
`∑ x, (p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x)`. -/
theorem hasFDerivAt_entropyRegObjective {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype X] (Ψ : X → ℝ) (lam b : ℝ) {p : E → X → ℝ} {p' : X → (E →L[ℝ] ℝ)} {θ₀ : E}
    (hsum : ∀ θ, ∑ x : X, p θ x = 1)
    (hpos : ∀ x : X, 0 < p θ₀ x)
    (hp' : ∀ x : X, HasFDerivAt (fun θ ↦ p θ x) (p' x) θ₀) :
    HasFDerivAt
      (fun θ ↦ ∑ x : X, p θ x * (Ψ x + lam * Real.log (p θ x)))
      (∑ x : X, (p θ₀ x * advantage Ψ lam b (p θ₀) x) • ((p θ₀ x)⁻¹ • p' x)) θ₀ :=
  hasFDerivAt_entropyRegObjective_on Finset.univ Ψ lam b hsum
    (fun _ _ hx ↦ absurd (Finset.mem_univ _) hx) (fun x _ ↦ hpos x) (fun x _ ↦ hp' x)

/-- Exact policy gradient identity specialized to `RoutingProblem.penalizedEntropyLoss` for a
routing policy family supported on a finite route set `S` (such as depot-starting permutations or
`P.feasibleSet`). -/
theorem RoutingProblem.hasFDerivAt_penalizedEntropyLoss {n T J K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : RoutingProblem n T J K) (S : Finset (Fin T → Fin (n + 1))) (ρ lam b : ℝ)
    {p : E → (Fin T → Fin (n + 1)) → ℝ}
    {p' : (Fin T → Fin (n + 1)) → (E →L[ℝ] ℝ)} {θ₀ : E}
    (hsum : ∀ θ, ∑ π ∈ S, p θ π = 1)
    (hsupp : ∀ θ, ∀ π ∉ S, p θ π = 0)
    (hpos : ∀ π ∈ S, 0 < p θ₀ π)
    (hp' : ∀ π ∈ S, HasFDerivAt (fun θ ↦ p θ π) (p' π) θ₀) :
    HasFDerivAt
      (fun θ ↦ P.penalizedEntropyLoss ρ lam (p θ))
      (∑ π ∈ S, (p θ₀ π * advantage (P.l1Penalty ρ) lam b (p θ₀) π) •
        ((p θ₀ π)⁻¹ • p' π)) θ₀ := by
  simp_rw [RoutingProblem.penalizedEntropyLoss_def]
  exact hasFDerivAt_entropyRegObjective_on S (P.l1Penalty ρ) lam b hsum hsupp hpos hp'

/-- Monte Carlo policy gradient estimator
`ĝ = (1 / N) ∑_{j=1}^N A(π^j) • score(π^j)` averaged over `N` sampled routes. -/
noncomputable def mcPolicyGrad {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Ψ : X → ℝ) (lam b : ℝ) (p₀ : X → ℝ) (score : X → (E →L[ℝ] ℝ)) (πs : Fin N → X) :
    E →L[ℝ] ℝ :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, advantage Ψ lam b p₀ (πs j) • score (πs j)

lemma mcPolicyGrad_def {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (Ψ : X → ℝ) (lam b : ℝ) (p₀ : X → ℝ) (score : X → (E →L[ℝ] ℝ)) (πs : Fin N → X) :
    mcPolicyGrad Ψ lam b p₀ score πs =
      (N : ℝ)⁻¹ • ∑ j : Fin N, advantage Ψ lam b p₀ (πs j) • score (πs j) := by rfl

/-- Unbiasedness of the Monte Carlo policy gradient estimator under `N` i.i.d. draws from a valid
probability distribution `p₀`. -/
theorem expectation_mcPolicyGrad_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype X] {N : ℕ} (hN : 0 < N) (Ψ : X → ℝ) (lam b : ℝ)
    {p₀ : X → ℝ} (hp₀ : IsProbDist p₀) (score : X → (E →L[ℝ] ℝ)) :
    ∑ πs : Fin N → X, (∏ j : Fin N, p₀ (πs j)) • mcPolicyGrad Ψ lam b p₀ score πs =
      ∑ x : X, (p₀ x * advantage Ψ lam b p₀ x) • score x := by
  classical
  simp_rw [mcPolicyGrad_def, smul_comm _ (N : ℝ)⁻¹]
  rw [← Finset.smul_sum]
  have hpush : ∀ πs : Fin N → X,
      (∏ j : Fin N, p₀ (πs j)) •
        ∑ k : Fin N, advantage Ψ lam b p₀ (πs k) • score (πs k) =
      ∑ k : Fin N,
        (∏ j : Fin N, p₀ (πs j)) • (advantage Ψ lam b p₀ (πs k) • score (πs k)) :=
    fun _ ↦ Finset.smul_sum
  simp_rw [hpush]
  rw [Finset.sum_comm]
  have hcoord : ∀ k : Fin N,
      ∑ πs : Fin N → X, (∏ j : Fin N, p₀ (πs j)) • (advantage Ψ lam b p₀ (πs k) • score (πs k)) =
        ∑ x : X, (p₀ x * advantage Ψ lam b p₀ x) • score x := by
    intro k
    let e : (Fin N → X) ≃ X × ({j : Fin N // j ≠ k} → X) :=
      Equiv.piSplitAt k (fun _ : Fin N ↦ X)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsplit : ∀ g : {j : Fin N // j ≠ k} → X,
        (∏ j : Fin N, p₀ (e.symm (x, g) j)) •
          (advantage Ψ lam b p₀ (e.symm (x, g) k) • score (e.symm (x, g) k)) =
        (∏ j : {j : Fin N // j ≠ k}, p₀ (g j)) • ((p₀ x * advantage Ψ lam b p₀ x) • score x) := by
      intro g
      have hk : e.symm (x, g) k = x := by simp [e]
      have hprod : ∏ j : Fin N, p₀ (e.symm (x, g) j) =
          p₀ x * ∏ j : {j : Fin N // j ≠ k}, p₀ (g j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ p₀ (e.symm (x, g) j)) (Finset.mem_univ k),
          hk]
        congr 1
        refine (Finset.prod_subtype (Finset.univ.erase k) (p := fun j : Fin N ↦ j ≠ k)
          (F := inferInstance) (fun j ↦ by simp) (fun j ↦ p₀ (e.symm (x, g) j))).trans ?_
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : e.symm (x, g) j.1 = g j := by simp [e, j.2]
        rw [hj]
      rw [hk, hprod, smul_smul, smul_smul, mul_comm (p₀ x), mul_assoc]
    have hrest : ∑ g : {j : Fin N // j ≠ k} → X, ∏ j : {j : Fin N // j ≠ k}, p₀ (g j) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hp₀.sum_eq_one]
    simp_rw [hsplit]
    rw [← Finset.sum_smul, hrest, one_smul]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [inv_mul_cancel₀ hN0, one_smul]

/-- Shared sample-mean baseline `b = (1 / N) ∑_{j=1}^N Ψ(π^j)` for a batch of `N` routes. -/
noncomputable def sharedBaseline {X : Type*} {N : ℕ} (Ψ : X → ℝ) (πs : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, Ψ (πs j)

lemma sharedBaseline_def {X : Type*} {N : ℕ} (Ψ : X → ℝ) (πs : Fin N → X) :
    sharedBaseline Ψ πs = (N : ℝ)⁻¹ * ∑ j : Fin N, Ψ (πs j) := by rfl

/-- Centering property of the shared baseline: the centered sample costs `Ψ(π^j) - b` sum to `0`. -/
theorem sum_sample_sub_sharedBaseline_eq_zero {X : Type*} {N : ℕ} (hN : 0 < N)
    (Ψ : X → ℝ) (πs : Fin N → X) :
    ∑ j : Fin N, (Ψ (πs j) - sharedBaseline Ψ πs) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sharedBaseline_def, ← mul_assoc]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_inv_cancel₀ hN0, one_mul, sub_self]

/-- Bias-variance decomposition for any scalar baseline `b` around the shared sample-mean
baseline. -/
theorem sum_sq_sub_eq_sum_sq_sub_sharedBaseline_add {X : Type*} {N : ℕ} (hN : 0 < N)
    (Ψ : X → ℝ) (πs : Fin N → X) (b : ℝ) :
    ∑ j : Fin N, (Ψ (πs j) - b) ^ 2 =
      (∑ j : Fin N, (Ψ (πs j) - sharedBaseline Ψ πs) ^ 2) +
        (N : ℝ) * (sharedBaseline Ψ πs - b) ^ 2 := by
  have hexp : ∀ j : Fin N, (Ψ (πs j) - b) ^ 2 =
      (Ψ (πs j) - sharedBaseline Ψ πs) ^ 2 +
        2 * (sharedBaseline Ψ πs - b) * (Ψ (πs j) - sharedBaseline Ψ πs) +
        (sharedBaseline Ψ πs - b) ^ 2 := fun j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sample_sub_sharedBaseline_eq_zero hN Ψ πs, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The shared sample-mean baseline uniquely minimizes the sum of squared centered sample costs
`∑_j (Ψ(π^j) - b)^2` over all baselines `b : ℝ`. -/
theorem sum_sq_sub_sharedBaseline_le {X : Type*} {N : ℕ} (hN : 0 < N)
    (Ψ : X → ℝ) (πs : Fin N → X) (b : ℝ) :
    ∑ j : Fin N, (Ψ (πs j) - sharedBaseline Ψ πs) ^ 2 ≤ ∑ j : Fin N, (Ψ (πs j) - b) ^ 2 := by
  rw [sum_sq_sub_eq_sum_sq_sub_sharedBaseline_add hN Ψ πs b]
  have hnn : 0 ≤ (N : ℝ) * (sharedBaseline Ψ πs - b) ^ 2 := by positivity
  linarith

end PolicyGradient

end Papers.arxiv_2505_17938

end
