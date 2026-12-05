module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia,
   "Team Variance Optimization of n-Player Stochastic Games with Separately Controlled Chains",
   arXiv:2507.22335 (v1, 2025-07-30), https://arxiv.org/abs/2507.22335v1.
   Original paper copyright (c) 2025 Li Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2507_22335.Sensitivity

/-!
# Mixed Policy Perturbations and Quadratic $L^1$ Taylor Remainder on $\mathcal{U}^{\mathrm{SR}}$

Mixed stationary policy perturbations $\delta_u^{u'}$ and first-order Taylor expansion with
explicit quadratic $L^1$ remainder over the stationary randomized policy polytope
$\mathcal{U}^{\mathrm{SR}}$ for Li Xia's preprint *Team Variance Optimization of $n$-Player
Stochastic Games with Separately Controlled Chains* (`arXiv:2507.22335v1`), proved under standard
Lean axioms:

1. **Mixed policy perturbations ($\delta_u^{u'}$)**: convex combinations `mixedPolicyMatrix` and
   unit-interval clamped curves `clampedMixedPolicyMatrix`, stochasticity on $[0, 1]$, affine
   linearity of induced transition matrices, stage costs, and `playerTeamAdvantage`, together with
   the perturbed team variance curve `mixedTeamVar` and its coupled `jointTeamHistoryVar` bridge.
2. **Quadratic Taylor remainder on $\mathcal{U}^{\mathrm{SR}}$**: $L^1$ policy distance
   `policyL1Dist`, Lipschitz bounds for stationary expectations and `teamMean` via policy Poisson
   equations, and `exists_quadratic_bound_teamVar_sub` bounding the second-order remainder of
   `teamVar` uniformly by $K \cdot \mathrm{policyL1Dist}(\pi', \pi)^2$.

## Main declarations

* `mixedPolicyMatrix`, `isStochasticMatrix_mixedPolicyMatrix`,
  `mdpPolicyTransitionMatrix_mixedPolicyMatrix`, `mdpPolicyCost_mixedPolicyMatrix`,
  `playerTeamAdvantage_mixedPolicyMatrix`, `clampedMixedPolicyMatrix`,
  `isStochasticMatrix_clampedMixedPolicyMatrix`, `mixedTeamVar`, `mixedTeamVar_zero`,
  `mixedTeamVar_one`, `mixedTeamVar_eq_of_mem_Icc`, `mixedTeamVar_eq_jointTeamHistoryVar`.
* `policyL1Dist`, `policyL1Dist_self`, `policyL1Dist_nonneg`, `policyL1Dist_eq_zero_iff`,
  `sum_abs_deterministicPolicyMatrix_sub_le_two`, `policyL1Dist_mixedPolicyMatrix_le`,
  `exists_quadratic_bound_teamVar_sub`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`),
Section `\label{section_result}` (lines 885–895):
* Mixed policy $\delta_u^{u'}$ (lines 885–891): `mixedPolicyMatrix`, `clampedMixedPolicyMatrix`,
  `mixedTeamVar`, `mixedTeamVar_eq_jointTeamHistoryVar`.
* Second-order perturbation remainder along $\mathcal{U}^{\mathrm{SR}}$: `policyL1Dist`,
  `exists_quadratic_bound_teamVar_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22335

open Finset Matrix ProbabilityTheory
open scoped BigOperators

/-! ### 1. Mixed Policy Perturbations $\delta_u^{u'}$ and Affine Linearity -/

section MixedPolicy

section SinglePlayerMixed

/-- Convex-combination stationary policy `(1 - δ) • π^d + δ • π^{d'}` perturbing deterministic rule
`d` toward `d'` with mixing weight `δ` (Section 3, lines 885–891). -/
noncomputable def mixedPolicyMatrix {S₀ A₀ : Type*} (d d' : S₀ → A₀) (δ : ℝ) : Matrix S₀ A₀ ℝ :=
  (1 - δ) • deterministicPolicyMatrix d + δ • deterministicPolicyMatrix d'

lemma mixedPolicyMatrix_def {S₀ A₀ : Type*} (d d' : S₀ → A₀) (δ : ℝ) :
    mixedPolicyMatrix d d' δ =
      (1 - δ) • deterministicPolicyMatrix d + δ • deterministicPolicyMatrix d' := by rfl

@[simp, grind =]
lemma mixedPolicyMatrix_apply {S₀ A₀ : Type*} (d d' : S₀ → A₀) (δ : ℝ) (s : S₀) (a : A₀) :
    mixedPolicyMatrix d d' δ s a =
      (1 - δ) * deterministicPolicyMatrix d s a + δ * deterministicPolicyMatrix d' s a := by rfl

@[simp]
lemma mixedPolicyMatrix_zero {S₀ A₀ : Type*} (d d' : S₀ → A₀) :
    mixedPolicyMatrix d d' 0 = deterministicPolicyMatrix d := by
  ext s a; simp

@[simp]
lemma mixedPolicyMatrix_one {S₀ A₀ : Type*} (d d' : S₀ → A₀) :
    mixedPolicyMatrix d d' 1 = deterministicPolicyMatrix d' := by
  ext s a; simp

@[simp]
lemma mixedPolicyMatrix_self {S₀ A₀ : Type*} (d : S₀ → A₀) (δ : ℝ) :
    mixedPolicyMatrix d d δ = deterministicPolicyMatrix d := by
  ext s a; simp; ring

/-- For `0 ≤ δ ≤ 1`, `mixedPolicyMatrix d d' δ` is row-stochastic. -/
theorem isStochasticMatrix_mixedPolicyMatrix {S₀ A₀ : Type*} [Fintype A₀] (d d' : S₀ → A₀)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : IsStochasticMatrix (mixedPolicyMatrix d d' δ) := by
  have hd := isStochasticMatrix_deterministicPolicyMatrix d
  have hd' := isStochasticMatrix_deterministicPolicyMatrix d'
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · simp only [mixedPolicyMatrix_apply]
    exact add_nonneg (mul_nonneg (by linarith) (hd.1 s a)) (mul_nonneg hδ₀ (hd'.1 s a))
  · simp only [mixedPolicyMatrix_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hd.2 s, hd'.2 s]
    ring

/-- Affine linearity of `mdpPolicyTransitionMatrix` on `mixedPolicyMatrix`. -/
theorem mdpPolicyTransitionMatrix_mixedPolicyMatrix {S₀ A₀ : Type*} [Fintype A₀]
    (P₀ : S₀ → A₀ → S₀ → ℝ) (d d' : S₀ → A₀) (δ : ℝ) :
    mdpPolicyTransitionMatrix P₀ (mixedPolicyMatrix d d' δ) =
      (1 - δ) • mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d) +
        δ • mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d') := by
  ext s s'
  simp only [mdpPolicyTransitionMatrix_apply, mixedPolicyMatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hterm (a : A₀) :
      P₀ s a s' * ((1 - δ) * deterministicPolicyMatrix d s a +
        δ * deterministicPolicyMatrix d' s a) =
      (1 - δ) * (P₀ s a s' * deterministicPolicyMatrix d s a) +
        δ * (P₀ s a s' * deterministicPolicyMatrix d' s a) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Transition-matrix perturbation identity `P^{\delta_d^{d'}} - P^d = δ • (P^{d'} - P^d)`. -/
theorem mdpPolicyTransitionMatrix_mixedPolicyMatrix_sub {S₀ A₀ : Type*} [Fintype A₀]
    (P₀ : S₀ → A₀ → S₀ → ℝ) (d d' : S₀ → A₀) (δ : ℝ) :
    mdpPolicyTransitionMatrix P₀ (mixedPolicyMatrix d d' δ) -
        mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d) =
      δ • (mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d') -
        mdpPolicyTransitionMatrix P₀ (deterministicPolicyMatrix d)) := by
  rw [mdpPolicyTransitionMatrix_mixedPolicyMatrix]
  ext s s'
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Affine linearity of `mdpPolicyCost` on `mixedPolicyMatrix`. -/
theorem mdpPolicyCost_mixedPolicyMatrix {S₀ A₀ : Type*} [Fintype A₀]
    (c : S₀ → A₀ → ℝ) (d d' : S₀ → A₀) (δ : ℝ) :
    mdpPolicyCost c (mixedPolicyMatrix d d' δ) =
      (1 - δ) • (fun s ↦ c s (d s)) + δ • (fun s ↦ c s (d' s)) := by
  ext s
  simp only [mdpPolicyCost_apply, mixedPolicyMatrix_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hterm (a : A₀) :
      c s a * ((1 - δ) * deterministicPolicyMatrix d s a +
        δ * deterministicPolicyMatrix d' s a) =
      (1 - δ) * (c s a * deterministicPolicyMatrix d s a) +
        δ * (c s a * deterministicPolicyMatrix d' s a) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← mdpPolicyCost_apply,
    mdpPolicyCost_deterministicPolicyMatrix]

/-- Stage-cost perturbation identity `c^{\delta_d^{d'}} - c^d = δ • (c^{d'} - c^d)`. -/
theorem mdpPolicyCost_mixedPolicyMatrix_sub {S₀ A₀ : Type*} [Fintype A₀]
    (c : S₀ → A₀ → ℝ) (d d' : S₀ → A₀) (δ : ℝ) :
    mdpPolicyCost c (mixedPolicyMatrix d d' δ) -
        mdpPolicyCost c (deterministicPolicyMatrix d) =
      δ • ((fun s ↦ c s (d' s)) - (fun s ↦ c s (d s))) := by
  rw [mdpPolicyCost_mixedPolicyMatrix]
  ext s
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mdpPolicyCost_deterministicPolicyMatrix]
  ring

/-- Unit-interval clamped mixed policy `mixedPolicyMatrix d d' (max 0 (min 1 δ))`, extending the
$[0, 1]$ mixed policy curve to a row-stochastic matrix for every `δ : ℝ`. -/
noncomputable def clampedMixedPolicyMatrix {S₀ A₀ : Type*} (d d' : S₀ → A₀) (δ : ℝ) :
    Matrix S₀ A₀ ℝ :=
  mixedPolicyMatrix d d' (max 0 (min 1 δ))

lemma clampedMixedPolicyMatrix_def {S₀ A₀ : Type*} (d d' : S₀ → A₀) (δ : ℝ) :
    clampedMixedPolicyMatrix d d' δ = mixedPolicyMatrix d d' (max 0 (min 1 δ)) := by rfl

/-- On `δ ∈ Set.Icc 0 1`, `clampedMixedPolicyMatrix` coincides with `mixedPolicyMatrix`. -/
@[simp]
lemma clampedMixedPolicyMatrix_of_mem_Icc {S₀ A₀ : Type*} (d d' : S₀ → A₀) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    clampedMixedPolicyMatrix d d' δ = mixedPolicyMatrix d d' δ := by
  rw [clampedMixedPolicyMatrix_def, min_eq_right hδ.2, max_eq_right hδ.1]

/-- `clampedMixedPolicyMatrix d d' δ` is row-stochastic for every `δ : ℝ`. -/
theorem isStochasticMatrix_clampedMixedPolicyMatrix {S₀ A₀ : Type*} [Fintype A₀]
    (d d' : S₀ → A₀) (δ : ℝ) : IsStochasticMatrix (clampedMixedPolicyMatrix d d' δ) :=
  isStochasticMatrix_mixedPolicyMatrix d d' (le_max_left 0 _)
    (max_le zero_le_one (min_le_left 1 δ))

end SinglePlayerMixed

section MultiPlayerMixed

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Exact scaling `playerTeamAdvantage r hPd i (mixedPolicyMatrix (d i) (d' i) δ) =
δ • teamDetAdvantage r hPd i (d' i)`. -/
theorem playerTeamAdvantage_mixedPolicyMatrix {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (i : ι) (dᵢ' : S i → A i) (δ : ℝ) :
    playerTeamAdvantage r hPd i (mixedPolicyMatrix (d i) dᵢ' δ) =
      δ • teamDetAdvantage r hPd i dᵢ' := by
  ext s
  rw [playerTeamAdvantage_apply, Pi.smul_apply, teamDetAdvantage_apply, smul_eq_mul]
  have hmat := mdpPolicyTransitionMatrix_mixedPolicyMatrix_sub (P i) (d i) dᵢ' δ
  have hcost := congr_fun
    (mdpPolicyCost_mixedPolicyMatrix_sub
      (fun s' a ↦ (r i s' a - teamMean r hPd) ^ 2) (d i) dᵢ' δ) s
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hcost
  rw [hmat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Team variance $J^{\delta_d^{d'}}_\sigma$ along the mixed policy perturbation from `d` to `d'`
(clamped outside $[0, 1]$ so the curve is total on `ℝ` and exact on `Set.Icc 0 1`). -/
noncomputable def mixedTeamVar {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) (δ : ℝ) : ℝ :=
  teamVar r (fun i ↦
    (hU i).isUnichain_stochastic (isStochasticMatrix_clampedMixedPolicyMatrix (d i) (d' i) δ))

lemma mixedTeamVar_def {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) (δ : ℝ) :
    mixedTeamVar hU r d d' δ =
      teamVar r (fun i ↦ (hU i).isUnichain_stochastic
        (isStochasticMatrix_clampedMixedPolicyMatrix (d i) (d' i) δ)) := by rfl

/-- For `δ ∈ Set.Icc 0 1`, `mixedTeamVar` evaluates `teamVar` at `mixedPolicyMatrix (d i) (d' i) δ`.
-/
theorem mixedTeamVar_eq_of_mem_Icc {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    mixedTeamVar hU r d d' δ =
      teamVar r (fun i ↦ (hU i).isUnichain_stochastic
        (isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ.1 hδ.2)) := by
  rw [mixedTeamVar_def]
  have hcl : (fun i ↦ clampedMixedPolicyMatrix (d i) (d' i) δ) =
      (fun i ↦ mixedPolicyMatrix (d i) (d' i) δ) :=
    funext fun i ↦ clampedMixedPolicyMatrix_of_mem_Icc (d i) (d' i) hδ
  simp only [hcl]

@[simp]
lemma mixedTeamVar_zero {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    mixedTeamVar hU r d d' 0 =
      teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)) := by
  rw [mixedTeamVar_eq_of_mem_Icc hU r d d' ⟨le_rfl, zero_le_one⟩]
  have h0 : (fun i ↦ mixedPolicyMatrix (d i) (d' i) 0) =
      (fun i ↦ deterministicPolicyMatrix (d i)) :=
    funext fun i ↦ mixedPolicyMatrix_zero (d i) (d' i)
  simp only [h0]

@[simp]
lemma mixedTeamVar_one {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    mixedTeamVar hU r d d' 1 =
      teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d' i)) := by
  rw [mixedTeamVar_eq_of_mem_Icc hU r d d' ⟨zero_le_one, le_rfl⟩]
  have h1 : (fun i ↦ mixedPolicyMatrix (d i) (d' i) 1) =
      (fun i ↦ deterministicPolicyMatrix (d' i)) :=
    funext fun i ↦ mixedPolicyMatrix_one (d i) (d' i)
  simp only [h1]

/-- On `δ ∈ Set.Icc 0 1`, `mixedTeamVar` agrees with the coupled joint-chain objective
`jointTeamHistoryVar` at `HistoryPolicy.ofStationary (mixedPolicyMatrix (d i) (d' i) δ)`. -/
theorem mixedTeamVar_eq_jointTeamHistoryVar [DecidableEq ι] {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {ν : (∀ i, S i) → ℝ} (hν : IsProbDist ν) (d d' : ∀ i, S i → A i)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    mixedTeamVar hU r d d' δ =
      jointTeamHistoryVar P r ν
        (fun i ↦ HistoryPolicy.ofStationary (mixedPolicyMatrix (d i) (d' i) δ)) := by
  have hP : ∀ i, IsMDPTransitionKernel (P i) := fun i ↦ (hU i).isMDPTransitionKernel
  have hνm : ∀ i, IsProbDist (marginalStateDist ν i) := fun i ↦ isProbDist_marginalStateDist hν i
  let hπδ := fun i ↦ isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ.1 hδ.2
  let hPδ := fun i ↦ (hU i).isUnichain_stochastic (hπδ i)
  have hconv : ∀ i, IsConvergentHistoryPolicy (P i) (r i) (marginalStateDist ν i)
      (HistoryPolicy.ofStationary (mixedPolicyMatrix (d i) (d' i) δ)) :=
    fun i ↦ isConvergentHistoryPolicy_ofStationary (r i) (hνm i) (hπδ i) (hPδ i)
  rw [jointTeamHistoryVar_eq_teamHistoryVar hP hν hconv,
    teamHistoryVar_ofStationary r hνm hPδ, mixedTeamVar_eq_of_mem_Icc hU r d d' hδ]

end MultiPlayerMixed

end MixedPolicy

/-! ### 2. $L^1$ Policy Distance and Quadratic Taylor Remainder on $\mathcal{U}^{\mathrm{SR}}$ -/

section QuadraticRemainder

private lemma abs_mdpTransition_sub_mulVec_le {S₀ A₀ : Type*} [Fintype S₀] [Fintype A₀]
    {P₀ : S₀ → A₀ → S₀ → ℝ} (hP₀ : IsMDPTransitionKernel P₀)
    (π₁ π₂ : Matrix S₀ A₀ ℝ) (v : S₀ → ℝ) (s : S₀) :
    |((mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ v) s| ≤
      (∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ s' : S₀, |v s'|) := by
  have hle_one (a : A₀) (s' : S₀) : P₀ s a s' ≤ 1 :=
    le_trans (Finset.single_le_sum (fun x _ ↦ hP₀.nonneg s a x) (Finset.mem_univ s'))
      (hP₀.sum_eq_one s a).le
  have hexp : ((mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ v) s =
      ∑ s' : S₀, (∑ a : A₀, P₀ s a s' * (π₂ s a - π₁ s a)) * v s' := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, mdpPolicyTransitionMatrix_apply,
      ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hexp, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hP₀.nonneg s a s')]
  exact mul_le_of_le_one_left (abs_nonneg _) (hle_one a s')

private lemma abs_mdpPolicyCost_sub_le {S₀ A₀ : Type*} [Fintype A₀]
    (c : S₀ → A₀ → ℝ) (π₁ π₂ : Matrix S₀ A₀ ℝ) (s : S₀) :
    |mdpPolicyCost c π₂ s - mdpPolicyCost c π₁ s| ≤
      (∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ a : A₀, |c s a|) := by
  have hexp : mdpPolicyCost c π₂ s - mdpPolicyCost c π₁ s =
      ∑ a : A₀, c s a * (π₂ s a - π₁ s a) := by
    simp only [mdpPolicyCost_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : A₀, |c s a * (π₂ s a - π₁ s a)|
      = ∑ a : A₀, |π₂ s a - π₁ s a| * |c s a| :=
        Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, mul_comm]
    _ ≤ ∑ a : A₀, |π₂ s a - π₁ s a| * (∑ b : A₀, |c s b|) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun b _ ↦ abs_nonneg (c s b)) (Finset.mem_univ a)) (abs_nonneg _)
    _ = (∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ b : A₀, |c s b|) := (Finset.sum_mul _ _ _).symm

private lemma abs_probDist_dotProduct_le_sum_abs {S₀ : Type*} [Fintype S₀]
    {w : S₀ → ℝ} (hw : IsProbDist w) (u : S₀ → ℝ) :
    |w ⬝ᵥ u| ≤ ∑ s : S₀, |u s| := by
  have hw_le (s : S₀) : w s ≤ 1 :=
    le_trans (Finset.single_le_sum (fun x _ ↦ hw.1 x) (Finset.mem_univ s)) hw.2.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw.1 s)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw_le s)

private lemma abs_policyStationary_dotProduct_sub_le {S₀ A₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    [Fintype A₀] {P₀ : S₀ → A₀ → S₀ → ℝ} (hP₀ : IsMDPTransitionKernel P₀)
    {π₁ π₂ : Matrix S₀ A₀ ℝ} (hπ₁ : IsStochasticMatrix π₁) (hπ₂ : IsStochasticMatrix π₂)
    (hP₁ : (mdpPolicyTransitionMatrix P₀ π₁).IsUnichain)
    (hP₂ : (mdpPolicyTransitionMatrix P₀ π₂).IsUnichain) (f : S₀ → ℝ) :
    |policyStationary hP₂ ⬝ᵥ f - policyStationary hP₁ ⬝ᵥ f| ≤
      (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) *
        (∑ s' : S₀, |policyBias (fun s _ ↦ f s) hP₁ s'|) * (∑ s : S₀, |f s| + 1) := by
  let cf : S₀ → A₀ → ℝ := fun s _ ↦ f s
  have hcost₁ : mdpPolicyCost cf π₁ = f := by
    ext s; simp only [mdpPolicyCost_apply, cf, ← Finset.mul_sum, hπ₁.2 s, mul_one]
  have hcost₂ : mdpPolicyCost cf π₂ = f := by
    ext s; simp only [mdpPolicyCost_apply, cf, ← Finset.mul_sum, hπ₂.2 s, mul_one]
  have havg₁ : policyAverageCost cf hP₁ = policyStationary hP₁ ⬝ᵥ f := by
    rw [policyAverageCost_def, hcost₁]; rfl
  have havg₂ : policyAverageCost cf hP₂ = policyStationary hP₂ ⬝ᵥ f := by
    rw [policyAverageCost_def, hcost₂]; rfl
  have hdiff := policyAverageCost_sub_policyAverageCost cf hP₁ hP₂
  have hvec : mdpPolicyCost cf π₂ +
      mdpPolicyTransitionMatrix P₀ π₂ *ᵥ policyBias cf hP₁ -
      (policyAverageCost cf hP₁ • (1 : S₀ → ℝ) + policyBias cf hP₁) =
      (mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ
        policyBias cf hP₁ := by
    ext s
    have hPoiss := isPolicyPoisson_policyAverageCost_policyBias cf hP₁ s
    rw [hcost₁] at hPoiss
    rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one, Matrix.sub_mulVec, Pi.sub_apply, hcost₂]
    linarith
  rw [← havg₁, ← havg₂, hdiff, hvec]
  have h1 := abs_probDist_dotProduct_le_sum_abs (isProbDist_policyStationary hP₂)
    ((mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ policyBias cf hP₁)
  have h2 : ∑ s : S₀,
      |((mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ
        policyBias cf hP₁) s| ≤
      (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ s' : S₀, |policyBias cf hP₁ s'|) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ ↦
      abs_mdpTransition_sub_mulVec_le hP₀ π₁ π₂ (policyBias cf hP₁) s
  have h3 : (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ s' : S₀, |policyBias cf hP₁ s'|) ≤
      (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) *
        (∑ s' : S₀, |policyBias cf hP₁ s'|) * (∑ s : S₀, |f s| + 1) := by
    have hnn1 : 0 ≤ (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) *
        (∑ s' : S₀, |policyBias cf hP₁ s'|) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hge1 : 1 ≤ ∑ s : S₀, |f s| + 1 :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact le_mul_of_one_le_right hnn1 hge1
  exact h1.trans (h2.trans h3)

private lemma abs_policyAverageCost_sub_le {S₀ A₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    [Fintype A₀] {P₀ : S₀ → A₀ → S₀ → ℝ} (hP₀ : IsMDPTransitionKernel P₀) (c : S₀ → A₀ → ℝ)
    {π₁ π₂ : Matrix S₀ A₀ ℝ}
    (hP₁ : (mdpPolicyTransitionMatrix P₀ π₁).IsUnichain)
    (hP₂ : (mdpPolicyTransitionMatrix P₀ π₂).IsUnichain) :
    |policyAverageCost c hP₂ - policyAverageCost c hP₁| ≤
      (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) *
        ((∑ s' : S₀, |policyBias c hP₁ s'|) + ∑ s : S₀, ∑ a : A₀, |c s a|) := by
  have hdiff := policyAverageCost_sub_policyAverageCost c hP₁ hP₂
  have hvec : mdpPolicyCost c π₂ + mdpPolicyTransitionMatrix P₀ π₂ *ᵥ policyBias c hP₁ -
      (policyAverageCost c hP₁ • (1 : S₀ → ℝ) + policyBias c hP₁) =
      (mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ policyBias c hP₁ +
        (mdpPolicyCost c π₂ - mdpPolicyCost c π₁) := by
    ext s
    have hPoiss := isPolicyPoisson_policyAverageCost_policyBias c hP₁ s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Matrix.sub_mulVec]
    linarith
  rw [hdiff, hvec]
  refine (abs_probDist_dotProduct_le_sum_abs (isProbDist_policyStationary hP₂) _).trans ?_
  calc ∑ s : S₀, |(((mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ
          policyBias c hP₁) + (mdpPolicyCost c π₂ - mdpPolicyCost c π₁)) s|
      ≤ ∑ s : S₀, (|((mdpPolicyTransitionMatrix P₀ π₂ - mdpPolicyTransitionMatrix P₀ π₁) *ᵥ
          policyBias c hP₁) s| + |mdpPolicyCost c π₂ s - mdpPolicyCost c π₁ s|) :=
        Finset.sum_le_sum fun s _ ↦ abs_add_le _ _
    _ ≤ ∑ s : S₀, ((∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ s' : S₀, |policyBias c hP₁ s'|) +
          (∑ a : A₀, |π₂ s a - π₁ s a|) * (∑ s'' : S₀, ∑ a : A₀, |c s'' a|)) := by
        refine Finset.sum_le_sum fun s _ ↦ add_le_add
          (abs_mdpTransition_sub_mulVec_le hP₀ π₁ π₂ (policyBias c hP₁) s) ?_
        refine (abs_mdpPolicyCost_sub_le c π₁ π₂ s).trans
          (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        exact Finset.single_le_sum (f := fun s'' ↦ ∑ a : A₀, |c s'' a|)
          (fun s'' _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (c s'' a)) (Finset.mem_univ s)
    _ = (∑ s : S₀, ∑ a : A₀, |π₂ s a - π₁ s a|) *
          ((∑ s' : S₀, |policyBias c hP₁ s'|) + ∑ s : S₀, ∑ a : A₀, |c s a|) := by
        simp_rw [← mul_add, ← Finset.sum_mul]

section PolicyL1Norm

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]

/-- Total $L^1$ distance $\sum_{i, s, a} |\pi'_i(s, a) - \pi_i(s, a)|$ between joint stationary
policy profiles. -/
def policyL1Dist (π' π : ∀ i, Matrix (S i) (A i) ℝ) : ℝ :=
  ∑ i : ι, ∑ s : S i, ∑ a : A i, |π' i s a - π i s a|

lemma policyL1Dist_def (π' π : ∀ i, Matrix (S i) (A i) ℝ) :
    policyL1Dist π' π = ∑ i : ι, ∑ s : S i, ∑ a : A i, |π' i s a - π i s a| := by rfl

@[simp]
lemma policyL1Dist_self (π : ∀ i, Matrix (S i) (A i) ℝ) : policyL1Dist π π = 0 := by
  simp [policyL1Dist_def]

/-- `policyL1Dist` is nonnegative. -/
lemma policyL1Dist_nonneg (π' π : ∀ i, Matrix (S i) (A i) ℝ) : 0 ≤ policyL1Dist π' π :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `policyL1Dist π' π = 0` iff `π' = π`. -/
theorem policyL1Dist_eq_zero_iff {π' π : ∀ i, Matrix (S i) (A i) ℝ} :
    policyL1Dist π' π = 0 ↔ π' = π := by
  constructor
  · intro h
    rw [policyL1Dist_def] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (π' i s a - π i s a)).mp h
    refine funext fun i ↦ Matrix.ext fun s a ↦ ?_
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
      Finset.sum_nonneg fun a' _ ↦ abs_nonneg (π' i s' a' - π i s' a')).mp
      (hi i (Finset.mem_univ i))
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
      abs_nonneg (π' i s a' - π i s a')).mp (hs s (Finset.mem_univ s))
    exact sub_eq_zero.mp (abs_eq_zero.mp (ha a (Finset.mem_univ a)))
  · intro h; rw [h, policyL1Dist_self]

/-- Rowwise $L^1$ difference between two deterministic policy matrices is at most `2`. -/
lemma sum_abs_deterministicPolicyMatrix_sub_le_two {S₀ A₀ : Type*} [Fintype A₀]
    (d₁ d₂ : S₀ → A₀) (s : S₀) :
    ∑ a : A₀, |deterministicPolicyMatrix d₁ s a - deterministicPolicyMatrix d₂ s a| ≤ 2 := by
  have hd₁ := isStochasticMatrix_deterministicPolicyMatrix d₁
  have hd₂ := isStochasticMatrix_deterministicPolicyMatrix d₂
  calc ∑ a : A₀, |deterministicPolicyMatrix d₁ s a - deterministicPolicyMatrix d₂ s a|
      ≤ ∑ a : A₀, (|deterministicPolicyMatrix d₁ s a| + |deterministicPolicyMatrix d₂ s a|) :=
        Finset.sum_le_sum fun a _ ↦ abs_sub _ _
    _ = (∑ a : A₀, deterministicPolicyMatrix d₁ s a) +
          ∑ a : A₀, deterministicPolicyMatrix d₂ s a := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hd₁.1 s a)
        · exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hd₂.1 s a)
    _ = 2 := by rw [hd₁.2 s, hd₂.2 s]; norm_num

/-- Bound on `policyL1Dist` along `mixedPolicyMatrix`:
`policyL1Dist (mixedPolicy d d' δ) π^d ≤ (2 * ∑ i, card (S i)) * |δ|`. -/
theorem policyL1Dist_mixedPolicyMatrix_le (d d' : ∀ i, S i → A i) (δ : ℝ) :
    policyL1Dist (fun i ↦ mixedPolicyMatrix (d i) (d' i) δ)
        (fun i ↦ deterministicPolicyMatrix (d i)) ≤
      (2 * ∑ i : ι, (Fintype.card (S i) : ℝ)) * |δ| := by
  rw [policyL1Dist_def]
  have hplayer (i : ι) :
      ∑ s : S i, ∑ a : A i,
        |mixedPolicyMatrix (d i) (d' i) δ s a - deterministicPolicyMatrix (d i) s a| ≤
        (2 * (Fintype.card (S i) : ℝ)) * |δ| := by
    have hrow (s : S i) :
        ∑ a : A i,
          |mixedPolicyMatrix (d i) (d' i) δ s a - deterministicPolicyMatrix (d i) s a| ≤
          2 * |δ| := by
      have hdiff (a : A i) :
          mixedPolicyMatrix (d i) (d' i) δ s a - deterministicPolicyMatrix (d i) s a =
            δ * (deterministicPolicyMatrix (d' i) s a - deterministicPolicyMatrix (d i) s a) := by
        simp only [mixedPolicyMatrix_apply]; ring
      simp_rw [hdiff, abs_mul, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left
        (sum_abs_deterministicPolicyMatrix_sub_le_two (d' i) (d i) s) (abs_nonneg δ)]
    calc ∑ s : S i, ∑ a : A i,
          |mixedPolicyMatrix (d i) (d' i) δ s a - deterministicPolicyMatrix (d i) s a|
        ≤ ∑ _s : S i, (2 * |δ|) := Finset.sum_le_sum fun s _ ↦ hrow s
      _ = (2 * (Fintype.card (S i) : ℝ)) * |δ| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc ∑ i : ι, ∑ s : S i, ∑ a : A i,
        |mixedPolicyMatrix (d i) (d' i) δ s a - deterministicPolicyMatrix (d i) s a|
      ≤ ∑ i : ι, (2 * (Fintype.card (S i) : ℝ)) * |δ| := Finset.sum_le_sum fun i _ ↦ hplayer i
    _ = (2 * ∑ i : ι, (Fintype.card (S i) : ℝ)) * |δ| := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma single_coord_l1_le_policyL1Dist (π' π : ∀ i, Matrix (S i) (A i) ℝ) (i : ι) :
    (∑ s : S i, ∑ a : A i, |π' i s a - π i s a|) ≤ policyL1Dist π' π := by
  rw [policyL1Dist_def]
  exact Finset.single_le_sum
    (f := fun j ↦ ∑ s : S j, ∑ a : A j, |π' j s a - π j s a|)
    (fun j _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

end PolicyL1Norm

section TaylorBound

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

private lemma abs_playerTeamAdvantage_le {P : ∀ i, S i → A i → S i → ℝ}
    (hP : ∀ i, IsMDPTransitionKernel (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ}
    (hPπ : ∀ i, (mdpPolicyTransitionMatrix (P i) (π i)).IsUnichain)
    (π' : ∀ i, Matrix (S i) (A i) ℝ) (i : ι) (s : S i) :
    |playerTeamAdvantage r hPπ i (π' i) s| ≤
      (∑ a : A i, |π' i s a - π i s a|) *
        ((∑ s' : S i, |teamPlayerPotential r hPπ i s'|) +
          ∑ a : A i, |(r i s a - teamMean r hPπ) ^ 2|) := by
  have hexp : playerTeamAdvantage r hPπ i (π' i) s =
      ((mdpPolicyTransitionMatrix (P i) (π' i) - mdpPolicyTransitionMatrix (P i) (π i)) *ᵥ
        teamPlayerPotential r hPπ i) s +
      (mdpPolicyCost (fun s' a ↦ (r i s' a - teamMean r hPπ) ^ 2) (π' i) s -
        mdpPolicyCost (fun s' a ↦ (r i s' a - teamMean r hPπ) ^ 2) (π i) s) := by
    rw [playerTeamAdvantage_apply]; ring
  rw [hexp, mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_mdpTransition_sub_mulVec_le (hP i) (π i) (π' i) (teamPlayerPotential r hPπ i) s)
    (abs_mdpPolicyCost_sub_le (fun s' a ↦ (r i s' a - teamMean r hPπ) ^ 2) (π i) (π' i) s))

/-- **Quadratic Taylor remainder theorem for `teamVar` on $\mathcal{U}^{\mathrm{SR}}$:** for any
baseline stochastic stationary profile `π`, there exists an explicit constant `K ≥ 0` such that
for every stochastic stationary profile `π'`,
`|(teamVar r hPπ' - teamVar r hPπ) - ∑ i, policyStationary (hPπ i) ⬝ᵥ playerTeamAdvantage ...| ≤
K * (policyL1Dist π' π) ^ 2`. -/
theorem exists_quadratic_bound_teamVar_sub {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {π : ∀ i, Matrix (S i) (A i) ℝ} (hπ : ∀ i, IsStochasticMatrix (π i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (π' : ∀ i, Matrix (S i) (A i) ℝ) (hπ' : ∀ i, IsStochasticMatrix (π' i)),
      |(teamVar r (fun i ↦ (hU i).isUnichain_stochastic (hπ' i)) -
          teamVar r (fun i ↦ (hU i).isUnichain_stochastic (hπ i))) -
        ∑ i : ι, policyStationary ((hU i).isUnichain_stochastic (hπ i)) ⬝ᵥ
          playerTeamAdvantage r (fun j ↦ (hU j).isUnichain_stochastic (hπ j)) i (π' i)| ≤
        K * (policyL1Dist π' π) ^ 2 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨0, le_rfl, fun π' hπ' ↦ by simp [teamVar_def, teamPseudoVar_apply]⟩
  | inr _ =>
    let hP : ∀ i, IsMDPTransitionKernel (P i) := fun i ↦ (hU i).isMDPTransitionKernel
    let hPπ := fun i ↦ (hU i).isUnichain_stochastic (hπ i)
    let B_stat (i : ι) : ℝ :=
      ∑ s₀ : S i,
        (∑ s' : S i, |policyBias (fun s _ ↦ if s = s₀ then (1 : ℝ) else 0) (hPπ i) s'|) *
        (∑ s : S i, |(if s = s₀ then (1 : ℝ) else 0)| + 1)
    let B_adv (i : ι) : ℝ :=
      (∑ s' : S i, |teamPlayerPotential r hPπ i s'|) +
        ∑ s : S i, ∑ a : A i, |(r i s a - teamMean r hPπ) ^ 2|
    let B_mean : ℝ :=
      ∑ i : ι, ((∑ s' : S i, |policyBias (r i) (hPπ i) s'|) + ∑ s : S i, ∑ a : A i, |r i s a|)
    let K : ℝ := (∑ i : ι, B_stat i * B_adv i) + (Fintype.card ι : ℝ) * B_mean ^ 2
    have hBstat_nn (i : ι) : 0 ≤ B_stat i :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one)
    have hBadv_nn (i : ι) : 0 ≤ B_adv i :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hK_nn : 0 ≤ K :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hBstat_nn i) (hBadv_nn i))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    refine ⟨K, hK_nn, fun π' hπ' ↦ ?_⟩
    let hPπ' := fun i ↦ (hU i).isUnichain_stochastic (hπ' i)
    have hsub := teamVar_sub_teamVar r hπ hπ' hPπ hPπ'
    have hrew : (teamVar r hPπ' - teamVar r hPπ) -
        ∑ i : ι, policyStationary (hPπ i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i) =
        (∑ i : ι, (policyStationary (hPπ' i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i) -
          policyStationary (hPπ i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i))) -
          (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2 := by
      rw [hsub, sub_right_comm, ← Finset.sum_sub_distrib]
    rw [hrew]
    have hL1_nn : 0 ≤ policyL1Dist π' π := policyL1Dist_nonneg π' π
    have hterm1 : |∑ i : ι, (policyStationary (hPπ' i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i) -
          policyStationary (hPπ i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i))| ≤
        (∑ i : ι, B_stat i * B_adv i) * (policyL1Dist π' π) ^ 2 := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      let u := playerTeamAdvantage r hPπ i (π' i)
      have hu_norm : ∑ s₀ : S i, |u s₀| ≤ policyL1Dist π' π * B_adv i := by
        calc ∑ s₀ : S i, |u s₀|
            ≤ ∑ s₀ : S i, (∑ a : A i, |π' i s₀ a - π i s₀ a|) * B_adv i := by
              refine Finset.sum_le_sum fun s₀ _ ↦
                (abs_playerTeamAdvantage_le hP r hPπ π' i s₀).trans
                  (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
                    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
              exact Finset.single_le_sum
                (f := fun s ↦ ∑ a : A i, |(r i s a - teamMean r hPπ) ^ 2|)
                (fun s _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg ((r i s a - teamMean r hPπ) ^ 2))
                (Finset.mem_univ s₀)
          _ = (∑ s₀ : S i, ∑ a : A i, |π' i s₀ a - π i s₀ a|) * B_adv i :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ policyL1Dist π' π * B_adv i :=
              mul_le_mul_of_nonneg_right (single_coord_l1_le_policyL1Dist π' π i) (hBadv_nn i)
      have hcoord (s₀ : S i) :
          |policyStationary (hPπ' i) s₀ - policyStationary (hPπ i) s₀| ≤
            policyL1Dist π' π *
              ((∑ s' : S i, |policyBias (fun s _ ↦ if s = s₀ then (1 : ℝ) else 0) (hPπ i) s'|) *
                (∑ s : S i, |(if s = s₀ then (1 : ℝ) else 0)| + 1)) := by
        let ind : S i → ℝ := fun s ↦ if s = s₀ then 1 else 0
        have hdot' : policyStationary (hPπ' i) ⬝ᵥ ind = policyStationary (hPπ' i) s₀ := by
          simp [dotProduct, ind]
        have hdot₀ : policyStationary (hPπ i) ⬝ᵥ ind = policyStationary (hPπ i) s₀ := by
          simp [dotProduct, ind]
        rw [← hdot', ← hdot₀]
        refine (abs_policyStationary_dotProduct_sub_le (hP i) (hπ i) (hπ' i)
          (hPπ i) (hPπ' i) ind).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (single_coord_l1_le_policyL1Dist π' π i)
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one))
      have hdot_sub : policyStationary (hPπ' i) ⬝ᵥ u - policyStationary (hPπ i) ⬝ᵥ u =
          ∑ s₀ : S i, (policyStationary (hPπ' i) s₀ - policyStationary (hPπ i) s₀) * u s₀ := by
        simp only [dotProduct, ← Finset.sum_sub_distrib, sub_mul]
      have hu_le (s₀ : S i) : |u s₀| ≤ policyL1Dist π' π * B_adv i :=
        le_trans (Finset.single_le_sum (fun x _ ↦ abs_nonneg (u x)) (Finset.mem_univ s₀)) hu_norm
      rw [hdot_sub]
      calc |∑ s₀ : S i, (policyStationary (hPπ' i) s₀ - policyStationary (hPπ i) s₀) * u s₀|
          ≤ ∑ s₀ : S i,
              |(policyStationary (hPπ' i) s₀ - policyStationary (hPπ i) s₀)| * |u s₀| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s₀ _ ↦ ?_)
            rw [abs_mul]
        _ ≤ ∑ s₀ : S i,
              (policyL1Dist π' π *
                ((∑ s' : S i,
                    |policyBias (fun s _ ↦ if s = s₀ then (1 : ℝ) else 0) (hPπ i) s'|) *
                  (∑ s : S i, |(if s = s₀ then (1 : ℝ) else 0)| + 1))) *
              (policyL1Dist π' π * B_adv i) :=
            Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul (hcoord s₀) (hu_le s₀) (abs_nonneg _)
              (mul_nonneg hL1_nn (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one)))
        _ = B_stat i * B_adv i * (policyL1Dist π' π) ^ 2 := by
            have hfac (s₀ : S i) :
                (policyL1Dist π' π *
                  ((∑ s' : S i,
                      |policyBias (fun s _ ↦ if s = s₀ then (1 : ℝ) else 0) (hPπ i) s'|) *
                    (∑ s : S i, |(if s = s₀ then (1 : ℝ) else 0)| + 1))) *
                  (policyL1Dist π' π * B_adv i) =
                ((∑ s' : S i,
                    |policyBias (fun s _ ↦ if s = s₀ then (1 : ℝ) else 0) (hPπ i) s'|) *
                  (∑ s : S i, |(if s = s₀ then (1 : ℝ) else 0)| + 1)) *
                  (B_adv i * (policyL1Dist π' π) ^ 2) := by ring
            simp_rw [hfac, ← Finset.sum_mul]
            dsimp only [B_stat]
            ring
    have hmean_abs : |teamMean r hPπ' - teamMean r hPπ| ≤ B_mean * policyL1Dist π' π := by
      have hcard_ge1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      have hinv_le1 : (Fintype.card ι : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcard_ge1
      have hinv_nn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
      have hexp : teamMean r hPπ' - teamMean r hPπ =
          (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, (playerMean (r i) (hPπ' i) - playerMean (r i) (hPπ i)) := by
        rw [teamMean_def, teamMean_def, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hexp, abs_mul, abs_of_nonneg hinv_nn]
      have hsum_le : |∑ i : ι, (playerMean (r i) (hPπ' i) - playerMean (r i) (hPπ i))| ≤
          B_mean * policyL1Dist π' π := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [playerMean_def, playerMean_def]
        refine (abs_policyAverageCost_sub_le (hP i) (r i) (hPπ i) (hPπ' i)).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (single_coord_l1_le_policyL1Dist π' π i)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      exact (mul_le_of_le_one_left (abs_nonneg _) hinv_le1).trans hsum_le
    have hterm2 : |(Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2| ≤
        (Fintype.card ι : ℝ) * B_mean ^ 2 * (policyL1Dist π' π) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hsq : (teamMean r hPπ' - teamMean r hPπ) ^ 2 ≤ (B_mean * policyL1Dist π' π) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hmean_abs 2
      calc (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2
          ≤ (Fintype.card ι : ℝ) * (B_mean * policyL1Dist π' π) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
        _ = (Fintype.card ι : ℝ) * B_mean ^ 2 * (policyL1Dist π' π) ^ 2 := by ring
    calc |(∑ i : ι, (policyStationary (hPπ' i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i) -
            policyStationary (hPπ i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i))) -
            (Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2|
        ≤ |∑ i : ι, (policyStationary (hPπ' i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i) -
            policyStationary (hPπ i) ⬝ᵥ playerTeamAdvantage r hPπ i (π' i))| +
          |(Fintype.card ι : ℝ) * (teamMean r hPπ' - teamMean r hPπ) ^ 2| := abs_sub _ _
      _ ≤ (∑ i : ι, B_stat i * B_adv i) * (policyL1Dist π' π) ^ 2 +
          (Fintype.card ι : ℝ) * B_mean ^ 2 * (policyL1Dist π' π) ^ 2 := add_le_add hterm1 hterm2
      _ = K * (policyL1Dist π' π) ^ 2 := by dsimp only [K]; ring

end TaylorBound

end QuadraticRemainder

end Papers.arxiv_2507_22335
