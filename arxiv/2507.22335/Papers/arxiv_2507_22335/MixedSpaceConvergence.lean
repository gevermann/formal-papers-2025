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

public import Papers.arxiv_2507_22335.DecentralizedAlgorithm

/-!
# Convergence of Algorithm 1 in Mixed Policy Space (Theorem 5)

First-order stationarity vs. strict local optimality in mixed policy space (`\label{eq30}`,
Theorem 5) and intended-domain non-vacuity for Li Xia's preprint *Team Variance
Optimization of $n$-Player Stochastic Games with Separately Controlled Chains*
(`arXiv:2507.22335v1`), proved under standard Lean axioms:

1. **Ray and simplex stationarity on $\tilde{\mathcal{U}}_d^{\mathrm{SD}}$**: zero right-hand
   directional derivative along every ray `d' ∈ stationaryPerturbationSet hU r d` and along every
   convex-simplex curve `simplexTeamVarCurve` supported on a finite subset
   `F ⊆ stationaryPerturbationSet hU r d`.
2. **Ray, simplex, and $L^1$-neighborhood strict local optimality**: strict local minimality along
   every ray `d' ∉ stationaryPerturbationSet hU r d`, uniform strict local minimality across every
   convex simplex supported on `F ⊆ (stationaryPerturbationSet hU r d)ᶜ`, and strict local
   minimality on an $L^1$ neighborhood of the full stationary randomized space
   $\mathcal{U}^{\mathrm{SR}}$ whenever `stationaryPerturbationSet` is `{d}`.
3. **Theorem 5 synthesis and intended-domain benchmark**: full finite-step convergence and
   mixed-space optimality theorems `algorithm_one_converges_to_stationary_or_strictLocalMin` and
   `algoIter_converges_to_stationary_or_strictLocalMin`, instantiated with genuine strict descent
   (`0 < L < 16`) on a two-player strictly ergodic stochastic game over `ergodicTwoStateMDP`.

## Main declarations

* `hasDerivWithinAt_mixedTeamVar_zero_of_mem_stationary`,
  `exists_strictLocalMin_ray_of_not_mem_stationary`.
* `simplexTeamVarCurve`, `hasDerivWithinAt_simplexTeamVarCurve_zero_of_subset_stationary`,
  `exists_strictLocalMin_simplex_of_subset_compl_stationary`,
  `exists_strictLocalMin_stochastic_of_stationary_eq_singleton`.
* `algorithm_one_converges_to_stationary_or_strictLocalMin`,
  `algoIter_converges_to_stationary_or_strictLocalMin`,
  `algoBenchmarkReward`, `ergodicTwoPlayer_algoIter_nontrivial_convergence`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`),
Section `\label{section_result}`, Theorem 5 (unnumbered theorem at lines 869–873 and proof at
lines 874–948).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

/-! ### 1. Ray, Simplex, and Stochastic-Neighborhood Mixed-Space Optimality -/

section MixedSpaceOptimality

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- **First-order stationarity along 1D rays in $\tilde{\mathcal{U}}_d^{\mathrm{SD}}$:** for every
`d' ∈ stationaryPerturbationSet hU r d`, `mixedTeamVar hU r d d'` has zero right-hand derivative at
`δ = 0`. -/
theorem hasDerivWithinAt_mixedTeamVar_zero_of_mem_stationary {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hd' : d' ∈ stationaryPerturbationSet hU r d) :
    HasDerivWithinAt (mixedTeamVar hU r d d') 0 (Set.Icc 0 1) 0 := by
  have h0 : teamVarDirectionalDeriv r (fun i ↦ (hU i).isUnichain_deterministic (d i)) d' = 0 := by
    rw [← derivWithin_mixedTeamVar_zero hU r d d']
    exact (mem_stationaryPerturbationSet_iff hU r d d').mp hd'
  simpa only [h0] using hasDerivWithinAt_mixedTeamVar_zero hU r d d'

/-- **Strict local minimum along 1D rays in $\mathcal{U}^{\mathrm{SD}} \setminus
\tilde{\mathcal{U}}_d^{\mathrm{SD}}$:** at any Algorithm 1 fixed point `d`, for every
`d' ∉ stationaryPerturbationSet hU r d`, there exists `ε ∈ (0, 1]` such that
`mixedTeamVar hU r d d' 0 < mixedTeamVar hU r d d' δ` for all `δ ∈ (0, ε]`. -/
theorem exists_strictLocalMin_ray_of_not_mem_stationary {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) {d d' : ∀ i, S i → A i}
    (hd : IsAlgoOneStep hU r d d) (hd' : d' ∉ stationaryPerturbationSet hU r d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) ε,
      mixedTeamVar hU r d d' 0 < mixedTeamVar hU r d d' δ := by
  let hPd := fun i ↦ (hU i).isUnichain_deterministic (d i)
  have hpos : 0 < teamVarDirectionalDeriv r hPd d' := by
    rw [← derivWithin_mixedTeamVar_zero hU r d d']
    have hmem : d' ∈ (stationaryPerturbationSet hU r d)ᶜ := hd'
    rwa [compl_stationaryPerturbationSet_eq hU r hd] at hmem
  obtain ⟨K, hK_nn, hK⟩ := exists_quadratic_bound_teamVar_sub hU r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
  let L : ℝ := 2 * ∑ i : ι, (Fintype.card (S i) : ℝ)
  let M : ℝ := K * L ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min 1 (teamVarDirectionalDeriv r hPd d' / (2 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos (mul_pos zero_lt_two hM_pos))
  refine ⟨ε, hε_pos, min_le_left _ _, fun δ ⟨hδ₀, hδε⟩ ↦ ?_⟩
  have hδ₁ : δ ≤ 1 := hδε.trans (min_le_left _ _)
  rw [mixedTeamVar_zero, mixedTeamVar_eq_of_mem_Icc hU r d d' ⟨hδ₀.le, hδ₁⟩]
  have hlin : ∑ i : ι, policyStationary (hPd i) ⬝ᵥ
        playerTeamAdvantage r hPd i (mixedPolicyMatrix (d i) (d' i) δ) =
      δ * teamVarDirectionalDeriv r hPd d' := by
    simp_rw [playerTeamAdvantage_mixedPolicyMatrix, dotProduct_smul, smul_eq_mul,
      ← Finset.mul_sum, teamVarDirectionalDeriv_def]
  have hquad := hK (fun i ↦ mixedPolicyMatrix (d i) (d' i) δ)
    (fun i ↦ isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ₀.le hδ₁)
  rw [hlin] at hquad
  have hdist := policyL1Dist_mixedPolicyMatrix_le d d' δ
  rw [abs_of_pos hδ₀] at hdist
  have hsq : (policyL1Dist (fun i ↦ mixedPolicyMatrix (d i) (d' i) δ)
      (fun i ↦ deterministicPolicyMatrix (d i))) ^ 2 ≤ (L * δ) ^ 2 :=
    pow_le_pow_left₀ (policyL1Dist_nonneg _ _) hdist 2
  have hrem : |teamVar r (fun i ↦ (hU i).isUnichain_stochastic
        (isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ₀.le hδ₁)) -
      teamVar r hPd - δ * teamVarDirectionalDeriv r hPd d'| ≤ M * δ ^ 2 := by
    have h1 : K * (L * δ) ^ 2 ≤ M * δ ^ 2 := by
      dsimp only [M]; nlinarith [sq_nonneg δ]
    exact hquad.trans ((mul_le_mul_of_nonneg_left hsq hK_nn).trans h1)
  have hδM : M * δ ≤ teamVarDirectionalDeriv r hPd d' / 2 := by
    have hle : δ ≤ teamVarDirectionalDeriv r hPd d' / (2 * M) := hδε.trans (min_le_right _ _)
    have h2 : δ * (2 * M) ≤ teamVarDirectionalDeriv r hPd d' :=
      (le_div_iff₀ (mul_pos zero_lt_two hM_pos)).mp hle
    linarith
  have hlow := neg_le_of_abs_le hrem
  nlinarith

/-- Clamped multi-directional mixed-policy team variance curve along weights `δ • α` supported on a
finite subset `F` of $\mathcal{U}^{\mathrm{SD}}$. -/
noncomputable def simplexTeamVarCurve {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i)
    (F : Finset (∀ j, S j → A j)) {α : (∀ j, S j → A j) → ℝ}
    (hα₀ : ∀ d' ∈ F, 0 ≤ α d') (hα₁ : ∑ d' ∈ F, α d' ≤ 1) (δ : ℝ) : ℝ :=
  teamVar r (fun i ↦ (hU i).isUnichain_stochastic
    (isStochasticMatrix_simplexPolicyMatrix d F
      (α := fun d' ↦ max 0 (min 1 δ) * α d')
      (fun d' hd' ↦ mul_nonneg (le_max_left 0 _) (hα₀ d' hd'))
      (by
        rw [← Finset.mul_sum]
        have hsum_nn : 0 ≤ ∑ d' ∈ F, α d' := Finset.sum_nonneg hα₀
        have hcl_le : max 0 (min 1 δ) ≤ 1 := max_le zero_le_one (min_le_left 1 δ)
        nlinarith) i))

lemma simplexTeamVarCurve_def {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d : ∀ i, S i → A i)
    (F : Finset (∀ j, S j → A j)) {α : (∀ j, S j → A j) → ℝ}
    (hα₀ : ∀ d' ∈ F, 0 ≤ α d') (hα₁ : ∑ d' ∈ F, α d' ≤ 1) (δ : ℝ) :
    simplexTeamVarCurve hU r d F hα₀ hα₁ δ =
      teamVar r (fun i ↦ (hU i).isUnichain_stochastic
        (isStochasticMatrix_simplexPolicyMatrix d F
          (α := fun d' ↦ max 0 (min 1 δ) * α d')
          (fun d' hd' ↦ mul_nonneg (le_max_left 0 _) (hα₀ d' hd'))
          (by
            rw [← Finset.mul_sum]
            have hsum_nn : 0 ≤ ∑ d' ∈ F, α d' := Finset.sum_nonneg hα₀
            have hcl_le : max 0 (min 1 δ) ≤ 1 := max_le zero_le_one (min_le_left 1 δ)
            nlinarith) i)) := by rfl

/-- **First-order stationarity on the mixed policy space spanned by
$\tilde{\mathcal{U}}_d^{\mathrm{SD}}$:** along every convex combination `α` supported on a finite
subset `F ⊆ stationaryPerturbationSet hU r d`, `simplexTeamVarCurve` has zero derivative at `δ = 0`.
-/
theorem hasDerivWithinAt_simplexTeamVarCurve_zero_of_subset_stationary
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    (d : ∀ i, S i → A i) (F : Finset (∀ j, S j → A j))
    (hF : (F : Set (∀ j, S j → A j)) ⊆ stationaryPerturbationSet hU r d)
    {α : (∀ j, S j → A j) → ℝ} (hα₀ : ∀ d' ∈ F, 0 ≤ α d') (hα₁ : ∑ d' ∈ F, α d' ≤ 1) :
    HasDerivWithinAt (simplexTeamVarCurve hU r d F hα₀ hα₁) 0 (Set.Icc 0 1) 0 := by
  let hPd := fun i ↦ (hU i).isUnichain_deterministic (d i)
  obtain ⟨K, hK_nn, hK⟩ := exists_quadratic_bound_teamVar_sub hU r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
  let L : ℝ := 2 * ∑ i : ι, (Fintype.card (S i) : ℝ)
  rw [hasDerivWithinAt_iff_tendsto]
  have hzero_at_0 : simplexTeamVarCurve hU r d F hα₀ hα₁ 0 = teamVar r hPd := by
    dsimp only [simplexTeamVarCurve]
    have h0 : (fun i ↦ simplexPolicyMatrix d F (fun d' ↦ max 0 (min 1 (0 : ℝ)) * α d') i) =
        (fun i ↦ deterministicPolicyMatrix (d i)) :=
      funext fun i ↦ Matrix.ext fun s a ↦ by simp [simplexPolicyMatrix_def]
    simp only [h0]
  have hbound : ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0,
      ‖δ - 0‖⁻¹ * ‖simplexTeamVarCurve hU r d F hα₀ hα₁ δ -
        simplexTeamVarCurve hU r d F hα₀ hα₁ 0 - (δ - 0) • (0 : ℝ)‖ ≤
        (K * L ^ 2) * ‖δ‖ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, hzero_at_0]
    by_cases hδ0 : δ = 0
    · subst hδ0; rw [hzero_at_0]; simp
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ0)
      have hcl : max 0 (min 1 δ) = δ := by rw [min_eq_right hδ.2, max_eq_right hδ.1]
      let β : (∀ j, S j → A j) → ℝ := fun d' ↦ max 0 (min 1 δ) * α d'
      have hβ₀ : ∀ d' ∈ F, 0 ≤ β d' := fun d' hd' ↦
        mul_nonneg (le_max_left 0 _) (hα₀ d' hd')
      have hlin0 : ∑ i : ι, policyStationary (hPd i) ⬝ᵥ
          playerTeamAdvantage r hPd i (simplexPolicyMatrix d F β i) = 0 := by
        simp_rw [playerTeamAdvantage_simplexPolicyMatrix, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun d' hd'_mem ↦ ?_
        simp_rw [← Finset.mul_sum, ← teamVarDirectionalDeriv_def]
        have hd'_stat : teamVarDirectionalDeriv r hPd d' = 0 := by
          rw [← derivWithin_mixedTeamVar_zero hU r d d']
          exact (mem_stationaryPerturbationSet_iff hU r d d').mp (hF hd'_mem)
        rw [hd'_stat, mul_zero]
      have hquad := hK (simplexPolicyMatrix d F β)
        (fun i ↦ isStochasticMatrix_simplexPolicyMatrix d F hβ₀ (by
          dsimp only [β]; rw [hcl, ← Finset.mul_sum]
          nlinarith [Finset.sum_nonneg hα₀, hδ.2]) i)
      rw [hlin0, sub_zero] at hquad
      have hdist : policyL1Dist (simplexPolicyMatrix d F β)
          (fun i ↦ deterministicPolicyMatrix (d i)) ≤ L * δ := by
        refine (policyL1Dist_simplexPolicyMatrix_le d F hβ₀).trans ?_
        dsimp only [β, L]
        rw [hcl, ← Finset.mul_sum]
        have hL_nn : 0 ≤ 2 * ∑ i : ι, (Fintype.card (S i) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ_pos.le hα₁) hL_nn
      have hsq : (policyL1Dist (simplexPolicyMatrix d F β)
          (fun i ↦ deterministicPolicyMatrix (d i))) ^ 2 ≤ (L * δ) ^ 2 :=
        pow_le_pow_left₀ (policyL1Dist_nonneg _ _) hdist 2
      have hrem : |simplexTeamVarCurve hU r d F hα₀ hα₁ δ - teamVar r hPd| ≤
          (K * L ^ 2) * δ ^ 2 :=
        hquad.trans ((mul_le_mul_of_nonneg_left hsq hK_nn).trans_eq (by ring))
      rw [abs_of_pos hδ_pos]
      calc δ⁻¹ * |simplexTeamVarCurve hU r d F hα₀ hα₁ δ - teamVar r hPd|
          ≤ δ⁻¹ * ((K * L ^ 2) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hδ_pos.le)
        _ = (K * L ^ 2) * δ := by field_simp [hδ_pos.ne']
  have hlim0 : Tendsto (fun δ : ℝ ↦ (K * L ^ 2) * ‖δ‖) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ (K * L ^ 2) * ‖δ‖) :=
      continuous_const.mul continuous_norm
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound hlim0

/-- **Uniform strict local minimum on the mixed policy simplex spanned by
$\mathcal{U}^{\mathrm{SD}} \setminus \tilde{\mathcal{U}}_d^{\mathrm{SD}}$:** at any Algorithm 1
fixed point `d`, for any finite subset `F ⊆ (stationaryPerturbationSet hU r d)ᶜ`, there exists a
uniform radius `ε ∈ (0, 1]` such that every nonzero convex perturbation `α` supported on `F` with
`∑ d' ∈ F, α d' ≤ ε` strictly increases `teamVar`. -/
theorem exists_strictLocalMin_simplex_of_subset_compl_stationary
    {P : ∀ i, S i → A i → S i → ℝ} (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i} (hd : IsAlgoOneStep hU r d d)
    (F : Finset (∀ j, S j → A j))
    (hF : (F : Set (∀ j, S j → A j)) ⊆ (stationaryPerturbationSet hU r d)ᶜ) :
    ∃ (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1), ∀ (α : (∀ j, S j → A j) → ℝ)
      (hα₀ : ∀ d' ∈ F, 0 ≤ α d') (_ : 0 < ∑ d' ∈ F, α d') (hα_le : ∑ d' ∈ F, α d' ≤ ε),
      teamVar r (fun i ↦ (hU i).isUnichain_deterministic (d i)) <
        teamVar r (fun i ↦ (hU i).isUnichain_stochastic
          (isStochasticMatrix_simplexPolicyMatrix d F hα₀ (hα_le.trans hε.2) i)) := by
  by_cases hF_empty : F = ∅
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun α _ hpos _ ↦ ?_⟩
    subst hF_empty; simp at hpos
  · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
    let hPd := fun i ↦ (hU i).isUnichain_deterministic (d i)
    have hD_pos : ∀ d' ∈ F, 0 < teamVarDirectionalDeriv r hPd d' := fun d' hd' ↦ by
      rw [← derivWithin_mixedTeamVar_zero hU r d d']
      have hmem := hF hd'
      rwa [compl_stationaryPerturbationSet_eq hU r hd] at hmem
    let c_min : ℝ := F.inf' hF_ne (teamVarDirectionalDeriv r hPd)
    have hc_pos : 0 < c_min := (Finset.lt_inf'_iff hF_ne).mpr hD_pos
    obtain ⟨K, hK_nn, hK⟩ := exists_quadratic_bound_teamVar_sub hU r
      (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
    let L : ℝ := 2 * ∑ i : ι, (Fintype.card (S i) : ℝ)
    let M : ℝ := K * L ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := min 1 (c_min / (2 * M))
    have hε : ε ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_min zero_lt_one (div_pos hc_pos (mul_pos zero_lt_two hM_pos)), min_le_left _ _⟩
    refine ⟨ε, hε, fun α hα₀ hpos hα_le ↦ ?_⟩
    let Sα : ℝ := ∑ d' ∈ F, α d'
    have hlin_eq : ∑ i : ι, policyStationary (hPd i) ⬝ᵥ
          playerTeamAdvantage r hPd i (simplexPolicyMatrix d F α i) =
        ∑ d' ∈ F, α d' * teamVarDirectionalDeriv r hPd d' := by
      simp_rw [playerTeamAdvantage_simplexPolicyMatrix, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d' _ ↦ by
        rw [← Finset.mul_sum, teamVarDirectionalDeriv_def]
    have hlin_ge : c_min * Sα ≤ ∑ d' ∈ F, α d' * teamVarDirectionalDeriv r hPd d' := by
      dsimp only [Sα]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d' hd' ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hd') (hα₀ d' hd')
    have hquad := hK (simplexPolicyMatrix d F α)
      (fun i ↦ isStochasticMatrix_simplexPolicyMatrix d F hα₀ (hα_le.trans hε.2) i)
    rw [hlin_eq] at hquad
    have hdist := policyL1Dist_simplexPolicyMatrix_le d F hα₀
    have hsq : (policyL1Dist (simplexPolicyMatrix d F α)
        (fun i ↦ deterministicPolicyMatrix (d i))) ^ 2 ≤ (L * Sα) ^ 2 :=
      pow_le_pow_left₀ (policyL1Dist_nonneg _ _) hdist 2
    have hrem : |teamVar r (fun i ↦ (hU i).isUnichain_stochastic
          (isStochasticMatrix_simplexPolicyMatrix d F hα₀ (hα_le.trans hε.2) i)) -
        teamVar r hPd - ∑ d' ∈ F, α d' * teamVarDirectionalDeriv r hPd d'| ≤ M * Sα ^ 2 := by
      have h1 : K * (L * Sα) ^ 2 ≤ M * Sα ^ 2 := by
        dsimp only [M]; nlinarith [sq_nonneg Sα]
      exact hquad.trans ((mul_le_mul_of_nonneg_left hsq hK_nn).trans h1)
    have hSαM : M * Sα ≤ c_min / 2 := by
      have hle : Sα ≤ c_min / (2 * M) := hα_le.trans (min_le_right _ _)
      have h2 : Sα * (2 * M) ≤ c_min :=
        (le_div_iff₀ (mul_pos zero_lt_two hM_pos)).mp hle
      linarith
    have hlow := neg_le_of_abs_le hrem
    change 0 < Sα at hpos
    nlinarith

/-- **Global $\mathcal{U}^{\mathrm{SR}}$ strict local minimum when
$\tilde{\mathcal{U}}_d^{\mathrm{SD}} = \{d\}$:** in finite ergodic MDPs, if `d` is a fixed point of
Algorithm 1 whose zero-derivative deterministic perturbation set is the singleton `{d}`, then `d`
is a strict local minimum in an $L^1$ neighborhood of the entire stationary randomized policy space
$\mathcal{U}^{\mathrm{SR}}$. -/
theorem exists_strictLocalMin_stochastic_of_stationary_eq_singleton [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {d : ∀ i, S i → A i} (hd : IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r d d)
    (hsing : stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r d = {d}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (π' : ∀ i, Matrix (S i) (A i) ℝ) (hπ' : ∀ i, IsStochasticMatrix (π' i)),
      π' ≠ (fun i ↦ deterministicPolicyMatrix (d i)) →
      policyL1Dist π' (fun i ↦ deterministicPolicyMatrix (d i)) ≤ ε →
      teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (d i)) <
        teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_stochastic (hπ' i)) := by
  classical
  let hU := fun j ↦ (hE j).isUnichainMDP
  let hPd := fun j ↦ (hU j).isUnichain_deterministic (d j)
  have hgap_pos : ∀ (i : ι) (s : S i) (a : A i), a ≠ d i s →
      0 < policyStationary (hPd i) s *
        (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s)) := by
    intro i s a hne
    refine mul_pos ((hE i).policyStationary_deterministic_pos (d i) s) ?_
    have hge : algoActionObj r hPd i s (d i s) ≤ algoActionObj r hPd i s a :=
      ((isAlgoOneStep_iff hU r d d).mp hd).1 i s a
    refine lt_of_le_of_ne (sub_nonneg.mpr hge) fun heq ↦ hne ?_
    let d' : ∀ j, S j → A j := Function.update d i (Function.update (d i) s a)
    have hd'_mem : d' ∈ stationaryPerturbationSet hU r d := by
      rw [mem_stationaryPerturbationSet_iff_teamDetAdvantage_eq_zero hE r hd]
      intro j s'
      dsimp only [d']
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, teamDetAdvantage_eq_algoActionObj_sub]
        by_cases hs' : s' = s
        · subst hs'; rw [Function.update_self]; linarith
        · rw [Function.update_of_ne hs']; ring
      · rw [Function.update_of_ne hj, teamDetAdvantage_self, Pi.zero_apply]
    rw [hsing, Set.mem_singleton_iff] at hd'_mem
    have hval := congr_fun (congr_fun hd'_mem i) s
    simpa only [d', Function.update_self] using hval
  let Off := Σ (i : ι) (s : S i), {a : A i // a ≠ d i s}
  by_cases hOff : Nonempty Off
  · have : Nonempty Off := hOff
    let gapFn : Off → ℝ := fun ⟨i, s, ⟨a, _⟩⟩ ↦
      policyStationary (hPd i) s *
        (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s))
    let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty gapFn
    have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ⟨i, s, ⟨a, ha⟩⟩ _ ↦
      hgap_pos i s a ha
    obtain ⟨K, hK_nn, hK⟩ := exists_quadratic_bound_teamVar_sub hU r
      (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
    let M : ℝ := K + 1
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := c₀ / (4 * M)
    have hε_pos : 0 < ε := div_pos hc₀ (by positivity)
    refine ⟨ε, hε_pos, fun π' hπ' hne hdist_le ↦ ?_⟩
    let D := policyL1Dist π' (fun i ↦ deterministicPolicyMatrix (d i))
    have hD_pos : 0 < D := lt_of_le_of_ne (policyL1Dist_nonneg _ _)
      fun h0 ↦ hne (policyL1Dist_eq_zero_iff.mp h0.symm)
    have hadv_row (i : ι) (s : S i) :
        playerTeamAdvantage r hPd i (π' i) s =
          ∑ a ∈ Finset.univ.erase (d i s),
            π' i s a * (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s)) := by
      have hsum1 := (hπ' i).2 s
      have hexp : playerTeamAdvantage r hPd i (π' i) s =
          (∑ a : A i, π' i s a * algoActionObj r hPd i s a) -
            algoActionObj r hPd i s (d i s) := by
        rw [playerTeamAdvantage_apply, Matrix.sub_mulVec, Pi.sub_apply,
          mulVec_deterministicPolicyMatrix_apply, mdpPolicyCost_deterministicPolicyMatrix]
        simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_apply,
          mdpPolicyCost_apply, algoActionObj_apply]
        have hswap : ∑ s' : S i, (∑ a : A i, P i s a s' * π' i s a) *
              teamPlayerPotential r hPd i s' =
            ∑ a : A i, π' i s a * ∑ s' : S i, P i s a s' * teamPlayerPotential r hPd i s' := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
        rw [hswap]
        have hadd : ∑ a : A i, π' i s a *
              ((r i s a - teamMean r hPd) ^ 2 +
                ∑ s' : S i, P i s a s' * teamPlayerPotential r hPd i s') =
            (∑ a : A i, (r i s a - teamMean r hPd) ^ 2 * π' i s a) +
              ∑ a : A i, π' i s a *
                ∑ s' : S i, P i s a s' * teamPlayerPotential r hPd i s' := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        linarith
      calc playerTeamAdvantage r hPd i (π' i) s
          = (∑ a : A i, π' i s a * algoActionObj r hPd i s a) -
              ∑ a : A i, π' i s a * algoActionObj r hPd i s (d i s) := by
            rw [hexp, ← Finset.sum_mul, hsum1, one_mul]
        _ = ∑ a : A i, π' i s a *
              (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm
        _ = ∑ a ∈ Finset.univ.erase (d i s), π' i s a *
              (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (d i s)), sub_self, mul_zero, zero_add]
    have hl1_row (i : ι) (s : S i) :
        ∑ a : A i, |π' i s a - deterministicPolicyMatrix (d i) s a| =
          2 * ∑ a ∈ Finset.univ.erase (d i s), π' i s a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (d i s))]
      have hdiag : |π' i s (d i s) - deterministicPolicyMatrix (d i) s (d i s)| =
          1 - π' i s (d i s) := by
        have hle1 : π' i s (d i s) ≤ 1 :=
          le_trans (Finset.single_le_sum (fun a _ ↦ (hπ' i).1 s a) (Finset.mem_univ _))
            ((hπ' i).2 s).le
        simp only [deterministicPolicyMatrix_apply, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hoff : ∑ a ∈ Finset.univ.erase (d i s),
            |π' i s a - deterministicPolicyMatrix (d i) s a| =
          ∑ a ∈ Finset.univ.erase (d i s), π' i s a :=
        Finset.sum_congr rfl fun a ha ↦ by
          have hne_a : d i s ≠ a := (Finset.ne_of_mem_erase ha).symm
          rw [deterministicPolicyMatrix_apply]
          split_ifs with hda
          · exact (hne_a hda).elim
          · rw [sub_zero, abs_of_nonneg ((hπ' i).1 s a)]
      have h1 : 1 - π' i s (d i s) = ∑ a ∈ Finset.univ.erase (d i s), π' i s a := by
        have htot := (hπ' i).2 s
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (d i s))] at htot
        linarith
      rw [hdiag, hoff, h1]; ring
    have hlin_ge : (c₀ / 2) * D ≤ ∑ i : ι, policyStationary (hPd i) ⬝ᵥ
        playerTeamAdvantage r hPd i (π' i) := by
      have hD_eq : D = 2 * ∑ i : ι, ∑ s : S i, ∑ a ∈ Finset.univ.erase (d i s), π' i s a := by
        dsimp only [D]
        rw [policyL1Dist_def]
        simp_rw [hl1_row, ← Finset.mul_sum]
      rw [hD_eq]
      have hcancel : (c₀ / 2) *
          (2 * ∑ i : ι, ∑ s : S i, ∑ a ∈ Finset.univ.erase (d i s), π' i s a) =
          ∑ i : ι, ∑ s : S i, ∑ a ∈ Finset.univ.erase (d i s), c₀ * π' i s a := by
        simp_rw [← Finset.mul_sum]; ring
      rw [hcancel]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [dotProduct, hadv_row, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a ha ↦ ?_
      have hne_a : a ≠ d i s := Finset.ne_of_mem_erase ha
      have hle_c₀ : c₀ ≤ policyStationary (hPd i) s *
          (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s)) :=
        Finset.inf'_le gapFn (Finset.mem_univ ⟨i, s, ⟨a, hne_a⟩⟩)
      have hrew : policyStationary (hPd i) s *
          (π' i s a * (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s))) =
          (policyStationary (hPd i) s *
            (algoActionObj r hPd i s a - algoActionObj r hPd i s (d i s))) * π' i s a := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hle_c₀ ((hπ' i).1 s a)
    have hquad := hK π' hπ'
    have hrem : |teamVar r (fun i ↦ (hU i).isUnichain_stochastic (hπ' i)) - teamVar r hPd -
        ∑ i : ι, policyStationary (hPd i) ⬝ᵥ playerTeamAdvantage r hPd i (π' i)| ≤ M * D ^ 2 := by
      refine hquad.trans ?_
      dsimp only [M, D]; nlinarith [sq_nonneg D]
    have hMD : M * D ≤ c₀ / 4 := by
      have h2 : D * (4 * M) ≤ c₀ := (le_div_iff₀ (by positivity)).mp hdist_le
      linarith
    have hlow := neg_le_of_abs_le hrem
    nlinarith
  · refine ⟨1, zero_lt_one, fun π' hπ' hne _ ↦ (hne ?_).elim⟩
    refine funext fun i ↦ Matrix.ext fun s a ↦ ?_
    have ha_eq : a = d i s := by
      by_contra hne_a
      exact hOff ⟨⟨i, s, ⟨a, hne_a⟩⟩⟩
    subst ha_eq
    have htot := (hπ' i).2 s
    rw [Finset.sum_eq_single (d i s)
      (fun b _ hb ↦ (hOff ⟨⟨i, s, ⟨b, hb⟩⟩⟩).elim)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at htot
    rw [htot]
    simp

end MixedSpaceOptimality

/-! ### 2. Theorem 5 Synthesis -/

section TheoremFive

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- **Theorem 5 (Decentralized Algorithm 1 finite-step convergence and mixed-policy optimality
characterization, lines 869–948):** for any Algorithm 1 trajectory `u` in finite ergodic MDPs,
there exists a finite stopping step `L` at which Algorithm 1 halts at `u* = u L` after strictly
reducing `teamVar` at every prior step, and `u*` satisfies:
1. the elementwise optimality inequality `\label{eq29}` and directional derivative nonnegativity
   `\label{eq30}` against every deterministic profile `d'`,
2. **first-order stationarity** (`HasDerivWithinAt ... 0`) along every ray and every convex-simplex
   curve spanned by $F \subseteq \tilde{\mathcal{U}}_{u^*}^{\mathrm{SD}}$, and
3. **strict local optimality** along every ray and uniformly on every convex simplex spanned by
   $F \subseteq \mathcal{U}^{\mathrm{SD}} \setminus \tilde{\mathcal{U}}_{u^*}^{\mathrm{SD}}$. -/
theorem algorithm_one_converges_to_stationary_or_strictLocalMin [∀ i, Nonempty (S i)]
    {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i)) (r : ∀ i, S i → A i → ℝ)
    {u : ℕ → ∀ i, S i → A i}
    (hu : IsAlgoOneTrajectory (fun j ↦ (hE j).isUnichainMDP) r u) :
    ∃ L : ℕ,
      (∀ l < L,
        teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u (l + 1) i)) <
          teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u l i))) ∧
      (∀ m : ℕ, L ≤ m → u m = u L) ∧
      IsAlgoOneStep (fun j ↦ (hE j).isUnichainMDP) r (u L) (u L) ∧
      (∀ d' : ∀ i, S i → A i,
        0 ≤ derivWithin (mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r (u L) d')
          (Set.Icc 0 1) 0) ∧
      ((stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r (u L))ᶜ =
        {d' | 0 < derivWithin (mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r (u L) d')
          (Set.Icc 0 1) 0}) ∧
      (∀ d' ∈ stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r (u L),
        HasDerivWithinAt (mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r (u L) d')
          0 (Set.Icc 0 1) 0) ∧
      (∀ (F : Finset (∀ j, S j → A j)),
        (F : Set (∀ j, S j → A j)) ⊆
          stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r (u L) →
        ∀ {α : (∀ j, S j → A j) → ℝ} (hα₀ : ∀ d' ∈ F, 0 ≤ α d') (hα₁ : ∑ d' ∈ F, α d' ≤ 1),
          HasDerivWithinAt
            (simplexTeamVarCurve (fun j ↦ (hE j).isUnichainMDP) r (u L) F hα₀ hα₁)
            0 (Set.Icc 0 1) 0) ∧
      (∀ d' ∉ stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r (u L),
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) ε,
          mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r (u L) d' 0 <
            mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r (u L) d' δ) ∧
      (∀ (F : Finset (∀ j, S j → A j)),
        (F : Set (∀ j, S j → A j)) ⊆
          (stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r (u L))ᶜ →
        ∃ (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1), ∀ (α : (∀ j, S j → A j) → ℝ)
          (hα₀ : ∀ d' ∈ F, 0 ≤ α d') (_ : 0 < ∑ d' ∈ F, α d') (hα_le : ∑ d' ∈ F, α d' ≤ ε),
          teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic (u L i)) <
            teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_stochastic
              (isStochasticMatrix_simplexPolicyMatrix (u L) F hα₀ (hα_le.trans hε.2) i))) := by
  let hU := fun j ↦ (hE j).isUnichainMDP
  obtain ⟨L, hlt, habs, hfix⟩ := exists_stop_of_isAlgoOneTrajectory hE r hu
  exact ⟨L, hlt, habs, hfix,
    derivWithin_mixedTeamVar_zero_nonneg hU r hfix,
    compl_stationaryPerturbationSet_eq hU r hfix,
    fun d' hd' ↦ hasDerivWithinAt_mixedTeamVar_zero_of_mem_stationary hU r hd',
    fun F hF _ hα₀ hα₁ ↦
      hasDerivWithinAt_simplexTeamVarCurve_zero_of_subset_stationary hU r (u L) F hF hα₀ hα₁,
    fun d' hd' ↦ exists_strictLocalMin_ray_of_not_mem_stationary hU r hfix hd',
    fun F hF ↦ exists_strictLocalMin_simplex_of_subset_compl_stationary hU r hfix F hF⟩

/-- Unconditional instantiation of Theorem 5 on the canonical Algorithm 1 iterate sequence
`algoIter` starting from any initial stationary deterministic policy `d₀`. -/
theorem algoIter_converges_to_stationary_or_strictLocalMin [∀ i, Nonempty (S i)]
    [∀ i, Nonempty (A i)] {P : ∀ i, S i → A i → S i → ℝ} (hE : ∀ i, IsErgodicMDP (P i))
    (r : ∀ i, S i → A i → ℝ) (d₀ : ∀ i, S i → A i) :
    ∃ L : ℕ,
      (∀ l < L,
        teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic
            (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ (l + 1) i)) <
          teamVar r (fun i ↦ ((hE i).isUnichainMDP).isUnichain_deterministic
            (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ l i))) ∧
      (∀ m : ℕ, L ≤ m →
        algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ m =
          algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L) ∧
      algoOneStep (fun j ↦ (hE j).isUnichainMDP) r
        (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L) =
          algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L ∧
      (∀ d' : ∀ i, S i → A i,
        0 ≤ derivWithin (mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r
          (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L) d') (Set.Icc 0 1) 0) ∧
      (∀ d' ∈ stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r
          (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L),
        HasDerivWithinAt (mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r
          (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L) d') 0 (Set.Icc 0 1) 0) ∧
      (∀ d' ∉ stationaryPerturbationSet (fun j ↦ (hE j).isUnichainMDP) r
          (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L),
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) ε,
          mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r
            (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L) d' 0 <
              mixedTeamVar (fun j ↦ (hE j).isUnichainMDP) r
                (algoIter (fun j ↦ (hE j).isUnichainMDP) r d₀ L) d' δ) := by
  let hU := fun j ↦ (hE j).isUnichainMDP
  obtain ⟨L, hlt, habs, hfix, hnn, _, hstat, _, hmin, _⟩ :=
    algorithm_one_converges_to_stationary_or_strictLocalMin hE r
      (isAlgoOneTrajectory_algoIter hU r d₀)
  exact ⟨L, hlt, habs, (algoOneStep_eq_self_iff hU r _).mpr hfix, hnn, hstat, hmin⟩

end TheoremFive

/-! ### 3. Intended-Domain Non-Vacuity Benchmark for Algorithm 1 and Theorem 5 -/

section TheoremFiveBenchmark

/-- Concrete non-constant two-player reward profile on `Fin 2 × Bool` paired with
`fun _ : Fin 2 ↦ ergodicTwoStateMDP` to witness strict Algorithm 1 descent (`0 < L < 16`) and
Theorem 5 convergence. -/
noncomputable def algoBenchmarkReward (i : Fin 2) (s : Fin 2) (a : Bool) : ℝ :=
  if i = 0 then (if a then (if s = 0 then 1 else 3) else (if s = 0 then 0 else 2))
  else (if s = 0 then 1 else 0)

lemma algoBenchmarkReward_def (i : Fin 2) (s : Fin 2) (a : Bool) :
    algoBenchmarkReward i s a =
      if i = 0 then (if a then (if s = 0 then 1 else 3) else (if s = 0 then 0 else 2))
      else (if s = 0 then 1 else 0) := by rfl

@[simp, grind =]
lemma algoBenchmarkReward_apply (i : Fin 2) (s : Fin 2) (a : Bool) :
    algoBenchmarkReward i s a =
      if i = 0 then (if a then (if s = 0 then 1 else 3) else (if s = 0 then 0 else 2))
      else (if s = 0 then 1 else 0) := by rfl

private lemma policyStationary_ergodicTwoStateMDP_const (b : Bool) :
    policyStationary
      ((isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP).isUnichain_deterministic
        (fun _ ↦ b)) = fun _ ↦ (1 / 2 : ℝ) := by
  symm
  refine eq_policyStationary _
    (isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩) ?_
  rw [isStationaryMeasure_iff]; ext s'
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, ergodicTwoStateMDP_apply]
  cases b <;> fin_cases s' <;> norm_num

/-- Intended-domain joint non-vacuity of Algorithm 1 and Theorem 5 on the concrete two-player
(`|ι| = 2`), two-state (`|S_i| = 2`), two-action (`|A_i| = 2`), strictly ergodic stochastic game
`(fun _ : Fin 2 ↦ ergodicTwoStateMDP, algoBenchmarkReward)` initialized at
`d₁ j _ := decide (j = 0)`: Algorithm 1 performs at least one strict variance-reducing update
(`0 < L` and `L < 16`) before halting at a fixed point `u L` satisfying Theorem 5's mixed-policy
stationarity and strict local optimality conditions. -/
theorem ergodicTwoPlayer_algoIter_nontrivial_convergence :
    ∃ L : ℕ, 0 < L ∧ L < 16 ∧
      (∀ l < L,
        teamVar algoBenchmarkReward
          (fun i ↦ (isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP).isUnichain_deterministic
            (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
              algoBenchmarkReward (fun j _ ↦ decide (j = 0)) (l + 1) i)) <
        teamVar algoBenchmarkReward
          (fun i ↦ (isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP).isUnichain_deterministic
            (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
              algoBenchmarkReward (fun j _ ↦ decide (j = 0)) l i))) ∧
      algoOneStep (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
        algoBenchmarkReward
        (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
          algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L) =
        algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
          algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L ∧
      (∀ d' ∈ stationaryPerturbationSet
          (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
          algoBenchmarkReward
          (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
            algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L),
        HasDerivWithinAt
          (mixedTeamVar (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
            algoBenchmarkReward
            (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
              algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L) d') 0 (Set.Icc 0 1) 0) ∧
      (∀ d' ∉ stationaryPerturbationSet
          (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
          algoBenchmarkReward
          (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
            algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L),
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) ε,
          mixedTeamVar (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
            algoBenchmarkReward
            (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
              algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L) d' 0 <
          mixedTeamVar (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
            algoBenchmarkReward
            (algoIter (fun _ : Fin 2 ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP)
              algoBenchmarkReward (fun j _ ↦ decide (j = 0)) L) d' δ) := by
  let hE : ∀ _ : Fin 2, IsErgodicMDP ergodicTwoStateMDP :=
    fun _ ↦ isErgodicMDP_ergodicTwoStateMDP.2.2
  let hU : ∀ _ : Fin 2, IsUnichainMDP ergodicTwoStateMDP :=
    fun _ ↦ isErgodicMDP_ergodicTwoStateMDP.2.2.isUnichainMDP
  let d₀ : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
  let d₁ : Fin 2 → Fin 2 → Bool := fun j _ ↦ decide (j = 0)
  let u := algoIter hU algoBenchmarkReward d₁
  have hnot_fix : ¬ IsAlgoOneStep hU algoBenchmarkReward d₁ d₁ := by
    intro hfix
    have hnn := (isAlgoOneStep_self_iff_teamDetAdvantage_nonneg hU
      algoBenchmarkReward d₁).mp hfix 0 (d₀ 0)
    let hPd₁ := fun j ↦ (hU j).isUnichain_deterministic (d₁ j)
    let hPd₀ := (hU 0).isUnichain_deterministic (d₀ 0)
    have hdot_nn : 0 ≤ policyStationary hPd₀ ⬝ᵥ
        teamDetAdvantage algoBenchmarkReward hPd₁ 0 (d₀ 0) :=
      Finset.sum_nonneg fun s _ ↦
        mul_nonneg ((isProbDist_policyStationary hPd₀).1 s) (hnn s)
    rw [← playerPseudoVar_teamMean_deterministic_sub_eq_dotProduct
      algoBenchmarkReward hPd₁ 0 hPd₀] at hdot_nn
    have hstat0 : policyStationary hPd₀ = fun _ ↦ (1 / 2 : ℝ) :=
      policyStationary_ergodicTwoStateMDP_const false
    have hstat10 : policyStationary (hPd₁ 0) = fun _ ↦ (1 / 2 : ℝ) :=
      policyStationary_ergodicTwoStateMDP_const true
    have hval : playerPseudoVar (algoBenchmarkReward 0) hPd₀
          (teamMean algoBenchmarkReward hPd₁) -
        playerPseudoVar (algoBenchmarkReward 0) (hPd₁ 0)
          (teamMean algoBenchmarkReward hPd₁) = -1 / 2 := by
      simp only [playerPseudoVar_apply, teamMean_def, playerMean_def,
        policyAverageCost_deterministic, Fin.sum_univ_two, Fintype.card_fin,
        hstat0, hstat10, algoBenchmarkReward_apply]
      norm_num [d₀, d₁]
    linarith
  obtain ⟨L, hL_card, hlt, _, hfix⟩ := exists_stop_lt_card_of_isAlgoOneTrajectory hE
    algoBenchmarkReward (isAlgoOneTrajectory_algoIter hU algoBenchmarkReward d₁)
  have hL_pos : 0 < L := by
    refine Nat.pos_of_ne_zero fun hL0 ↦ hnot_fix ?_
    simpa only [u, hL0, algoIter_zero] using hfix
  have hcard16 : Fintype.card (Fin 2 → Fin 2 → Bool) = 16 := by decide
  rw [hcard16] at hL_card
  exact ⟨L, hL_pos, hL_card, hlt,
    (algoOneStep_eq_self_iff hU algoBenchmarkReward (u L)).mpr hfix,
    fun d' hd' ↦ hasDerivWithinAt_mixedTeamVar_zero_of_mem_stationary hU
      algoBenchmarkReward hd',
    fun d' hd' ↦ exists_strictLocalMin_ray_of_not_mem_stationary hU
      algoBenchmarkReward hfix hd'⟩

end TheoremFiveBenchmark

end Papers.arxiv_2507_22335
