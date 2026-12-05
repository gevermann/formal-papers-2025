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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_22335.PolicyPerturbation
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Team Variance Directional Derivative Formula and Mixed-Simplex Perturbations

Team variance directional derivative formula and multi-directional
convex-simplex policy perturbations for Li Xia's preprint *Team Variance Optimization of $n$-Player
Stochastic Games with Separately Controlled Chains* (`arXiv:2507.22335v1`), proved under standard
Lean axioms:

1. **Team variance directional derivative**: `teamVarDirectionalDeriv`
   ($\nabla_{u \to u'} J^u_\sigma$), expanded matrix-vector identity
   `teamVarDirectionalDeriv_eq_sum`, right-hand differentiability
   `hasDerivWithinAt_mixedTeamVar_zero`, and derivative evaluation `derivWithin_mixedTeamVar_zero`
   on `Set.Icc 0 1` at $\delta = 0$.
2. **Multi-directional mixed-simplex perturbations**: `simplexPolicyMatrix` over any finite subset
   `F` of deterministic policy profiles, row-stochasticity `isStochasticMatrix_simplexPolicyMatrix`,
   advantage linearity `playerTeamAdvantage_simplexPolicyMatrix`, and $L^1$ norm bound
   `policyL1Dist_simplexPolicyMatrix_le`.

## Main declarations

* `teamVarDirectionalDeriv`, `teamVarDirectionalDeriv_eq_sum`,
  `hasDerivWithinAt_mixedTeamVar_zero`, `derivWithin_mixedTeamVar_zero`.
* `simplexPolicyMatrix`, `isStochasticMatrix_simplexPolicyMatrix`,
  `playerTeamAdvantage_simplexPolicyMatrix`, `policyL1Dist_simplexPolicyMatrix_le`.

## Source correspondence

Corresponds to `TeamVarianceGame_v3.tex` (`arXiv:2507.22335v1`),
Section `\label{section_result}` (lines 885–906):
* `\label{eq_derivvar}`: `teamVarDirectionalDeriv`, `teamVarDirectionalDeriv_eq_sum`,
  `hasDerivWithinAt_mixedTeamVar_zero`, `derivWithin_mixedTeamVar_zero`.
* Mixed policy simplex span (lines 942–947): `simplexPolicyMatrix`,
  `isStochasticMatrix_simplexPolicyMatrix`, `playerTeamAdvantage_simplexPolicyMatrix`,
  `policyL1Dist_simplexPolicyMatrix_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22335

open Filter Finset Matrix ProbabilityTheory Topology
open scoped BigOperators Topology

/-! ### 1. Team Variance Directional Derivative Formula -/

section DirectionalDeriv

variable {ι : Type*} [Fintype ι] {S A : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]

/-- Directional derivative $\nabla_{d \to d'} J^d_\sigma = \sum_i \bm{\pi}_i^{d_i} \cdot
\mathrm{teamDetAdvantage}_i^d(d'_i)$ of team variance from `d` toward `d'`.
-/
noncomputable def teamVarDirectionalDeriv {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (d' : ∀ i, S i → A i) : ℝ :=
  ∑ i : ι, policyStationary (hPd i) ⬝ᵥ teamDetAdvantage r hPd i (d' i)

lemma teamVarDirectionalDeriv_def {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (d' : ∀ i, S i → A i) :
    teamVarDirectionalDeriv r hPd d' =
      ∑ i : ι, policyStationary (hPd i) ⬝ᵥ teamDetAdvantage r hPd i (d' i) := by rfl

@[simp]
lemma teamVarDirectionalDeriv_self {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain) :
    teamVarDirectionalDeriv r hPd d = 0 := by
  simp [teamVarDirectionalDeriv_def]

/-- Explicit expanded matrix-vector form of `teamVarDirectionalDeriv` matching `\label{eq_derivvar}`
verbatim. -/
theorem teamVarDirectionalDeriv_eq_sum {P : ∀ i, S i → A i → S i → ℝ}
    (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (d' : ∀ i, S i → A i) :
    teamVarDirectionalDeriv r hPd d' =
      ∑ i : ι, policyStationary (hPd i) ⬝ᵥ
        ((mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i)) -
            mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
            teamPlayerPotential r hPd i +
          (fun s ↦ (r i s (d' i s) - teamMean r hPd) ^ 2) -
          (fun s ↦ (r i s (d i s) - teamMean r hPd) ^ 2)) := by
  rw [teamVarDirectionalDeriv_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [teamDetAdvantage_def]

/-- **Team variance directional derivative formula (`\label{eq_derivvar}`, `HasDerivWithinAt`):**
along the mixed policy perturbation $\delta_d^{d'}$ for $\delta \in [0, 1]$, `mixedTeamVar` has
right-hand derivative `teamVarDirectionalDeriv` at $\delta = 0$. -/
theorem hasDerivWithinAt_mixedTeamVar_zero {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    HasDerivWithinAt (mixedTeamVar hU r d d')
      (teamVarDirectionalDeriv r (fun i ↦ (hU i).isUnichain_deterministic (d i)) d')
      (Set.Icc 0 1) 0 := by
  let hPd := fun i ↦ (hU i).isUnichain_deterministic (d i)
  obtain ⟨K, hK_nn, hK⟩ := exists_quadratic_bound_teamVar_sub hU r
    (fun i ↦ isStochasticMatrix_deterministicPolicyMatrix (d i))
  let L : ℝ := 2 * ∑ i : ι, (Fintype.card (S i) : ℝ)
  rw [hasDerivWithinAt_iff_tendsto]
  have hbound : ∀ᶠ δ in 𝓝[Set.Icc (0 : ℝ) 1] 0,
      ‖δ - 0‖⁻¹ * ‖mixedTeamVar hU r d d' δ - mixedTeamVar hU r d d' 0 -
        (δ - 0) • teamVarDirectionalDeriv r hPd d'‖ ≤ (K * L ^ 2) * ‖δ‖ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      mixedTeamVar_eq_of_mem_Icc hU r d d' hδ, mixedTeamVar_zero]
    by_cases hδ0 : δ = 0
    · subst hδ0; simp
    · have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
      have hlin : ∑ i : ι, policyStationary (hPd i) ⬝ᵥ
            playerTeamAdvantage r hPd i (mixedPolicyMatrix (d i) (d' i) δ) =
          δ * teamVarDirectionalDeriv r hPd d' := by
        simp_rw [playerTeamAdvantage_mixedPolicyMatrix, dotProduct_smul, smul_eq_mul,
          ← Finset.mul_sum, teamVarDirectionalDeriv_def]
      have hquad := hK (fun i ↦ mixedPolicyMatrix (d i) (d' i) δ)
        (fun i ↦ isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ.1 hδ.2)
      rw [hlin] at hquad
      have hdist := policyL1Dist_mixedPolicyMatrix_le d d' δ
      have hsq : (policyL1Dist (fun i ↦ mixedPolicyMatrix (d i) (d' i) δ)
          (fun i ↦ deterministicPolicyMatrix (d i))) ^ 2 ≤ (L * |δ|) ^ 2 :=
        pow_le_pow_left₀ (policyL1Dist_nonneg _ _) hdist 2
      have hrem : |teamVar r (fun i ↦ (hU i).isUnichain_stochastic
            (isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ.1 hδ.2)) -
          teamVar r hPd - δ * teamVarDirectionalDeriv r hPd d'| ≤
          (K * L ^ 2) * |δ| ^ 2 :=
        hquad.trans ((mul_le_mul_of_nonneg_left hsq hK_nn).trans_eq (by ring))
      calc |δ|⁻¹ * |teamVar r (fun i ↦ (hU i).isUnichain_stochastic
              (isStochasticMatrix_mixedPolicyMatrix (d i) (d' i) hδ.1 hδ.2)) -
            teamVar r hPd - δ * teamVarDirectionalDeriv r hPd d'|
          ≤ |δ|⁻¹ * ((K * L ^ 2) * |δ| ^ 2) :=
            mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hδ_pos.le)
        _ = (K * L ^ 2) * |δ| := by
            have hne : |δ| ≠ 0 := hδ_pos.ne'
            field_simp [hne]
  have hlim0 : Tendsto (fun δ : ℝ ↦ (K * L ^ 2) * ‖δ‖) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ ↦ (K * L ^ 2) * ‖δ‖) :=
      continuous_const.mul continuous_norm
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound hlim0

/-- **Team variance directional derivative formula (`\label{eq_derivvar}`, `derivWithin`):**
$\left.\frac{\partial J^{\delta_d^{d'}}_\sigma}{\partial \delta}\right|_{\delta = 0} =
\sum_i \bm{\pi}_i^{d_i} [(\bm{P}_i^{d'_i} - \bm{P}_i^{d_i})\bm{g}_i^{d_i} +
(\bm{r}_i^{d'_i} - \mu^d\bm{1})^2_\odot - (\bm{r}_i^{d_i} - \mu^d\bm{1})^2_\odot]$. -/
theorem derivWithin_mixedTeamVar_zero {P : ∀ i, S i → A i → S i → ℝ}
    (hU : ∀ i, IsUnichainMDP (P i)) (r : ∀ i, S i → A i → ℝ) (d d' : ∀ i, S i → A i) :
    derivWithin (mixedTeamVar hU r d d') (Set.Icc 0 1) 0 =
      teamVarDirectionalDeriv r (fun i ↦ (hU i).isUnichain_deterministic (d i)) d' :=
  (hasDerivWithinAt_mixedTeamVar_zero hU r d d').derivWithin
    (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)

end DirectionalDeriv

/-! ### 2. Multi-Directional Mixed-Simplex Perturbations -/

section SimplexPerturbation

/-- Multi-directional mixed policy perturbation
`(1 - ∑ d' ∈ F, α d') • π^{d_i} + ∑ d' ∈ F, α d' • π^{d'_i}` in the convex hull spanned by a finite
subset `F` of deterministic profiles around baseline `d`. -/
noncomputable def simplexPolicyMatrix {ι : Type*} {S A : ι → Type*}
    (d : ∀ i, S i → A i) (F : Finset (∀ j, S j → A j)) (α : (∀ j, S j → A j) → ℝ) (i : ι) :
    Matrix (S i) (A i) ℝ :=
  (1 - ∑ d' ∈ F, α d') • deterministicPolicyMatrix (d i) +
    ∑ d' ∈ F, α d' • deterministicPolicyMatrix (d' i)

lemma simplexPolicyMatrix_def {ι : Type*} {S A : ι → Type*}
    (d : ∀ i, S i → A i) (F : Finset (∀ j, S j → A j)) (α : (∀ j, S j → A j) → ℝ) (i : ι) :
    simplexPolicyMatrix d F α i =
      (1 - ∑ d' ∈ F, α d') • deterministicPolicyMatrix (d i) +
        ∑ d' ∈ F, α d' • deterministicPolicyMatrix (d' i) := by rfl

@[simp]
lemma simplexPolicyMatrix_zero {ι : Type*} {S A : ι → Type*}
    (d : ∀ i, S i → A i) (F : Finset (∀ j, S j → A j)) (i : ι) :
    simplexPolicyMatrix d F 0 i = deterministicPolicyMatrix (d i) := by
  simp [simplexPolicyMatrix_def]

/-- If `0 ≤ α d'` on `F` and `∑ d' ∈ F, α d' ≤ 1`, then `simplexPolicyMatrix d F α i` is
row-stochastic. -/
theorem isStochasticMatrix_simplexPolicyMatrix {ι : Type*} {S A : ι → Type*}
    [∀ i, Fintype (A i)] (d : ∀ i, S i → A i) (F : Finset (∀ j, S j → A j))
    {α : (∀ j, S j → A j) → ℝ} (hα₀ : ∀ d' ∈ F, 0 ≤ α d')
    (hα₁ : ∑ d' ∈ F, α d' ≤ 1) (i : ι) :
    IsStochasticMatrix (simplexPolicyMatrix d F α i) := by
  have hd := isStochasticMatrix_deterministicPolicyMatrix (d i)
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [simplexPolicyMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    refine add_nonneg (mul_nonneg (by linarith) (hd.1 s a))
      (Finset.sum_nonneg fun d' hd' ↦ ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hα₀ d' hd') ((isStochasticMatrix_deterministicPolicyMatrix (d' i)).1 s a)
  · rw [simplexPolicyMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hd.2 s, mul_one]
    rw [Finset.sum_comm]
    have hinner : ∑ x ∈ F, α x * ∑ a : A i, deterministicPolicyMatrix (x i) s a =
        ∑ x ∈ F, α x :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [(isStochasticMatrix_deterministicPolicyMatrix (x i)).2 s, mul_one]
    simp_rw [← Finset.mul_sum]
    rw [hinner]; ring

/-- Linearity of `playerTeamAdvantage` over `simplexPolicyMatrix`. -/
theorem playerTeamAdvantage_simplexPolicyMatrix {ι : Type*} [Fintype ι] {S A : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Fintype (A i)]
    {P : ∀ i, S i → A i → S i → ℝ} (r : ∀ i, S i → A i → ℝ) {d : ∀ i, S i → A i}
    (hPd : ∀ i, (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))).IsUnichain)
    (F : Finset (∀ j, S j → A j)) (α : (∀ j, S j → A j) → ℝ) (i : ι) :
    playerTeamAdvantage r hPd i (simplexPolicyMatrix d F α i) =
      ∑ d' ∈ F, α d' • teamDetAdvantage r hPd i (d' i) := by
  ext s
  have hdiff_π (s' : S i) (a : A i) :
      simplexPolicyMatrix d F α i s' a - deterministicPolicyMatrix (d i) s' a =
        ∑ d' ∈ F, α d' *
          (deterministicPolicyMatrix (d' i) s' a - deterministicPolicyMatrix (d i) s' a) := by
    rw [simplexPolicyMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    simp_rw [Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hmat : mdpPolicyTransitionMatrix (P i) (simplexPolicyMatrix d F α i) -
      mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i)) =
      ∑ d' ∈ F, α d' •
        (mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d' i)) -
          mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) := by
    ext s₁ s₂
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      mdpPolicyTransitionMatrix_apply, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_π]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  let c : S i → A i → ℝ := fun s' a ↦ (r i s' a - teamMean r hPd) ^ 2
  have hcost : mdpPolicyCost c (simplexPolicyMatrix d F α i) s -
      mdpPolicyCost c (deterministicPolicyMatrix (d i)) s =
      ∑ d' ∈ F, α d' * (c s (d' i s) - c s (d i s)) := by
    simp only [mdpPolicyCost_apply, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_π]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    have h1 (a : A i) :
        c s a * (α d' * (deterministicPolicyMatrix (d' i) s a -
          deterministicPolicyMatrix (d i) s a)) =
        α d' * (c s a * deterministicPolicyMatrix (d' i) s a -
          c s a * deterministicPolicyMatrix (d i) s a) := by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← mdpPolicyCost_apply,
      mdpPolicyCost_deterministicPolicyMatrix]
  rw [playerTeamAdvantage_apply, Finset.sum_apply]
  have hrew : ((mdpPolicyTransitionMatrix (P i) (simplexPolicyMatrix d F α i) -
        mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
        teamPlayerPotential r hPd i) s +
      mdpPolicyCost c (simplexPolicyMatrix d F α i) s -
      mdpPolicyCost c (deterministicPolicyMatrix (d i)) s =
      ((mdpPolicyTransitionMatrix (P i) (simplexPolicyMatrix d F α i) -
        mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
        teamPlayerPotential r hPd i) s +
      (mdpPolicyCost c (simplexPolicyMatrix d F α i) s -
        mdpPolicyCost c (deterministicPolicyMatrix (d i)) s) := by ring
  change ((mdpPolicyTransitionMatrix (P i) (simplexPolicyMatrix d F α i) -
        mdpPolicyTransitionMatrix (P i) (deterministicPolicyMatrix (d i))) *ᵥ
        teamPlayerPotential r hPd i) s +
      mdpPolicyCost c (simplexPolicyMatrix d F α i) s -
      mdpPolicyCost c (deterministicPolicyMatrix (d i)) s = _
  rw [hrew, hmat, Matrix.sum_mulVec, Finset.sum_apply, hcost, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    teamDetAdvantage_apply]
  dsimp only [c]
  ring

/-- Bound on `policyL1Dist` of `simplexPolicyMatrix`:
`policyL1Dist (simplexPolicyMatrix d F α) π^d ≤ (2 * ∑ i, card (S i)) * ∑ d' ∈ F, α d'`. -/
theorem policyL1Dist_simplexPolicyMatrix_le {ι : Type*} [Fintype ι] {S A : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (d : ∀ i, S i → A i)
    (F : Finset (∀ j, S j → A j)) {α : (∀ j, S j → A j) → ℝ}
    (hα₀ : ∀ d' ∈ F, 0 ≤ α d') :
    policyL1Dist (simplexPolicyMatrix d F α) (fun i ↦ deterministicPolicyMatrix (d i)) ≤
      (2 * ∑ i : ι, (Fintype.card (S i) : ℝ)) * (∑ d' ∈ F, α d') := by
  rw [policyL1Dist_def]
  have hplayer (i : ι) :
      ∑ s : S i, ∑ a : A i,
        |simplexPolicyMatrix d F α i s a - deterministicPolicyMatrix (d i) s a| ≤
        (2 * (Fintype.card (S i) : ℝ)) * (∑ d' ∈ F, α d') := by
    have hrow (s : S i) :
        ∑ a : A i, |simplexPolicyMatrix d F α i s a - deterministicPolicyMatrix (d i) s a| ≤
          2 * ∑ d' ∈ F, α d' := by
      have hdiff (a : A i) :
          simplexPolicyMatrix d F α i s a - deterministicPolicyMatrix (d i) s a =
            ∑ d' ∈ F, α d' *
              (deterministicPolicyMatrix (d' i) s a - deterministicPolicyMatrix (d i) s a) := by
        rw [simplexPolicyMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
          smul_eq_mul]
        simp_rw [Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      simp_rw [hdiff]
      calc ∑ a : A i, |∑ d' ∈ F, α d' *
              (deterministicPolicyMatrix (d' i) s a - deterministicPolicyMatrix (d i) s a)|
          ≤ ∑ a : A i, ∑ d' ∈ F, α d' *
              |deterministicPolicyMatrix (d' i) s a - deterministicPolicyMatrix (d i) s a| :=
            Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun d' hd' ↦ by rw [abs_mul, abs_of_nonneg (hα₀ d' hd')])
        _ = ∑ d' ∈ F, α d' * ∑ a : A i,
              |deterministicPolicyMatrix (d' i) s a - deterministicPolicyMatrix (d i) s a| := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun d' _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ d' ∈ F, α d' * 2 :=
            Finset.sum_le_sum fun d' hd' ↦ mul_le_mul_of_nonneg_left
              (sum_abs_deterministicPolicyMatrix_sub_le_two (d' i) (d i) s) (hα₀ d' hd')
        _ = 2 * ∑ d' ∈ F, α d' := by rw [← Finset.sum_mul]; ring
    calc ∑ s : S i, ∑ a : A i,
          |simplexPolicyMatrix d F α i s a - deterministicPolicyMatrix (d i) s a|
        ≤ ∑ _s : S i, (2 * ∑ d' ∈ F, α d') := Finset.sum_le_sum fun s _ ↦ hrow s
      _ = (2 * (Fintype.card (S i) : ℝ)) * (∑ d' ∈ F, α d') := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc ∑ i : ι, ∑ s : S i, ∑ a : A i,
        |simplexPolicyMatrix d F α i s a - deterministicPolicyMatrix (d i) s a|
      ≤ ∑ i : ι, (2 * (Fintype.card (S i) : ℝ)) * (∑ d' ∈ F, α d') :=
        Finset.sum_le_sum fun i _ ↦ hplayer i
    _ = (2 * ∑ i : ι, (Fintype.card (S i) : ℝ)) * (∑ d' ∈ F, α d') := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

end SimplexPerturbation

end Papers.arxiv_2507_22335
