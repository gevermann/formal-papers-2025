module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00658.RISPartitioning
public import Papers.arxiv_2505_00658.UserClustering

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Intended-Domain Non-Vacuity and Statement Discrepancy Counterexamples (`arXiv:2505.00658v1`)

This module establishes joint intended-domain non-vacuity on concrete multi-user NOMA clusters and
weighted UAV-UE network graphs, together with compiling counterexamples on genuine carriers for the
statement discrepancies documented under `## Formalization Notes` in
`Papers/arxiv_2505_00658/README.md` for Mohammed Saif and Shahrokh Valaee, *"RIS Partitioning and
User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks"* (`arXiv:2505.00658v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_00658.nodeReliability_completeGraph_fin4`,
  `Papers.arxiv_2505_00658.intendedDomain_nonvacuity_four_ue`,
  `Papers.arxiv_2505_00658.intendedDomain_nonvacuity_joint_problem`: joint intended-domain
  non-vacuity witnesses on a 4-UE NOMA cluster and 4-node weighted network graph inhabiting
  `IsDenseNetwork`, `IsFeasibleLSAMatrix`, `IsFeasibleClusteringSubproblem`,
  `IsFeasibleJointProblem`, `IsFeasibleRISPartition`, `IsTightRISAllocation`,
  `IsFeasibleRISAllocation`, and `HasConvergedConnectivity` simultaneously with strictly positive
  node reliability $C_a = 3$ and strictly positive RIS partition shares.
* `Papers.arxiv_2505_00658.errata_ceiling_allocatedElements_gt_total`: counterexample to exact
  ceiling partition equality $\sum_{u \in \mathcal{U}_r} \lceil \alpha^a_{u,r} K \rceil = K$ for
  non-integer continuous shares summing to $1$ (`## Formalization Notes` §1 in
  `Papers/arxiv_2505_00658/README.md`, line 300).
* `Papers.arxiv_2505_00658.errata_cascadedArraySecondMoment_gt_sq_mean`,
  `Papers.arxiv_2505_00658.errata_cascadedArraySecondMoment_gt_sq_mean_general`,
  `Papers.arxiv_2505_00658.errata_cascadedArraySecondMoment_measure_ne`: counterexamples
  to exact second-moment equality $\mathbb{E}[H_u^2] = K^2 m$ for $K \ge 1$ i.i.d.
  double-Nakagami-$f$ elements (`## Formalization Notes` §3 in
  `Papers/arxiv_2505_00658/README.md`, line 402).
* `Papers.arxiv_2505_00658.errata_uav_sortAscend_selects_least_reliable`: counterexample showing
  that ascending-order top-$R$ selection on $C_a$ picks the least reliable UAV rather than the
  `IsMoreReliable` UAV on a connected positive-weight 3-node graph (`## Formalization Notes` §4 in
  `Papers/arxiv_2505_00658/README.md`, lines 626, 667).
* `Papers.arxiv_2505_00658.literalWeakerUserAlpha`,
  `Papers.arxiv_2505_00658.errata_prop1_literal_plus_one_inside_sum_last_user`,
  `Papers.arxiv_2505_00658.errata_prop1_literal_plus_one_inside_sum_ue2`,
  `Papers.arxiv_2505_00658.errata_prop1_full_interference_approxSINR_infeasible`,
  `Papers.arxiv_2505_00658.errata_prop1_ue1_zero_branch_infeasible`,
  `Papers.arxiv_2505_00658.errata_prop1_unconstrained_sumSINR_suboptimal`,
  `Papers.arxiv_2505_00658.prop1_unconstrained_sumSINR_not_forall_optimal`: counterexamples to
  literal $+1$ placement inside the weaker-user sum, uncancelled full-interference SINR
  substitution, the conditional zero branch for $\mathrm{UE}_1$, and unconstrained sum-SINR
  maximization (`## Formalization Notes` §5 in `Papers/arxiv_2505_00658/README.md`,
  lines 753–776).
* `Papers.arxiv_2505_00658.errata_phaseShift_minus_sign_fails_cophasing`: counterexample showing
  that the printed minus-sign formula $\theta^{(r)}_{i,k} = \arg[h_{i,a}] - (\phi^{(k)}_{i,r} +
  \psi^{(k)}_{r,a})$ doubles the cascade phase and produces destructive cancellation under the
  polar convention $g^{(k)} = |g| e^{-j\phi}$, $h^{(k)} = |h| e^{-j\psi}$
  (`## Formalization Notes` §2 in `Papers/arxiv_2505_00658/README.md`, line 370).

## Source correspondence

* Section II-A (line 300): `errata_ceiling_allocatedElements_gt_total`.
* Section II-C (line 370): `errata_phaseShift_minus_sign_fails_cophasing`.
* Section II-C (line 402): `errata_cascadedArraySecondMoment_gt_sq_mean`,
  `errata_cascadedArraySecondMoment_gt_sq_mean_general`,
  `errata_cascadedArraySecondMoment_measure_ne`.
* Section III-C, III-D & IV (lines 519–674): `intendedDomain_nonvacuity_joint_problem`,
  `errata_uav_sortAscend_selects_least_reliable`.
* Section V (Proposition 1 , Equation (22) , lines 750–776):
  `intendedDomain_nonvacuity_four_ue`, `literalWeakerUserAlpha`,
  `errata_prop1_literal_plus_one_inside_sum_last_user`,
  `errata_prop1_literal_plus_one_inside_sum_ue2`,
  `errata_prop1_full_interference_approxSINR_infeasible`,
  `errata_prop1_ue1_zero_branch_infeasible`,
  `errata_prop1_unconstrained_sumSINR_suboptimal`,
  `prop1_unconstrained_sumSINR_not_forall_optimal`.

## Statement Discrepancies and Repairs

All statement discrepancies formalized in this module are documented with exact source locations
and repaired theorem cross-references under `## Formalization Notes` in
`Papers/arxiv_2505_00658/README.md`.
-/

public section

namespace Papers.arxiv_2505_00658

open scoped BigOperators

/-! ### Concrete Intended-Domain Joint Non-Vacuity Theorem (4-UE Cluster and 4-Node Graph) -/

/-- Helper lemma: universal quantification over `Fin 2` from the `0` and `1` cases. -/
private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ u : Fin 2, P u := by
  intro u; fin_cases u
  · exact h0
  · exact h1

/-- Helper lemma: universal quantification over `Fin 4` from the `0, 1, 2, 3` cases. -/
private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ u : Fin 4, P u := by
  intro u; fin_cases u
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Helper lemma: on any finite vertex type $T$ with unit complete-graph weights
$W(x, y) = \mathbf{1}_{x \ne y}$, the quadratic form of `graphLaplacian W` on every vector
$f \in \mathrm{FiedlerSphere}(T)$ evaluates to $|T|$. -/
private theorem laplacianQuadraticForm_completeGraph_eq_card
    {T : Type*} [Fintype T] [DecidableEq T]
    {f : T → ℝ} (hf : f ∈ FiedlerSphere T) :
    laplacianQuadraticForm
        (graphLaplacian (fun x y : T ↦ if x = y then 0 else 1)) f =
      (Fintype.card T : ℝ) := by
  have hsymm : ∀ x y : T,
      (if x = y then (0 : ℝ) else 1) = (if y = x then 0 else 1) := fun x y ↦ by
    by_cases h : x = y <;> simp [h, eq_comm]
  rw [laplacianQuadraticForm_graphLaplacian hsymm]
  have hterm :
      (∑ x : T, ∑ y : T, (if x = y then (0 : ℝ) else 1) * (f x - f y) ^ 2) =
        ∑ x : T, ∑ y : T, (f x - f y) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : x = y <;> simp [h]
  rw [hterm]
  rw [mem_FiedlerSphere_iff] at hf
  have h1 :
      (∑ x : T, ∑ y : T, (f x - f y) ^ 2) =
        (∑ x : T, ∑ _y : T, (f x) ^ 2) +
          (∑ _x : T, ∑ y : T, (f y) ^ 2) -
          (∑ x : T, ∑ y : T, 2 * f x * f y) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have ha : (∑ x : T, ∑ _y : T, (f x) ^ 2) = (Fintype.card T : ℝ) := by
    simp [← Finset.mul_sum, hf.2]
  have hb : (∑ _x : T, ∑ y : T, (f y) ^ 2) = (Fintype.card T : ℝ) := by
    simp [hf.2]
  have hc : (∑ x : T, ∑ y : T, 2 * f x * f y) = 0 := by
    have hinner (x : T) : (∑ y : T, 2 * f x * f y) = (2 * f x) * (∑ y : T, f y) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [hinner, hf.1, mul_zero, Finset.sum_const_zero]
  rw [h1, ha, hb, hc]; ring

/-- On the 4-node complete graph with unit edge weights $W(x, y) = \mathbf{1}_{x \ne y}$, every
node $a \in \mathrm{Fin}\ 4$ has strictly positive node reliability $C_a = 3$. -/
theorem nodeReliability_completeGraph_fin4 (a : Fin 4) :
    nodeReliability (fun x y : Fin 4 ↦ if x = y then 0 else 1) a = 3 := by
  rw [nodeReliability_def, deletedGraphLaplacian_def, deletedGraphWeights_def,
    algebraicConnectivity_def]
  have hcard : Fintype.card {w : Fin 4 // w ≠ a} = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; rfl
  have hne : (FiedlerSphere {w : Fin 4 // w ≠ a}).Nonempty :=
    fiedlerSphere_nonempty (by omega)
  have hcongr :
      (fun x y : {w : Fin 4 // w ≠ a} ↦ if x.val = y.val then (0 : ℝ) else 1) =
        (fun x y : {w : Fin 4 // w ≠ a} ↦ if x = y then (0 : ℝ) else 1) := by
    ext x y; simp [Subtype.ext_iff]
  have himg :
      laplacianQuadraticForm
          (graphLaplacian (fun x y : {w : Fin 4 // w ≠ a} ↦
            if x.val = y.val then (0 : ℝ) else 1)) ''
        FiedlerSphere {w : Fin 4 // w ≠ a} = {3} := by
    ext v
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [hcongr, laplacianQuadraticForm_completeGraph_eq_card hf, hcard]; norm_num
    · rintro rfl
      rcases hne with ⟨f, hf⟩
      refine ⟨f, hf, ?_⟩
      rw [hcongr, laplacianQuadraticForm_completeGraph_eq_card hf, hcard]; norm_num
  rw [himg, csInf_singleton]

/-- **Intended-Domain Joint Non-Vacuity Theorem**: on a concrete 4-UE (`Fin 4`) NOMA cluster and
4-node weighted network graph with $K = 10 > 0$, double-Nakagami-$f$ moment
$m = \mathrm{nakagamiMoment}(1, 1) = (\pi / 4)^2 > 0$, node reliability $C_a = 3 > 0$, SINR
threshold $\gamma^{\mathrm{RIS}}_{\mathrm{th}} = 1 / 3 > 0$, strictly ordered positive direct SNRs
$\tilde{\gamma}_0 = 4/5 > \tilde{\gamma}_1 = 3/5 > \tilde{\gamma}_2 = 2/5 > \tilde{\gamma}_3 =
1/5 > 0$ (all strictly below $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} = 1$), and positive cascaded
SNRs $\hat{\gamma}_u > 0$:
1. All optimal RIS allocation factors are strictly positive: $\alpha^* = (7/10, 1/10, 1/10, 1/10)$.
2. Weaker users saturate their SINR thresholds ($\gamma^{(r,\mathrm{SIC})}_u(\boldsymbol{\alpha}^*)
   = 1$ for $u = 1, 2, 3$) while the strongest user achieves
   $\gamma^{(r,\mathrm{SIC})}_0(\boldsymbol{\alpha}^*) = 249 / 40 > 1$.
3. `IsFeasibleRISPartition`, `IsTightRISAllocation`, and `IsFeasibleRISAllocation` all hold
   simultaneously. -/
theorem intendedDomain_nonvacuity_four_ue :
    let W : Fin 4 → Fin 4 → ℝ := fun x y ↦ if x = y then 0 else 1
    let a : Fin 4 := 0
    let C_a : ℝ := nodeReliability W a
    let γ_th : ℝ := 1 / 3
    let K : ℕ := 10
    let m : ℝ := nakagamiMoment 1 1
    let γ_tilde : Fin 4 → ℝ := ![4 / 5, 3 / 5, 2 / 5, 1 / 5]
    let γ_hat : Fin 4 → ℝ :=
      ![100 / ((K : ℝ) ^ 2 * m), 340 / ((K : ℝ) ^ 2 * m),
        160 / ((K : ℝ) ^ 2 * m), 80 / ((K : ℝ) ^ 2 * m)]
    let α_star : Fin 4 → ℝ := optimalRISPartition C_a γ_th γ_tilde γ_hat K m
    0 < C_a ∧
      0 < m ∧
      (γ_tilde 0 > γ_tilde 1 ∧ γ_tilde 1 > γ_tilde 2 ∧
        γ_tilde 2 > γ_tilde 3 ∧ γ_tilde 3 > 0) ∧
      (∀ u : Fin 4, γ_tilde u < C_a * γ_th) ∧
      (∀ u : Fin 4, 0 < γ_hat u) ∧
      α_star 3 = 1 / 10 ∧
      α_star 2 = 1 / 10 ∧
      α_star 1 = 1 / 10 ∧
      α_star 0 = 7 / 10 ∧
      (∀ u : Fin 4, 0 < α_star u) ∧
      sicSINR γ_tilde γ_hat K m α_star 3 = C_a * γ_th ∧
      sicSINR γ_tilde γ_hat K m α_star 2 = C_a * γ_th ∧
      sicSINR γ_tilde γ_hat K m α_star 1 = C_a * γ_th ∧
      sicSINR γ_tilde γ_hat K m α_star 0 = 249 / 40 ∧
      IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star ∧
      IsTightRISAllocation Finset.univ α_star ∧
      IsFeasibleRISAllocation Finset.univ α_star := by
  intro W a C_a γ_th K m γ_tilde γ_hat α_star
  have hCa : C_a = 3 := nodeReliability_completeGraph_fin4 0
  have hm : 0 < m := nakagamiMoment_pos zero_lt_one zero_lt_one
  have hKm_pos : 0 < (K : ℝ) ^ 2 * m := by positivity
  have hKm_ne : (K : ℝ) ^ 2 * m ≠ 0 := ne_of_gt hKm_pos
  have hA3 : (K : ℝ) ^ 2 * m * γ_hat 3 = 80 := mul_div_cancel₀ 80 hKm_ne
  have hA2 : (K : ℝ) ^ 2 * m * γ_hat 2 = 160 := mul_div_cancel₀ 160 hKm_ne
  have hA1 : (K : ℝ) ^ 2 * m * γ_hat 1 = 340 := mul_div_cancel₀ 340 hKm_ne
  have hA0 : (K : ℝ) ^ 2 * m * γ_hat 0 = 100 := mul_div_cancel₀ 100 hKm_ne
  have hτ : C_a * γ_th = 1 := by change C_a * (1 / 3) = 1; rw [hCa]; norm_num
  have hα3 : α_star 3 = 1 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 3 = 1 / 10
    rw [optimalRISPartition_fin4_ue4 C_a γ_th γ_tilde γ_hat (by linarith [hA3]), hτ, hA3]
    change (if (1 : ℝ) ≤ 1 / 5 then (0 : ℝ) else √((1 - 1 / 5) / 80)) = 1 / 10
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 5) := by norm_num
    simp only [hnot, ↓reduceIte]
    have hval : ((1 : ℝ) - 1 / 5) / 80 = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hα2 : α_star 2 = 1 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 2 = 1 / 10
    rw [optimalRISPartition_fin4_ue3, hτ]
    change √(posPart ((1 * (γ_tilde 3 + (α_star 3) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 3) + 1) -
      γ_tilde 2) / ((K : ℝ) ^ 2 * m * γ_hat 2))) = 1 / 10
    rw [hα3, hA3, hA2]
    change √(posPart ((1 * (1 / 5 + (1 / 10) ^ 2 * 80 + 1) - 2 / 5) / 160)) = 1 / 10
    have hval : ((1 : ℝ) * (1 / 5 + (1 / 10) ^ 2 * 80 + 1) - 2 / 5) / 160 = (1 / 10 : ℝ) ^ 2 := by
      norm_num
    rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have hα1 : α_star 1 = 1 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 1 = 1 / 10
    rw [optimalRISPartition_fin4_ue2, hτ]
    change √(posPart ((1 * ((γ_tilde 2 + (α_star 2) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 2)) +
      (γ_tilde 3 + (α_star 3) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 3)) + 1) - γ_tilde 1) /
      ((K : ℝ) ^ 2 * m * γ_hat 1))) = 1 / 10
    rw [hα3, hα2, hA3, hA2, hA1]
    change √(posPart ((1 * ((2 / 5 + (1 / 10) ^ 2 * 160) + (1 / 5 + (1 / 10) ^ 2 * 80) + 1) -
      3 / 5) / 340)) = 1 / 10
    have hval :
        ((1 : ℝ) * ((2 / 5 + (1 / 10) ^ 2 * 160) + (1 / 5 + (1 / 10) ^ 2 * 80) + 1) - 3 / 5) /
          340 = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have hα0 : α_star 0 = 7 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 = 7 / 10
    rw [optimalRISPartition_fin4_ue1]
    change 1 - α_star 1 - α_star 2 - α_star 3 = 7 / 10
    rw [hα1, hα2, hα3]; norm_num
  have hA_all : ∀ u' : Fin 4, u' ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u' :=
    forall_fin4 (fun h ↦ False.elim (h rfl)) (fun _ ↦ by linarith [hA1])
      (fun _ ↦ by linarith [hA2]) (fun _ ↦ by linarith [hA3])
  have hγt_lt : ∀ u : Fin 4, γ_tilde u < C_a * γ_th := by
    rw [hτ]
    exact forall_fin4 (by change (4 / 5 : ℝ) < 1; norm_num)
      (by change (3 / 5 : ℝ) < 1; norm_num)
      (by change (2 / 5 : ℝ) < 1; norm_num)
      (by change (1 / 5 : ℝ) < 1; norm_num)
  have hγt_le : ∀ u' : Fin 4, u' ≠ 0 → γ_tilde u' ≤ C_a * γ_th :=
    fun u' _ ↦ le_of_lt (hγt_lt u')
  have hclosed := optimalRISPartition_closed_form_of_le_threshold
    (by linarith [hτ]) hA_all hγt_le
  have hsinr3 : sicSINR γ_tilde γ_hat K m α_star 3 = C_a * γ_th := hclosed.2 3 (by decide)
  have hsinr2 : sicSINR γ_tilde γ_hat K m α_star 2 = C_a * γ_th := hclosed.2 2 (by decide)
  have hsinr1 : sicSINR γ_tilde γ_hat K m α_star 1 = C_a * γ_th := hclosed.2 1 (by decide)
  have hγt_pow : ∀ u' : Fin 4, u' ≠ 0 →
      γ_tilde u' ≤ C_a * γ_th * (1 + C_a * γ_th) ^ (3 - u'.val) := by
    rw [hτ]
    exact forall_fin4 (fun h ↦ False.elim (h rfl))
      (fun _ ↦ by change (3 / 5 : ℝ) ≤ 1 * (1 + 1) ^ 2; norm_num)
      (fun _ ↦ by change (2 / 5 : ℝ) ≤ 1 * (1 + 1) ^ 1; norm_num)
      (by intro _; change (1 / 5 : ℝ) ≤ 1 * (1 + 1) ^ 0; norm_num)
  have hI0 :=
    sicInterference_optimalRISPartition_add_one_eq_pow C_a γ_th hA_all hγt_pow 0
  have hsinr0 : sicSINR γ_tilde γ_hat K m α_star 0 = 249 / 40 := by
    change sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 = 249 / 40
    rw [sicSINR_def, hI0, hτ]
    have hnum0 : userEffectivePower γ_tilde γ_hat K m α_star 0 = 249 / 5 := by
      rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα0, hA0]
      change (4 / 5 : ℝ) + (7 / 10) ^ 2 * 100 = 249 / 5; norm_num
    change userEffectivePower γ_tilde γ_hat K m α_star 0 / (1 + 1) ^ (3 - 0) = 249 / 40
    rw [hnum0]; norm_num
  have hbudget :
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin 4 ↦ (0 : Fin 4) < u'), α_star u' ≤ 1 := by
    have hfilter :
        Finset.univ.filter (fun u' : Fin 4 ↦ (0 : Fin 4) < u') = ({1, 2, 3} : Finset (Fin 4)) := by
      decide
    rw [hfilter, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hα1, hα2, hα3]
    norm_num
  have hγt_nonneg : ∀ u : Fin 4, 0 ≤ γ_tilde u :=
    forall_fin4 (by change (0 : ℝ) ≤ 4 / 5; norm_num) (by change (0 : ℝ) ≤ 3 / 5; norm_num)
      (by change (0 : ℝ) ≤ 2 / 5; norm_num) (by change (0 : ℝ) ≤ 1 / 5; norm_num)
  have hγh_pos : ∀ u : Fin 4, 0 < γ_hat u :=
    forall_fin4 (div_pos (by norm_num) hKm_pos) (div_pos (by norm_num) hKm_pos)
      (div_pos (by norm_num) hKm_pos) (div_pos (by norm_num) hKm_pos)
  have hα_pos : ∀ u : Fin 4, 0 < α_star u :=
    forall_fin4 (by linarith [hα0]) (by linarith [hα1]) (by linarith [hα2]) (by linarith [hα3])
  refine ⟨by linarith [hCa], hm, ?_, hγt_lt, hγh_pos, hα3, hα2, hα1, hα0, hα_pos,
    hsinr3, hsinr2, hsinr1, hsinr0, ?_, isTightRISAllocation_optimalRISPartition hbudget,
    (isTightRISAllocation_optimalRISPartition hbudget).isFeasibleRISAllocation⟩
  · change (4 / 5 : ℝ) > 3 / 5 ∧ (3 / 5 : ℝ) > 2 / 5 ∧ (2 / 5 : ℝ) > 1 / 5 ∧ (1 / 5 : ℝ) > 0
    norm_num
  · exact isFeasibleRISPartition_optimalRISPartition hγt_nonneg (fun u _ ↦ hγh_pos u)
      (by decide) hm hbudget (by linarith [hsinr0, hτ])

/-! ### Compiling Statement Discrepancy Counterexample Theorems on Genuine Carriers -/

/-- Literal formula for weaker-user RIS allocation factors when the noise term $+1$ is placed
inside the weaker-user interference sum $\sum_{u' > u} (\tilde{\gamma}_{u'} + \alpha_{u'}^2 K^2 m
\hat{\gamma}_{u'} + 1)$. -/
noncomputable def literalWeakerUserAlpha {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) (α : Fin N → ℝ) (u : Fin N) : ℝ :=
  √(posPart ((C_a * γ_th *
    (∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
      (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u' + 1)) - γ_tilde u) /
    ((K : ℝ) ^ 2 * m * γ_hat u)))
/-- Definitional unfolding of `literalWeakerUserAlpha`. -/
theorem literalWeakerUserAlpha_def {N : ℕ} (C_a γ_th : ℝ)
    (γ_tilde γ_hat : Fin N → ℝ) (K : ℕ) (m : ℝ) (α : Fin N → ℝ) (u : Fin N) :
    literalWeakerUserAlpha C_a γ_th γ_tilde γ_hat K m α u =
      √(posPart ((C_a * γ_th *
        (∑ u' ∈ Finset.univ.filter (fun u' : Fin N ↦ u < u'),
          (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u' + 1)) - γ_tilde u) /
        ((K : ℝ) ^ 2 * m * γ_hat u))) := by rfl

/-- **Statement Discrepancy Counterexample 1 (Literal $+1$ Inside the Weaker-User Sum Vanishes for
the Weakest User)**: for the weakest user $u = \mathrm{Fin.last}\ N$ (e.g. $\mathrm{UE}_4$, $u = 3$
in
$\mathrm{Fin}\ 4$), the weaker-user set $\{u' \mid u < u'\}$ is empty, so placing $+1$ inside the
sum makes the sum vanish and yields `literalWeakerUserAlpha = 0` whenever $\tilde{\gamma}_N \ge 0$;
consequently, when $0 < \tilde{\gamma}_N < C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$, any allocation
assigning `literalWeakerUserAlpha` to the weakest user has
$\gamma^{(r,\mathrm{SIC})}_N(\boldsymbol{\alpha}) = \tilde{\gamma}_N <
C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$, violating constraint $\mathrm{C}^2_1$. -/
theorem errata_prop1_literal_plus_one_inside_sum_last_user {N : ℕ} {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin (N + 1) → ℝ} {K : ℕ} {m : ℝ} (α : Fin (N + 1) → ℝ)
    (hγt_nonneg : 0 ≤ γ_tilde (Fin.last N))
    (hγt_lt : γ_tilde (Fin.last N) < C_a * γ_th)
    (hA_nonneg : 0 ≤ (K : ℝ) ^ 2 * m * γ_hat (Fin.last N))
    (hα_last : α (Fin.last N) =
      literalWeakerUserAlpha C_a γ_th γ_tilde γ_hat K m α (Fin.last N)) :
    literalWeakerUserAlpha C_a γ_th γ_tilde γ_hat K m α (Fin.last N) = 0 ∧
      sicSINR γ_tilde γ_hat K m α (Fin.last N) = γ_tilde (Fin.last N) ∧
      sicSINR γ_tilde γ_hat K m α (Fin.last N) < C_a * γ_th ∧
      ¬ IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α := by
  have hsum_zero :
      (∑ u' ∈ Finset.univ.filter (fun u' : Fin (N + 1) ↦ Fin.last N < u'),
        (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u' + 1)) = 0 := by
    refine Finset.sum_eq_zero fun u' hu' ↦ ?_
    exact False.elim (not_lt_of_ge (Fin.le_last u') (Finset.mem_filter.mp hu').2)
  have hlit_zero :
      literalWeakerUserAlpha C_a γ_th γ_tilde γ_hat K m α (Fin.last N) = 0 := by
    rw [literalWeakerUserAlpha, hsum_zero, mul_zero, zero_sub]
    have hdiv : -γ_tilde (Fin.last N) / ((K : ℝ) ^ 2 * m * γ_hat (Fin.last N)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγt_nonneg) hA_nonneg
    rw [posPart_of_le_zero hdiv, Real.sqrt_zero]
  have hsinr : sicSINR γ_tilde γ_hat K m α (Fin.last N) = γ_tilde (Fin.last N) := by
    rw [sicSINR_last, hα_last, hlit_zero]; ring
  refine ⟨hlit_zero, hsinr, hsinr ▸ hγt_lt, ?_⟩
  intro hfeas
  have hge := ((isFeasibleRISPartition_iff _ _ _ _ _ _ _).mp hfeas).1 (Fin.last N)
  linarith

/-- **Statement Discrepancy Counterexample 2 (Literal $+1$ Inside the 2-Term Sum for $\mathrm{UE}_2$
Adds $2$ Instead of $1$)**: in a 4-UE cluster (`Fin 4`), for $\mathrm{UE}_2$ ($u = 1$), the literal
formula with $+1$ inside the 2-element sum over $u' \in \{2, 3\}$ adds $2$ instead of $1$ to
`sicInterference`, so whenever $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} > 0$ and
$\tilde{\gamma}_1 \le C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} (I_1 + 1)$, setting user $1$'s
allocation to `literalWeakerUserAlpha` while keeping $\alpha_2, \alpha_3$ fixed yields
$$\gamma^{(r,\mathrm{SIC})}_1(\boldsymbol{\alpha}^{\mathrm{lit}}) =
C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} \frac{I_1 + 2}{I_1 + 1} >
C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}.$$ -/
theorem errata_prop1_literal_plus_one_inside_sum_ue2 {C_a γ_th : ℝ}
    {γ_tilde γ_hat : Fin 4 → ℝ} {K : ℕ} {m : ℝ} (α α_lit : Fin 4 → ℝ)
    (hτ : 0 < C_a * γ_th)
    (hA1 : 0 < (K : ℝ) ^ 2 * m * γ_hat 1)
    (hI1_nonneg : 0 ≤ sicInterference γ_tilde γ_hat K m α 1)
    (hγt1 : γ_tilde 1 ≤ C_a * γ_th * (sicInterference γ_tilde γ_hat K m α 1 + 1))
    (hα_lit1 : α_lit 1 = literalWeakerUserAlpha C_a γ_th γ_tilde γ_hat K m α 1)
    (hα_lit2 : α_lit 2 = α 2) (hα_lit3 : α_lit 3 = α 3) :
    sicSINR γ_tilde γ_hat K m α_lit 1 =
      C_a * γ_th * (sicInterference γ_tilde γ_hat K m α 1 + 2) /
        (sicInterference γ_tilde γ_hat K m α 1 + 1) ∧
    C_a * γ_th < sicSINR γ_tilde γ_hat K m α_lit 1 := by
  have hfilter :
      Finset.univ.filter (fun u' : Fin 4 ↦ (1 : Fin 4) < u') = ({2, 3} : Finset (Fin 4)) := by
    decide
  have hI_eq :
      sicInterference γ_tilde γ_hat K m α_lit 1 =
        sicInterference γ_tilde γ_hat K m α 1 := by
    simp_rw [sicInterference_def, userEffectivePower_def]
    rw [hfilter, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hα_lit2, hα_lit3]
  have hsum_lit :
      (∑ u' ∈ Finset.univ.filter (fun u' : Fin 4 ↦ (1 : Fin 4) < u'),
        (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u' + 1)) =
      sicInterference γ_tilde γ_hat K m α 1 + 2 := by
    simp_rw [sicInterference_def, userEffectivePower_def]
    rw [hfilter, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; ring
  have hnum_nonneg :
      0 ≤ C_a * γ_th * (sicInterference γ_tilde γ_hat K m α 1 + 2) - γ_tilde 1 := by linarith
  have hpow1 :
      userEffectivePower γ_tilde γ_hat K m α_lit 1 =
        C_a * γ_th * (sicInterference γ_tilde γ_hat K m α 1 + 2) := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα_lit1,
      literalWeakerUserAlpha, hsum_lit, sq_sqrt_posPart,
      posPart_of_nonneg (div_nonneg hnum_nonneg (le_of_lt hA1)),
      div_mul_cancel₀ _ (ne_of_gt hA1), add_sub_cancel]
  have hsinr :
      sicSINR γ_tilde γ_hat K m α_lit 1 =
        C_a * γ_th * (sicInterference γ_tilde γ_hat K m α 1 + 2) /
          (sicInterference γ_tilde γ_hat K m α 1 + 1) := by
    rw [sicSINR_def, hpow1, hI_eq]
  refine ⟨hsinr, ?_⟩
  rw [hsinr, lt_div_iff₀ (by linarith)]; nlinarith

/-- **Statement Discrepancy Counterexample 3 (Uncancelled Full-Interference `approxSINR` Violates
$\mathrm{C}^2_1$ for Weaker Users)**: on a concrete 2-UE NOMA cluster (`Fin 2`) with
$C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} = 1/2$, $\tilde{\gamma}_0 = 2/5 > \tilde{\gamma}_1 = 1/4 >
0$, $K = 2$, $m = \mathrm{nakagamiMoment}(1, 1) > 0$, and $\hat{\gamma}_0 = \hat{\gamma}_1 = 1 / m
> 0$ (so $K^2 m \hat{\gamma}_u = 4$), `optimalRISPartition` gives $\boldsymbol{\alpha}^* =
(3/4, 1/4)$, which is feasible under `sicSINR` ($\gamma^{(r,\mathrm{SIC})}_1 = 1/2$,
$\gamma^{(r,\mathrm{SIC})}_0 = 53/30 \ge 1/2$), whereas under the uncancelled full-interference
SINR `approxSINR` of Section II-C, user $1$ receives $\gamma^{(r,\mathrm{full})}_1 = 10/73 < 1/2 =
C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$. -/
theorem errata_prop1_full_interference_approxSINR_infeasible :
    let C_a : ℝ := 1
    let γ_th : ℝ := 1 / 2
    let K : ℕ := 2
    let m : ℝ := nakagamiMoment 1 1
    let γ_tilde : Fin 2 → ℝ := ![2 / 5, 1 / 4]
    let γ_hat : Fin 2 → ℝ := fun _ ↦ 1 / m
    let α_star : Fin 2 → ℝ := optimalRISPartition C_a γ_th γ_tilde γ_hat K m
    (γ_tilde 0 > γ_tilde 1 ∧ γ_tilde 1 > 0) ∧
      α_star 1 = 1 / 4 ∧
      α_star 0 = 3 / 4 ∧
      sicSINR γ_tilde γ_hat K m α_star 1 = 1 / 2 ∧
      sicSINR γ_tilde γ_hat K m α_star 0 = 53 / 30 ∧
      IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star ∧
      approxSINR Finset.univ γ_tilde γ_hat K m α_star 1 = 10 / 73 ∧
      approxSINR Finset.univ γ_tilde γ_hat K m α_star 1 < C_a * γ_th := by
  intro C_a γ_th K m γ_tilde γ_hat α_star
  have hm : 0 < m := nakagamiMoment_pos zero_lt_one zero_lt_one
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hA : (K : ℝ) ^ 2 * m * (1 / m) = 4 := by
    rw [mul_assoc, mul_one_div_cancel hm_ne]; norm_num [K]
  have h1_ne : (1 : Fin 2) ≠ 0 := by decide
  have h1_last : (1 : Fin 2) = Fin.last 1 := rfl
  have hα1 : α_star 1 = 1 / 4 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 1 = 1 / 4
    rw [optimalRISPartition_eq_step C_a γ_th γ_tilde γ_hat K m h1_ne,
      weakerUserOptimalAlphaStep_def, risGainFactor_def, h1_last, sicInterference_last, ← h1_last]
    change √(posPart ((1 * (1 / 2) * (0 + 1) - 1 / 4) / ((K : ℝ) ^ 2 * m * (1 / m)))) = 1 / 4
    rw [hA]
    have hval : ((1 : ℝ) * (1 / 2) * (0 + 1) - 1 / 4) / 4 = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have hfilter :
      Finset.univ.filter (fun u' : Fin 2 ↦ (0 : Fin 2) < u') = ({1} : Finset (Fin 2)) := by
    decide
  have hα0 : α_star 0 = 3 / 4 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 = 3 / 4
    rw [optimalRISPartition_zero, hfilter, Finset.sum_singleton]
    change 1 - α_star 1 = 3 / 4
    rw [hα1]; norm_num
  have hpow1 : userEffectivePower γ_tilde γ_hat K m α_star 1 = 1 / 2 := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα1]
    change (1 / 4 : ℝ) + (1 / 4) ^ 2 * ((K : ℝ) ^ 2 * m * (1 / m)) = 1 / 2
    rw [hA]; norm_num
  have hpow0 : userEffectivePower γ_tilde γ_hat K m α_star 0 = 53 / 20 := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα0]
    change (2 / 5 : ℝ) + (3 / 4) ^ 2 * ((K : ℝ) ^ 2 * m * (1 / m)) = 53 / 20
    rw [hA]; norm_num
  have hsinr1 : sicSINR γ_tilde γ_hat K m α_star 1 = 1 / 2 := by
    rw [sicSINR_def, h1_last, sicInterference_last, ← h1_last, hpow1]; norm_num
  have hsinr0 : sicSINR γ_tilde γ_hat K m α_star 0 = 53 / 30 := by
    rw [sicSINR_def, sicInterference_def, hfilter, Finset.sum_singleton, hpow0, hpow1]; norm_num
  have hfeas : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star := by
    rw [isFeasibleRISPartition_iff]
    refine ⟨forall_fin2 (by change 1 * (1 / 2) ≤ _; linarith [hsinr0])
        (by change 1 * (1 / 2) ≤ _; linarith [hsinr1]),
      forall_fin2 ⟨by linarith [hα0], by linarith [hα0]⟩
        ⟨by linarith [hα1], by linarith [hα1]⟩, ?_⟩
    exact le_of_eq (sum_optimalRISPartition C_a γ_th γ_tilde γ_hat K m)
  have happrox1 : approxSINR Finset.univ γ_tilde γ_hat K m α_star 1 = 10 / 73 := by
    rw [approxSINR_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.sum_singleton]
    simp_rw [← userEffectivePower_def]
    change userEffectivePower γ_tilde γ_hat K m α_star 1 /
      (userEffectivePower γ_tilde γ_hat K m α_star 0 + 1) = 10 / 73
    rw [hpow1, hpow0]; norm_num
  refine ⟨by change (2 / 5 : ℝ) > 1 / 4 ∧ (1 / 4 : ℝ) > 0; norm_num,
    hα1, hα0, hsinr1, hsinr0, hfeas, happrox1, ?_⟩
  rw [happrox1]; change (10 / 73 : ℝ) < 1 * (1 / 2); norm_num

/-- **Statement Discrepancy Counterexample 4 (Unconstrained Cluster Sum-SINR Can Strictly Exceed
the Threshold-Saturated `optimalRISPartition` Sum-SINR)**: on a concrete 2-UE NOMA cluster (`Fin 2`)
with $C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} = 1$, $\tilde{\gamma}_0 = 79/80 > \tilde{\gamma}_1 =
39/40 > 0$, $K = 2 > 0$, $m = \mathrm{nakagamiMoment}(1, 1) > 0$, $\hat{\gamma}_0 = 11 / (K^2 m) >
0$, and $\hat{\gamma}_1 = 160 / (K^2 m) > 0$:
1. `optimalRISPartition` yields $\boldsymbol{\alpha}^* = (79/80, 1/80)$, which satisfies
   `IsFeasibleRISPartition` and `IsTightRISAllocation` and achieves
   `clusterSumSINR` $= 87771 / 12800$.
2. The alternative tight allocation $\tilde{\boldsymbol{\alpha}} = (13/16, 3/16)$ also satisfies
   `IsFeasibleRISPartition` and `IsTightRISAllocation` ($\mathrm{C}^2_1, \mathrm{C}^2_2,
   \mathrm{C}^2_3$) and achieves strictly larger sum-SINR
   `clusterSumSINR` $= 373819 / 48640 > 87771 / 12800$. -/
theorem errata_prop1_unconstrained_sumSINR_suboptimal :
    let C_a : ℝ := 1
    let γ_th : ℝ := 1
    let K : ℕ := 2
    let m : ℝ := nakagamiMoment 1 1
    let γ_tilde : Fin 2 → ℝ := ![79 / 80, 39 / 40]
    let γ_hat : Fin 2 → ℝ := ![11 / ((K : ℝ) ^ 2 * m), 160 / ((K : ℝ) ^ 2 * m)]
    let α_star : Fin 2 → ℝ := optimalRISPartition C_a γ_th γ_tilde γ_hat K m
    let α_alt : Fin 2 → ℝ := ![13 / 16, 3 / 16]
    (γ_tilde 0 > γ_tilde 1 ∧ γ_tilde 1 > 0) ∧
      (∀ u : Fin 2, γ_tilde u < C_a * γ_th) ∧
      (∀ u : Fin 2, 0 < γ_hat u) ∧
      α_star 1 = 1 / 80 ∧
      α_star 0 = 79 / 80 ∧
      IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star ∧
      IsTightRISAllocation Finset.univ α_star ∧
      IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_alt ∧
      IsTightRISAllocation Finset.univ α_alt ∧
      clusterSumSINR γ_tilde γ_hat K m α_star = 87771 / 12800 ∧
      clusterSumSINR γ_tilde γ_hat K m α_alt = 373819 / 48640 ∧
      clusterSumSINR γ_tilde γ_hat K m α_star < clusterSumSINR γ_tilde γ_hat K m α_alt := by
  intro C_a γ_th K m γ_tilde γ_hat α_star α_alt
  have hm : 0 < m := nakagamiMoment_pos zero_lt_one zero_lt_one
  have hKm_pos : 0 < (K : ℝ) ^ 2 * m := by positivity
  have hKm_ne : (K : ℝ) ^ 2 * m ≠ 0 := ne_of_gt hKm_pos
  have hA0 : (K : ℝ) ^ 2 * m * γ_hat 0 = 11 := mul_div_cancel₀ 11 hKm_ne
  have hA1 : (K : ℝ) ^ 2 * m * γ_hat 1 = 160 := mul_div_cancel₀ 160 hKm_ne
  have h1_ne : (1 : Fin 2) ≠ 0 := by decide
  have h1_last : (1 : Fin 2) = Fin.last 1 := rfl
  have hα1 : α_star 1 = 1 / 80 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 1 = 1 / 80
    rw [optimalRISPartition_eq_step C_a γ_th γ_tilde γ_hat K m h1_ne,
      weakerUserOptimalAlphaStep_def, risGainFactor_def, h1_last, sicInterference_last,
      ← h1_last, hA1]
    change √(posPart ((1 * 1 * (0 + 1) - 39 / 40) / 160)) = 1 / 80
    have hval : ((1 : ℝ) * 1 * (0 + 1) - 39 / 40) / 160 = (1 / 80 : ℝ) ^ 2 := by norm_num
    rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have hfilter0 :
      Finset.univ.filter (fun u' : Fin 2 ↦ (0 : Fin 2) < u') = ({1} : Finset (Fin 2)) := by
    decide
  have hα0 : α_star 0 = 79 / 80 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 = 79 / 80
    rw [optimalRISPartition_zero, hfilter0, Finset.sum_singleton]
    change 1 - α_star 1 = 79 / 80
    rw [hα1]; norm_num
  have hpow_star1 : userEffectivePower γ_tilde γ_hat K m α_star 1 = 1 := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα1, hA1]
    change (39 / 40 : ℝ) + (1 / 80) ^ 2 * 160 = 1; norm_num
  have hpow_star0 : userEffectivePower γ_tilde γ_hat K m α_star 0 = 74971 / 6400 := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα0, hA0]
    change (79 / 80 : ℝ) + (79 / 80) ^ 2 * 11 = 74971 / 6400; norm_num
  have hsinr_star1 : sicSINR γ_tilde γ_hat K m α_star 1 = 1 := by
    rw [sicSINR_def, h1_last, sicInterference_last, ← h1_last, hpow_star1]; norm_num
  have hsinr_star0 : sicSINR γ_tilde γ_hat K m α_star 0 = 74971 / 12800 := by
    rw [sicSINR_def, sicInterference_def, hfilter0, Finset.sum_singleton, hpow_star0, hpow_star1]
    norm_num
  have hpow_alt1 : userEffectivePower γ_tilde γ_hat K m α_alt 1 = 33 / 5 := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hA1]
    change (39 / 40 : ℝ) + (3 / 16) ^ 2 * 160 = 33 / 5; norm_num
  have hpow_alt0 : userEffectivePower γ_tilde γ_hat K m α_alt 0 = 10559 / 1280 := by
    rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hA0]
    change (79 / 80 : ℝ) + (13 / 16) ^ 2 * 11 = 10559 / 1280; norm_num
  have hsinr_alt1 : sicSINR γ_tilde γ_hat K m α_alt 1 = 33 / 5 := by
    rw [sicSINR_def, h1_last, sicInterference_last, ← h1_last, hpow_alt1]; norm_num
  have hsinr_alt0 : sicSINR γ_tilde γ_hat K m α_alt 0 = 10559 / 9728 := by
    rw [sicSINR_def, sicInterference_def, hfilter0, Finset.sum_singleton, hpow_alt0, hpow_alt1]
    norm_num
  have hsum_star : clusterSumSINR γ_tilde γ_hat K m α_star = 87771 / 12800 := by
    rw [clusterSumSINR_def]; rw [Fin.sum_univ_two, hsinr_star0, hsinr_star1]; norm_num
  have hsum_alt : clusterSumSINR γ_tilde γ_hat K m α_alt = 373819 / 48640 := by
    rw [clusterSumSINR_def]; rw [Fin.sum_univ_two, hsinr_alt0, hsinr_alt1]; norm_num
  have htight_star : IsTightRISAllocation Finset.univ α_star := by
    refine isTightRISAllocation_optimalRISPartition ?_
    rw [hfilter0, Finset.sum_singleton]
    change α_star 1 ≤ 1
    rw [hα1]; norm_num
  have hfeas_star : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star := by
    have ht := (isTightRISAllocation_iff _ _).mp htight_star
    rw [isFeasibleRISPartition_iff]
    refine ⟨forall_fin2 (by change 1 * 1 ≤ _; linarith [hsinr_star0])
        (by change 1 * 1 ≤ _; linarith [hsinr_star1]),
      fun u ↦ ht.1 u (Finset.mem_univ u), le_of_eq ht.2⟩
  have htight_alt : IsTightRISAllocation Finset.univ α_alt := by
    rw [isTightRISAllocation_iff]
    refine ⟨fun u _ ↦ forall_fin2 (P := fun u ↦ 0 ≤ α_alt u ∧ α_alt u ≤ 1)
      (by change (0 : ℝ) ≤ 13 / 16 ∧ (13 / 16 : ℝ) ≤ 1; norm_num)
      (by change (0 : ℝ) ≤ 3 / 16 ∧ (3 / 16 : ℝ) ≤ 1; norm_num) u, ?_⟩
    rw [Fin.sum_univ_two]; change (13 / 16 : ℝ) + 3 / 16 = 1; norm_num
  have hfeas_alt : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_alt := by
    have ht := (isTightRISAllocation_iff _ _).mp htight_alt
    rw [isFeasibleRISPartition_iff]
    refine ⟨forall_fin2 (by change 1 * 1 ≤ _; linarith [hsinr_alt0])
        (by change 1 * 1 ≤ _; linarith [hsinr_alt1]),
      fun u ↦ ht.1 u (Finset.mem_univ u), le_of_eq ht.2⟩
  refine ⟨by change (79 / 80 : ℝ) > 39 / 40 ∧ (39 / 40 : ℝ) > 0; norm_num,
    forall_fin2 (by change (79 / 80 : ℝ) < 1 * 1; norm_num)
      (by change (39 / 40 : ℝ) < 1 * 1; norm_num),
    forall_fin2 (div_pos (by norm_num) hKm_pos) (div_pos (by norm_num) hKm_pos),
    hα1, hα0, hfeas_star, htight_star, hfeas_alt, htight_alt, hsum_star, hsum_alt, ?_⟩
  rw [hsum_star, hsum_alt]; norm_num

/-- Universal negation of unconstrained cluster sum-SINR optimality for `optimalRISPartition`
under all standing hypotheses of Proposition 1 (`arXiv:2505.00658v1` Section V, lines 750–765;
see `## Formalization Notes` §5 in `Papers/arxiv_2505_00658/README.md`). -/
theorem prop1_unconstrained_sumSINR_not_forall_optimal :
    ¬ (∀ (N : ℕ) (C_a γ_th : ℝ) (γ_tilde γ_hat : Fin (N + 1) → ℝ) (K : ℕ) (m : ℝ),
      0 < C_a * γ_th →
      (∀ u : Fin (N + 1), 0 < γ_tilde u) →
      (∀ i j : Fin (N + 1), i < j → γ_tilde j < γ_tilde i) →
      (∀ u : Fin (N + 1), γ_tilde u < C_a * γ_th) →
      (∀ u : Fin (N + 1), 0 < γ_hat u) →
      0 < K → 0 < m →
      ∀ α : Fin (N + 1) → ℝ,
        IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α →
        clusterSumSINR γ_tilde γ_hat K m α ≤
          clusterSumSINR γ_tilde γ_hat K m
            (optimalRISPartition C_a γ_th γ_tilde γ_hat K m)) := by
  intro h
  have hw := errata_prop1_unconstrained_sumSINR_suboptimal
  dsimp only at hw
  rcases hw with ⟨⟨hgt, hpos1⟩, hlt_thr, hγh_pos, _, _, _, _, hfeas_alt, _, _, _, hlt_sum⟩
  have hγt_pos : ∀ u : Fin 2, 0 < (![79 / 80, 39 / 40] : Fin 2 → ℝ) u :=
    forall_fin2 (by linarith) hpos1
  have hγt_mono : ∀ i j : Fin 2, i < j →
      (![79 / 80, 39 / 40] : Fin 2 → ℝ) j < (![79 / 80, 39 / 40] : Fin 2 → ℝ) i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hle := h 1 1 1 ![79 / 80, 39 / 40]
    ![11 / ((2 : ℝ) ^ 2 * nakagamiMoment 1 1), 160 / ((2 : ℝ) ^ 2 * nakagamiMoment 1 1)]
    2 (nakagamiMoment 1 1) (by norm_num) hγt_pos hγt_mono hlt_thr hγh_pos (by norm_num)
    (nakagamiMoment_pos zero_lt_one zero_lt_one) ![13 / 16, 3 / 16] hfeas_alt
  exact not_lt_of_ge hle hlt_sum

/-! ### Additional Compiling Counterexamples and End-to-End Joint Non-Vacuity -/

/-- **Statement Discrepancy Counterexample (`## Formalization Notes` §1 in
`Papers/arxiv_2505_00658/README.md`, Section II-A line 300)**: on a 2-UE cluster (`Fin 2`)
with continuous RIS allocation $\boldsymbol{\alpha} = (1/2, 1/2)$ (`IsTightRISAllocation` with
$\sum_u \alpha_u = 1$) and $K = 3 > 0$ RIS elements, the ceiling-rounded element counts sum to
$\lceil 3/2 \rceil + \lceil 3/2 \rceil = 2 + 2 = 4 > 3 = K$. -/
theorem errata_ceiling_allocatedElements_gt_total :
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let K : ℕ := 3
    IsTightRISAllocation Finset.univ α ∧
      IsFeasibleRISAllocation Finset.univ α ∧
      (∑ u : Fin 2, allocatedElements (α u) K) = 4 ∧
      (K : ℤ) < ∑ u : Fin 2, allocatedElements (α u) K := by
  intro α K
  have htight : IsTightRISAllocation Finset.univ α := by
    rw [isTightRISAllocation_iff]
    refine ⟨fun u _ ↦ forall_fin2 (P := fun u ↦ 0 ≤ α u ∧ α u ≤ 1)
      (by change (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1; norm_num)
      (by change (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1; norm_num) u, ?_⟩
    rw [Fin.sum_univ_two]; change (1 / 2 : ℝ) + 1 / 2 = 1; norm_num
  have hceil : allocatedElements (1 / 2 : ℝ) 3 = 2 := by
    rw [allocatedElements_def]
    refine Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsum : (∑ u : Fin 2, allocatedElements (α u) K) = 4 := by
    rw [Fin.sum_univ_two]
    change allocatedElements (1 / 2) 3 + allocatedElements (1 / 2) 3 = 4
    rw [hceil]; norm_num
  exact ⟨htight, htight.isFeasibleRISAllocation, hsum, by rw [hsum]; decide⟩

/-- **Statement Discrepancy Counterexample (`## Formalization Notes` §3 in
`Papers/arxiv_2505_00658/README.md`, Section II-C line 402)**: for unit-spread
($\Omega_1 = \Omega_2 = 1$) Rayleigh / Nakagami-$1$ fading ($f_1 = f_2 = 1$) and any positive array
size $K \ge 1$, the double-Nakagami moment factor satisfies $m = (\pi / 4)^2 < 1$, so the exact
i.i.d. second moment `cascadedArraySecondMoment K 1 1 m` strictly exceeds the mean-square
expression $K^2 m$. -/
theorem errata_cascadedArraySecondMoment_gt_sq_mean {K : ℕ} (hK : 0 < K) :
    let m : ℝ := nakagamiMoment 1 1
    m = (Real.pi / 4) ^ 2 ∧
      m < 1 ∧
      (K : ℝ) ^ 2 * m < cascadedArraySecondMoment K 1 1 m ∧
      cascadedArraySecondMoment K 1 1 m ≠ (K : ℝ) ^ 2 * m := by
  intro m
  have hm_eq : m = (Real.pi / 4) ^ 2 := nakagamiMoment_one_one
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hm_lt : m < 1 := by
    rw [hm_eq]
    nlinarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlt : (K : ℝ) ^ 2 * m < cascadedArraySecondMoment K 1 1 m := by
    rw [cascadedArraySecondMoment_def]
    have hdiff : 0 < (K : ℝ) * (1 - m) := mul_pos hK_pos (sub_pos.mpr hm_lt)
    nlinarith
  exact ⟨hm_eq, hm_lt, hlt, ne_of_gt hlt⟩

/-- **General Statement Discrepancy Counterexample (`## Formalization Notes` §3 in
`Papers/arxiv_2505_00658/README.md`, Section II-C line 402)**: for ALL positive
Nakagami-$f$ shape parameters $f_1, f_2 > 0$, positive spreads $\Omega_1, \Omega_2 > 0$, and array
size $K \ge 1$, the double-Nakagami moment factor satisfies $m < 1$, so the exact i.i.d. second
moment strictly exceeds the mean-square approximation $K^2 \Omega_1 \Omega_2 m$. -/
theorem errata_cascadedArraySecondMoment_gt_sq_mean_general {K : ℕ} (hK : 0 < K)
    {f₁ f₂ Ω₁ Ω₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) :
    let m : ℝ := nakagamiMoment f₁ f₂
    m < 1 ∧
      (K : ℝ) ^ 2 * Ω₁ * Ω₂ * m < cascadedArraySecondMoment K Ω₁ Ω₂ m ∧
      cascadedArraySecondMoment K Ω₁ Ω₂ m ≠ (K : ℝ) ^ 2 * Ω₁ * Ω₂ * m := by
  intro m
  have hm_lt : m < 1 := nakagamiMoment_lt_one hf₁ hf₂
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlt : (K : ℝ) ^ 2 * Ω₁ * Ω₂ * m < cascadedArraySecondMoment K Ω₁ Ω₂ m := by
    rw [cascadedArraySecondMoment_def]
    have hdiff : 0 < (K : ℝ) * Ω₁ * Ω₂ * (1 - m) := by
      have h1m : 0 < 1 - m := sub_pos.mpr hm_lt
      positivity
    nlinarith
  exact ⟨hm_lt, hlt, ne_of_gt hlt⟩

/-- Measure-theoretic second-moment discrepancy witness on `TauCeti.Probability.nakagamiMeasure`
(`## Formalization Notes` §3 in `Papers/arxiv_2505_00658/README.md`, Section II-C line 402): for
every $K \ge 1$ and independent Nakagami-$f$ element amplitudes $X_k \sim \mathrm{Nakagami}(f_1,
\Omega_1)$ and $Y_k \sim \mathrm{Nakagami}(f_2, \Omega_2)$ with $f_1, f_2, \Omega_1, \Omega_2 > 0$,
the exact second moment $\mathbb{E}[(\sum_{k=1}^K X_k Y_k)^2]$ is strictly greater than (and hence
not equal to) the mean-square expression $K^2 \Omega_1 \Omega_2 m$. -/
theorem errata_cascadedArraySecondMoment_measure_ne
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : MeasureTheory.Measure Ω₀}
    {K : ℕ} (hK : 0 < K) {X Y : Fin K → Ω₀ → ℝ} {f₁ Ω₁ f₂ Ω₂ : ℝ}
    (hf₁ : 0 < f₁) (hΩ₁ : 0 < Ω₁) (hf₂ : 0 < f₂) (hΩ₂ : 0 < Ω₂)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.nakagamiMeasure f₁ Ω₁) P)
    (hY : ∀ k, ProbabilityTheory.HasLaw (Y k) (TauCeti.Probability.nakagamiMeasure f₂ Ω₂) P)
    (hindep_xy : ∀ k, ProbabilityTheory.IndepFun (X k) (Y k) P)
    (hindep_elem : ∀ k l, k ≠ l →
      ProbabilityTheory.IndepFun (fun ω ↦ X k ω * Y k ω) (fun ω ↦ X l ω * Y l ω) P) :
    (K : ℝ) ^ 2 * Ω₁ * Ω₂ * nakagamiMoment f₁ f₂ <
      ∫ ω, (∑ k : Fin K, X k ω * Y k ω) ^ 2 ∂P ∧
    ∫ ω, (∑ k : Fin K, X k ω * Y k ω) ^ 2 ∂P ≠
      (K : ℝ) ^ 2 * Ω₁ * Ω₂ * nakagamiMoment f₁ f₂ := by
  have hint := integral_sq_sum_mul_of_hasLaw_nakagamiMeasure hf₁ hΩ₁ hf₂ hΩ₂ hX hY hindep_xy
    hindep_elem
  have hgen := errata_cascadedArraySecondMoment_gt_sq_mean_general hK hf₁ hf₂ hΩ₁ hΩ₂
  dsimp only at hgen
  rw [hint.2]
  exact ⟨hgen.2.1, hgen.2.2⟩

/-- **Statement Discrepancy Counterexample (`## Formalization Notes` §2 in
`Papers/arxiv_2505_00658/README.md`, Section II-C line 370)**: under the paper's polar
channel convention $g^{(k)} = |g^{(k)}| e^{-j\phi^{(k)}}$ and $h^{(k)} = |h^{(k)}| e^{-j\psi^{(k)}}$
(lines 311–312), applying the literal printed phase formula $\theta^{(r)}_{i,k} = \arg[h_{i,a}] -
(\phi^{(k)}_{i,r} + \psi^{(k)}_{r,a})$ on a 2-element RIS with unit amplitudes, $\arg[h_{i,a}] =
0$, and phases $\phi = \psi = (0, \pi / 4)$ produces total destructive cancellation
(`risCascadedGain = 0`), whereas the repaired sign $\theta^{(k)}_{i,r} = \arg[h_{i,a}] +
(\phi^{(k)}_{i,r} + \psi^{(k)}_{r,a})$ (`directAlignedPhase` / `cophasedPhase`) achieves coherent
maximum gain $2$. -/
theorem errata_phaseShift_minus_sign_fails_cophasing :
    let amp_g : Fin 2 → ℝ := ![1, 1]
    let amp_h : Fin 2 → ℝ := ![1, 1]
    let φ : Fin 2 → ℝ := ![0, Real.pi / 4]
    let ψ : Fin 2 → ℝ := ![0, Real.pi / 4]
    let θ_lit : Fin 2 → ℝ := fun k ↦ 0 - (φ k + ψ k)
    let θ_rep : Fin 2 → ℝ := fun k ↦ directAlignedPhase 0 (φ k) (ψ k)
    risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
        (fun k ↦ polarChannel (amp_h k) (ψ k)) θ_lit = 0 ∧
      risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
        (fun k ↦ polarChannel (amp_h k) (ψ k)) θ_rep = (2 : ℂ) ∧
      ‖risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
          (fun k ↦ polarChannel (amp_h k) (ψ k)) θ_lit‖ <
        cophasedCascadedGain amp_g amp_h := by
  intro amp_g amp_h φ ψ θ_lit θ_rep
  have hlit :
      risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
        (fun k ↦ polarChannel (amp_h k) (ψ k)) θ_lit = 0 := by
    rw [risCascadedGain_def, Fin.sum_univ_two]
    simp only [amp_g, amp_h, φ, ψ, θ_lit, polarChannel_def, risReflectionCoeff_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_mul, zero_sub]
    rw [show -Complex.I * ((0 : ℝ) : ℂ) = 0 by simp,
      show Complex.I * ((-(0 + 0) : ℝ) : ℂ) = 0 by simp,
      Complex.exp_zero, mul_one, mul_one]
    rw [← Complex.exp_add, ← Complex.exp_add]
    have hexp :
        -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
          Complex.I * ((-(Real.pi / 4 + Real.pi / 4) : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hrep :
      risCascadedGain (fun k ↦ polarChannel (amp_g k) (φ k))
        (fun k ↦ polarChannel (amp_h k) (ψ k)) θ_rep = (2 : ℂ) := by
    rw [risCascadedGain_directAligned, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      cophasedCascadedGain_def, Fin.sum_univ_two]
    simp [amp_g, amp_h]; norm_num
  have hcoh : cophasedCascadedGain amp_g amp_h = 2 := by
    rw [cophasedCascadedGain_def, Fin.sum_univ_two]
    simp [amp_g, amp_h]; norm_num
  exact ⟨hlit, hrep, by rw [hlit, norm_zero, hcoh]; norm_num⟩

/-- Helper lemma: on any 2-vertex type $T$ (`Fintype.card T = 2`) with uniform off-diagonal weight
$w$, `algebraicConnectivity (graphLaplacian ...)` equals $2 w$. -/
private theorem algebraicConnectivity_two_vertex_const
    {T : Type*} [Fintype T] [DecidableEq T] (hcard : Fintype.card T = 2) (w : ℝ) :
    algebraicConnectivity (graphLaplacian (fun x y : T ↦ if x = y then 0 else w)) = 2 * w := by
  rw [algebraicConnectivity_def]
  have hne : (FiedlerSphere T).Nonempty := fiedlerSphere_nonempty (by omega)
  have hquad : ∀ {f : T → ℝ}, f ∈ FiedlerSphere T →
      laplacianQuadraticForm (graphLaplacian (fun x y : T ↦ if x = y then 0 else w)) f = 2 * w := by
    intro f hf
    have hsymm : ∀ x y : T,
        (if x = y then (0 : ℝ) else w) = (if y = x then 0 else w) := fun x y ↦ by
      by_cases h : x = y <;> simp [h, eq_comm]
    have hsymm1 : ∀ x y : T,
        (if x = y then (0 : ℝ) else 1) = (if y = x then 0 else 1) := fun x y ↦ by
      by_cases h : x = y <;> simp [h, eq_comm]
    have hq1 := laplacianQuadraticForm_completeGraph_eq_card hf
    rw [laplacianQuadraticForm_graphLaplacian hsymm1, hcard] at hq1
    rw [laplacianQuadraticForm_graphLaplacian hsymm]
    have hmul :
        (∑ x : T, ∑ y : T, (if x = y then (0 : ℝ) else w) * (f x - f y) ^ 2) =
          w * ∑ x : T, ∑ y : T, (if x = y then (0 : ℝ) else 1) * (f x - f y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : x = y <;> simp [h]
    have hsum4 :
        (∑ u : T, ∑ v : T, (if u = v then (0 : ℝ) else 1) * (f u - f v) ^ 2) = 4 := by
      push_cast at hq1; linarith
    rw [hmul, hsum4]; ring
  have himg :
      laplacianQuadraticForm (graphLaplacian (fun x y : T ↦ if x = y then 0 else w)) ''
        FiedlerSphere T = {2 * w} := by
    ext v
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact hquad hf
    · rintro rfl; rcases hne with ⟨f, hf⟩; exact ⟨f, hf, hquad hf⟩
  rw [himg, csInf_singleton]

/-- **Statement Discrepancy Counterexample (`## Formalization Notes` §4 in
`Papers/arxiv_2505_00658/README.md`, Section IV line 626 & Algorithm 2 line 667)**: on a
connected 3-node weighted graph (`Fin 3`) with positive edge weights $W(0, 1) = W(0, 2) = 1$ and
$W(1, 2) = 2$, UAV $0$ has strictly higher reliability than UAV $1$ ($C_0 = 4 > 2 = C_1$, i.e.
`IsMoreReliable W 0 1`), yet for $R = 1$ on candidate UAV pool $A_0 = \{0, 1\}$, the ascending
selection `IsReliabilityTopSelection` uniquely selects $\{1\}$ (the less reliable UAV), whereas
`IsMostReliableUAVSelection` uniquely selects $\{0\}$ (the more reliable UAV). -/
theorem errata_uav_sortAscend_selects_least_reliable :
    let W : Fin 3 → Fin 3 → ℝ := fun x y ↦
      if x = y then 0 else if (x = 0 ∨ y = 0) then 1 else 2
    let A₀ : Finset (Fin 3) := {0, 1}
    nodeReliability W 0 = 4 ∧
      nodeReliability W 1 = 2 ∧
      IsMoreReliable W 0 1 ∧
      IsReliabilityTopSelection W A₀ 1 {1} ∧
      ¬ IsReliabilityTopSelection W A₀ 1 {0} ∧
      IsMostReliableUAVSelection W A₀ 1 {0} ∧
      ¬ IsMostReliableUAVSelection W A₀ 1 {1} := by
  intro W A₀
  have hC0 : nodeReliability W 0 = 4 := by
    rw [nodeReliability_def, deletedGraphLaplacian_def]
    have hcard0 : Fintype.card {w : Fin 3 // w ≠ 0} = 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; rfl
    have hW0 : deletedGraphWeights W 0 =
        fun x y : {w : Fin 3 // w ≠ 0} ↦ if x = y then (0 : ℝ) else 2 := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      rw [deletedGraphWeights_apply]
      change (if x = y then (0 : ℝ) else if x = 0 ∨ y = 0 then 1 else 2) =
        if (⟨x, hx⟩ : {w : Fin 3 // w ≠ 0}) = ⟨y, hy⟩ then 0 else 2
      simp [Subtype.ext_iff, hx, hy]
    rw [hW0, algebraicConnectivity_two_vertex_const hcard0 2]; norm_num
  have hC1 : nodeReliability W 1 = 2 := by
    rw [nodeReliability_def, deletedGraphLaplacian_def]
    have hcard1 : Fintype.card {w : Fin 3 // w ≠ 1} = 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; rfl
    have hW1 : deletedGraphWeights W 1 =
        fun x y : {w : Fin 3 // w ≠ 1} ↦ if x = y then (0 : ℝ) else 1 := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      rw [deletedGraphWeights_apply]
      change (if x = y then (0 : ℝ) else if x = 0 ∨ y = 0 then 1 else 2) =
        if (⟨x, hx⟩ : {w : Fin 3 // w ≠ 1}) = ⟨y, hy⟩ then 0 else 1
      simp only [Subtype.mk.injEq]
      fin_cases x <;> fin_cases y <;> simp_all
    rw [hW1, algebraicConnectivity_two_vertex_const hcard1 1]; norm_num
  have hmore : IsMoreReliable W 0 1 := by rw [isMoreReliable_iff, hC0, hC1]; norm_num
  have hasc1 : IsReliabilityTopSelection W A₀ 1 {1} := by
    rw [isReliabilityTopSelection_iff]
    refine ⟨by decide, by decide, fun a ha a' ha' hnot ↦ ?_⟩
    have ha1 : a = 1 := Finset.mem_singleton.mp ha
    subst ha1
    rcases Finset.mem_insert.mp ha' with rfl | hmem1
    · linarith [hC0, hC1]
    · exact False.elim (hnot hmem1)
  have hnot_asc0 : ¬ IsReliabilityTopSelection W A₀ 1 {0} := by
    rw [isReliabilityTopSelection_iff]
    rintro ⟨_, _, hdom⟩
    have hle := hdom 0 (by decide) 1 (by decide) (by decide)
    linarith [hC0, hC1]
  have hdesc0 : IsMostReliableUAVSelection W A₀ 1 {0} := by
    rw [isMostReliableUAVSelection_iff]
    refine ⟨by decide, by decide, fun a ha a' ha' hnot ↦ ?_⟩
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    rcases Finset.mem_insert.mp ha' with rfl | hmem1
    · exact False.elim (hnot (Finset.mem_singleton_self 0))
    · have ha'1 : a' = 1 := Finset.mem_singleton.mp hmem1
      subst ha'1; linarith [hC0, hC1]
  have hnot_desc1 : ¬ IsMostReliableUAVSelection W A₀ 1 {1} := by
    rw [isMostReliableUAVSelection_iff]
    rintro ⟨_, _, hdom⟩
    have hle := hdom 1 (by decide) 0 (by decide) (by decide)
    linarith [hC0, hC1]
  exact ⟨hC0, hC1, hmore, hasc1, hnot_asc0, hdesc0, hnot_desc1⟩

/-- **Statement Discrepancy Counterexample (`## Formalization Notes` §5.3 in
`Papers/arxiv_2505_00658/README.md`, Section V proof line 773)**: in a 4-UE cluster
(`Fin 4`) with strictly ordered direct-link SNRs $\tilde{\gamma}_0 = 3/2 > \tilde{\gamma}_1 = 3/5 >
\tilde{\gamma}_2 = 2/5 > \tilde{\gamma}_3 = 1/5 > 0$ and threshold
$C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}} = 1$, the strongest user satisfies
$\tilde{\gamma}_0 \ge C_a \gamma^{\mathrm{RIS}}_{\mathrm{th}}$. Setting $\alpha_0 = 0$ as written in
line 773 yields $\gamma^{(r,\mathrm{SIC})}_0 = 3/16 < 1$, violating $\mathrm{C}^2_1$
(`¬ IsFeasibleRISPartition`), whereas `optimalRISPartition` sets $\alpha^*_0 = 7/10$, satisfies
`IsFeasibleRISPartition`, and achieves strictly larger cluster sum-SINR ($153/16 > 51/16$). -/
theorem errata_prop1_ue1_zero_branch_infeasible :
    let C_a : ℝ := 1
    let γ_th : ℝ := 1
    let K : ℕ := 10
    let m : ℝ := nakagamiMoment 1 1
    let γ_tilde : Fin 4 → ℝ := ![3 / 2, 3 / 5, 2 / 5, 1 / 5]
    let γ_hat : Fin 4 → ℝ :=
      ![100 / ((K : ℝ) ^ 2 * m), 340 / ((K : ℝ) ^ 2 * m),
        160 / ((K : ℝ) ^ 2 * m), 80 / ((K : ℝ) ^ 2 * m)]
    let α_star : Fin 4 → ℝ := optimalRISPartition C_a γ_th γ_tilde γ_hat K m
    let α_zero0 : Fin 4 → ℝ := ![0, 1 / 10, 1 / 10, 1 / 10]
    C_a * γ_th ≤ γ_tilde 0 ∧
      (γ_tilde 0 > γ_tilde 1 ∧ γ_tilde 1 > γ_tilde 2 ∧
        γ_tilde 2 > γ_tilde 3 ∧ γ_tilde 3 > 0) ∧
      α_star 0 = 7 / 10 ∧
      sicSINR γ_tilde γ_hat K m α_zero0 0 = 3 / 16 ∧
      ¬ IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_zero0 ∧
      IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star ∧
      clusterSumSINR γ_tilde γ_hat K m α_zero0 <
        clusterSumSINR γ_tilde γ_hat K m α_star := by
  intro C_a γ_th K m γ_tilde γ_hat α_star α_zero0
  have hm : 0 < m := nakagamiMoment_pos zero_lt_one zero_lt_one
  have hKm_pos : 0 < (K : ℝ) ^ 2 * m := by positivity
  have hKm_ne : (K : ℝ) ^ 2 * m ≠ 0 := ne_of_gt hKm_pos
  have hA3 : (K : ℝ) ^ 2 * m * γ_hat 3 = 80 := mul_div_cancel₀ 80 hKm_ne
  have hA2 : (K : ℝ) ^ 2 * m * γ_hat 2 = 160 := mul_div_cancel₀ 160 hKm_ne
  have hA1 : (K : ℝ) ^ 2 * m * γ_hat 1 = 340 := mul_div_cancel₀ 340 hKm_ne
  have hA0 : (K : ℝ) ^ 2 * m * γ_hat 0 = 100 := mul_div_cancel₀ 100 hKm_ne
  have hα3 : α_star 3 = 1 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 3 = 1 / 10
    rw [optimalRISPartition_fin4_ue4 C_a γ_th γ_tilde γ_hat (by linarith [hA3]), hA3]
    change (if (1 : ℝ) * 1 ≤ 1 / 5 then (0 : ℝ) else √((1 * 1 - 1 / 5) / 80)) = 1 / 10
    have hnot : ¬ ((1 : ℝ) * 1 ≤ 1 / 5) := by norm_num
    simp only [hnot, ↓reduceIte]
    have hval : ((1 : ℝ) * 1 - 1 / 5) / 80 = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [hval, Real.sqrt_sq (by norm_num)]
  have hα2 : α_star 2 = 1 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 2 = 1 / 10
    rw [optimalRISPartition_fin4_ue3]
    change √(posPart ((C_a * γ_th *
      (γ_tilde 3 + (α_star 3) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 3) + 1) - γ_tilde 2) /
      ((K : ℝ) ^ 2 * m * γ_hat 2))) = 1 / 10
    rw [hα3, hA3, hA2]
    change √(posPart ((1 * 1 * (1 / 5 + (1 / 10) ^ 2 * 80 + 1) - 2 / 5) / 160)) = 1 / 10
    have hval :
        ((1 : ℝ) * 1 * (1 / 5 + (1 / 10) ^ 2 * 80 + 1) - 2 / 5) / 160 = (1 / 10 : ℝ) ^ 2 := by
      norm_num
    rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have hα1 : α_star 1 = 1 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 1 = 1 / 10
    rw [optimalRISPartition_fin4_ue2]
    change √(posPart ((C_a * γ_th *
      ((γ_tilde 2 + (α_star 2) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 2)) +
        (γ_tilde 3 + (α_star 3) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 3)) + 1) - γ_tilde 1) /
      ((K : ℝ) ^ 2 * m * γ_hat 1))) = 1 / 10
    rw [hα3, hα2, hA3, hA2, hA1]
    change √(posPart ((1 * 1 * ((2 / 5 + (1 / 10) ^ 2 * 160) +
      (1 / 5 + (1 / 10) ^ 2 * 80) + 1) - 3 / 5) / 340)) = 1 / 10
    have hval :
        ((1 : ℝ) * 1 * ((2 / 5 + (1 / 10) ^ 2 * 160) + (1 / 5 + (1 / 10) ^ 2 * 80) + 1) - 3 / 5) /
          340 = (1 / 10 : ℝ) ^ 2 := by norm_num
    rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
  have hα0 : α_star 0 = 7 / 10 := by
    change optimalRISPartition C_a γ_th γ_tilde γ_hat K m 0 = 7 / 10
    rw [optimalRISPartition_fin4_ue1]
    change 1 - α_star 1 - α_star 2 - α_star 3 = 7 / 10
    rw [hα1, hα2, hα3]; norm_num
  have hA_all : ∀ u' : Fin 4, u' ≠ 0 → 0 < (K : ℝ) ^ 2 * m * γ_hat u' :=
    forall_fin4 (fun h ↦ False.elim (h rfl)) (fun _ ↦ by linarith [hA1])
      (fun _ ↦ by linarith [hA2]) (fun _ ↦ by linarith [hA3])
  have hγt_pow : ∀ u' : Fin 4, u' ≠ 0 →
      γ_tilde u' ≤ C_a * γ_th * (1 + C_a * γ_th) ^ (3 - u'.val) :=
    forall_fin4 (fun h ↦ False.elim (h rfl))
      (fun _ ↦ by change (3 / 5 : ℝ) ≤ 1 * 1 * (1 + 1 * 1) ^ 2; norm_num)
      (fun _ ↦ by change (2 / 5 : ℝ) ≤ 1 * 1 * (1 + 1 * 1) ^ 1; norm_num)
      (fun _ ↦ by change (1 / 5 : ℝ) ≤ 1 * 1 * (1 + 1 * 1) ^ 0; norm_num)
  have hI0 := sicInterference_optimalRISPartition_add_one_eq_pow C_a γ_th hA_all hγt_pow 0
  have hfilter0 :
      Finset.univ.filter (fun u' : Fin 4 ↦ (0 : Fin 4) < u') = ({1, 2, 3} : Finset (Fin 4)) := by
    decide
  have hI_zero0_eq :
      sicInterference γ_tilde γ_hat K m α_zero0 0 =
        sicInterference γ_tilde γ_hat K m α_star 0 := by
    simp_rw [sicInterference_def, userEffectivePower_def]
    rw [hfilter0, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hα1, hα2, hα3]
    rfl
  have hsinr_zero0 : sicSINR γ_tilde γ_hat K m α_zero0 0 = 3 / 16 := by
    rw [sicSINR_def, hI_zero0_eq, hI0, userEffectivePower_eq_add_mul_risGainFactor,
      risGainFactor_def]
    change ((3 / 2 : ℝ) + 0 ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 0)) / (1 + 1 * 1) ^ (3 - 0) = 3 / 16
    rw [hA0]; norm_num
  have hnot_feas : ¬ IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_zero0 := by
    intro hf
    have h0 := ((isFeasibleRISPartition_iff _ _ _ _ _ _ _).mp hf).1 0
    rw [hsinr_zero0] at h0; norm_num [C_a, γ_th] at h0
  have hsinr_star0 : sicSINR γ_tilde γ_hat K m α_star 0 = 101 / 16 := by
    change sicSINR γ_tilde γ_hat K m (optimalRISPartition C_a γ_th γ_tilde γ_hat K m) 0 = 101 / 16
    rw [sicSINR_def, hI0, userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def]
    change (γ_tilde 0 + (α_star 0) ^ 2 * ((K : ℝ) ^ 2 * m * γ_hat 0)) /
      (1 + C_a * γ_th) ^ (3 - 0) = 101 / 16
    rw [hα0, hA0]
    change ((3 / 2 : ℝ) + (7 / 10) ^ 2 * 100) / (1 + 1 * 1) ^ (3 - 0) = 101 / 16; norm_num
  have hbudget :
      ∑ u' ∈ Finset.univ.filter (fun u' : Fin 4 ↦ (0 : Fin 4) < u'), α_star u' ≤ 1 := by
    rw [hfilter0, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hα1, hα2, hα3]
    norm_num
  have hγt_nonneg : ∀ u : Fin 4, 0 ≤ γ_tilde u :=
    forall_fin4 (by change (0 : ℝ) ≤ 3 / 2; norm_num) (by change (0 : ℝ) ≤ 3 / 5; norm_num)
      (by change (0 : ℝ) ≤ 2 / 5; norm_num) (by change (0 : ℝ) ≤ 1 / 5; norm_num)
  have hγh_pos : ∀ u : Fin 4, 0 < γ_hat u :=
    forall_fin4 (div_pos (by norm_num) hKm_pos) (div_pos (by norm_num) hKm_pos)
      (div_pos (by norm_num) hKm_pos) (div_pos (by norm_num) hKm_pos)
  have hfeas_star : IsFeasibleRISPartition C_a γ_th γ_tilde γ_hat K m α_star :=
    isFeasibleRISPartition_optimalRISPartition hγt_nonneg (fun u _ ↦ hγh_pos u)
      (by decide) hm hbudget (by rw [hsinr_star0]; norm_num [C_a, γ_th])
  have hweaker_eq : ∀ u : Fin 4, u ≠ 0 →
      sicSINR γ_tilde γ_hat K m α_zero0 u = sicSINR γ_tilde γ_hat K m α_star u := by
    intro u hu
    have hα_eq : ∀ v : Fin 4, v ≠ 0 → α_zero0 v = α_star v :=
      forall_fin4 (fun h ↦ False.elim (h rfl)) (fun _ ↦ hα1.symm)
        (fun _ ↦ hα2.symm) (fun _ ↦ hα3.symm)
    rw [sicSINR_def, sicSINR_def, userEffectivePower_def, userEffectivePower_def, hα_eq u hu]
    congr 2
    simp_rw [sicInterference_def, userEffectivePower_def]
    refine Finset.sum_congr rfl fun u' hu' ↦ ?_
    have hu'_ne : u' ≠ 0 :=
      Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) (Finset.mem_filter.mp hu').2)
    rw [hα_eq u' hu'_ne]
  have hsum_lt :
      clusterSumSINR γ_tilde γ_hat K m α_zero0 < clusterSumSINR γ_tilde γ_hat K m α_star := by
    rw [clusterSumSINR_def, clusterSumSINR_def, Fin.sum_univ_four, Fin.sum_univ_four,
      hweaker_eq 1 (by decide), hweaker_eq 2 (by decide), hweaker_eq 3 (by decide),
      hsinr_zero0, hsinr_star0]
    linarith
  refine ⟨by change (1 : ℝ) * 1 ≤ 3 / 2; norm_num,
    by change (3 / 2 : ℝ) > 3 / 5 ∧ (3 / 5 : ℝ) > 2 / 5 ∧ (2 / 5 : ℝ) > 1 / 5 ∧ (1 / 5 : ℝ) > 0
       norm_num,
    hα0, hsinr_zero0, hnot_feas, hfeas_star, hsum_lt⟩

/-- **End-to-End Multi-Node Network Joint Non-Vacuity Theorem**: on a 4-node network graph
(`V = Fin 4`) with unit complete-graph weights $W(x, y) = \mathbf{1}_{x \ne y}$, 1 RIS (`Fin 1`),
dense total user count $U = 5 > 1 \times 1$, UAV set $A_{\mathrm{set}} = \{0\}$ ($C_0 = 3 > 0$),
2-round LSA NOMA cluster $U_{\mathrm{set}}(0) = \{1, 2\}$ ($U_r = 2$), $K = 2$, $m =
\mathrm{nakagamiMoment}(1, 1) > 0$, and $\gamma_{\mathrm{th}} = 1 / 6 > 0$:
`IsDenseNetwork`, `IsFeasibleLSAMatrix`, `IsFeasibleClusteringSubproblem`, `IsFeasibleJointProblem`
(all constraints $\mathrm{C}_1$–$\mathrm{C}_9$), `HasConvergedConnectivity`, and network algebraic
connectivity gain $\lambda_2(\mathbf{L}_{\mathrm{org}}) \le
\mathrm{jointConnectivityObjective}$ all hold simultaneously. -/
theorem intendedDomain_nonvacuity_joint_problem :
    let W : Fin 4 → Fin 4 → ℝ := fun x y ↦ if x = y then 0 else 1
    let R_set : Finset (Fin 1) := Finset.univ
    let A_set : Finset (Fin 4) := {0}
    let u_sorted : Fin (2 * 1) → Fin 4 := ![1, 2]
    let σ : (i : Fin 2) → (Fin 1 ≃ ueRoundSlice u_sorted i) := fun i ↦
      { toFun := fun j ↦ ⟨u_sorted (ueRoundIndex i j), mem_ueRoundSlice_iff.mpr ⟨j, rfl⟩⟩
        invFun := fun _ ↦ 0
        left_inv := fun j ↦ Subsingleton.elim _ _
        right_inv := fun x ↦ by
          rcases mem_ueRoundSlice_iff.mp x.2 with ⟨j, hj⟩
          apply Subtype.ext
          simpa [Subsingleton.elim j 0] using hj }
    let U_set : Fin 1 → Finset (Fin 4) := fun _ ↦ {1, 2}
    let ord : (r : Fin 1) → (Fin 2 ≃ U_set r) := fun _ ↦
      { toFun := Fin.cases ⟨1, by decide⟩ (fun _ ↦ ⟨2, by decide⟩)
        invFun := fun x ↦ if x.val = 1 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by
          rcases x with ⟨v, hv⟩
          have hv0 : v ∈ ({1, 2} : Finset (Fin 4)) := hv
          have hv' : v = 1 ∨ v = 2 := by simpa using hv0
          rcases hv' with rfl | rfl <;> rfl }
    let Z : Fin 1 → Fin 4 → ℝ := multiRoundNOMA_Z (ueRoundSlice u_sorted) σ
    let X : Fin 1 → Fin 4 → ℝ := uavRISMatrix R_set (fun _ ↦ 0)
    let K : ℕ := 2
    let m : ℝ := nakagamiMoment 1 1
    let γ_th : ℝ := 1 / 6
    let γ_tilde : Fin 4 → Fin 4 → ℝ := fun u _ ↦ if u = 1 then 2 / 5 else 1 / 4
    let γ_hat : Fin 1 → Fin 4 → Fin 4 → ℝ := fun _ _ _ ↦ 1 / m
    let α_ord : Fin 1 → Fin 4 → Fin 2 → ℝ :=
      clusterOptimalAlphaOrd W γ_th U_set ord γ_tilde γ_hat K m
    IsDenseNetwork 5 1 1 ∧
      0 < nodeReliability W 0 ∧
      IsFeasibleLSAMatrix (permLSAMatrix (σ 0)) ∧
      IsFeasibleJointProblem W R_set Finset.univ U_set A_set 2 Z X
        (clusterRISAlpha U_set ord α_ord)
        (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord) γ_th ∧
      algebraicConnectivity (graphLaplacian W) ≤
        jointConnectivityObjective (graphLaplacian W) R_set U_set A_set Z X
          (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord) ∧
      HasConvergedConnectivity
        (jointConnectivityObjective (graphLaplacian W) R_set U_set A_set Z X
          (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord))
        (jointConnectivityObjective (graphLaplacian W) R_set U_set A_set Z X
          (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord)) (1 / 100) := by
  intro W R_set A_set u_sorted σ U_set ord Z X K m γ_th γ_tilde γ_hat α_ord
  have hCa : nodeReliability W 0 = 3 := nodeReliability_completeGraph_fin4 0
  have hm : 0 < m := nakagamiMoment_pos zero_lt_one zero_lt_one
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hu_inj : Function.Injective u_sorted := by decide
  have hInj_uav : Set.InjOn (fun _ : Fin 1 ↦ (0 : Fin 4)) (R_set : Set (Fin 1)) :=
    fun r₁ _ r₂ _ _ ↦ Subsingleton.elim r₁ r₂
  have hjoint_clust :=
    algorithm2_joint_clustering_constraints R_set Finset.univ U_set A_set hInj_uav hu_inj σ
  have hPart : ∀ r ∈ R_set, ∀ a ∈ A_set,
      IsFeasibleRISPartition (nodeReliability W a) γ_th
        (fun i ↦ γ_tilde (ord r i).val a) (fun i ↦ γ_hat r (ord r i).val a) K m (α_ord r a) := by
    intro r _ a ha
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    subst ha0
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    have hgt_eq : (fun i : Fin 2 ↦ γ_tilde (ord 0 i).val 0) = ![2 / 5, 1 / 4] := by
      ext i; fin_cases i <;> rfl
    have hgh_eq : (fun i : Fin 2 ↦ γ_hat 0 (ord 0 i).val 0) = (fun _ : Fin 2 ↦ 1 / m) := rfl
    dsimp only [α_ord, γ_th, K]
    rw [clusterOptimalAlphaOrd_def, hCa, hgt_eq, hgh_eq]
    have h1_ne : (1 : Fin 2) ≠ 0 := by decide
    have h1_last : (1 : Fin 2) = Fin.last 1 := rfl
    have hA : ((2 : ℕ) : ℝ) ^ 2 * m * (1 / m) = 4 := by
      rw [mul_assoc, mul_one_div_cancel hm_ne]; norm_num
    set α_s : Fin 2 → ℝ :=
      optimalRISPartition 3 (1 / 6) ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m
    have hα1 : α_s 1 = 1 / 4 := by
      change optimalRISPartition 3 (1 / 6) ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m 1 = 1 / 4
      rw [optimalRISPartition_eq_step 3 (1 / 6) ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m h1_ne,
        weakerUserOptimalAlphaStep_def, risGainFactor_def, h1_last, sicInterference_last,
        ← h1_last, hA]
      have hval : ((3 : ℝ) * (1 / 6) * (0 + 1) - 1 / 4) / 4 = (1 / 4 : ℝ) ^ 2 := by norm_num
      change √(posPart ((3 * (1 / 6) * (0 + 1) - 1 / 4) / 4)) = 1 / 4
      rw [hval, posPart_of_nonneg (by positivity), Real.sqrt_sq (by norm_num)]
    have hfilter :
        Finset.univ.filter (fun u' : Fin 2 ↦ (0 : Fin 2) < u') = ({1} : Finset (Fin 2)) := by
      decide
    have hα0 : α_s 0 = 3 / 4 := by
      change optimalRISPartition 3 (1 / 6) ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m 0 = 3 / 4
      rw [optimalRISPartition_zero, hfilter, Finset.sum_singleton]
      change 1 - α_s 1 = 3 / 4
      rw [hα1]; norm_num
    have hpow1 : userEffectivePower ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m α_s 1 = 1 / 2 := by
      rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα1]
      change (1 / 4 : ℝ) + (1 / 4) ^ 2 * (((2 : ℕ) : ℝ) ^ 2 * m * (1 / m)) = 1 / 2
      rw [hA]; norm_num
    have hpow0 : userEffectivePower ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m α_s 0 = 53 / 20 := by
      rw [userEffectivePower_eq_add_mul_risGainFactor, risGainFactor_def, hα0]
      change (2 / 5 : ℝ) + (3 / 4) ^ 2 * (((2 : ℕ) : ℝ) ^ 2 * m * (1 / m)) = 53 / 20
      rw [hA]; norm_num
    have hsinr0 : sicSINR ![2 / 5, 1 / 4] (fun _ ↦ 1 / m) 2 m α_s 0 = 53 / 30 := by
      rw [sicSINR_def, sicInterference_def, hfilter, Finset.sum_singleton, hpow0, hpow1]; norm_num
    have hbudget :
        ∑ u' ∈ Finset.univ.filter (fun u' : Fin 2 ↦ (0 : Fin 2) < u'), α_s u' ≤ 1 := by
      rw [hfilter, Finset.sum_singleton, hα1]; norm_num
    exact isFeasibleRISPartition_optimalRISPartition
      (forall_fin2 (by change (0 : ℝ) ≤ 2 / 5; norm_num) (by change (0 : ℝ) ≤ 1 / 4; norm_num))
      (fun _ _ ↦ div_pos zero_lt_one hm) (by decide) hm hbudget
      (by rw [hsinr0]; norm_num)
  have hJoint : IsFeasibleJointProblem W R_set Finset.univ U_set A_set 2 Z X
      (clusterRISAlpha U_set ord α_ord)
      (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord) γ_th :=
    isFeasibleJointProblem_of_clusterRISPartitions W R_set Finset.univ U_set A_set 2 ord
      γ_tilde γ_hat K m γ_th
      hjoint_clust.2.2.1 hjoint_clust.2.2.2.1 hjoint_clust.2.2.2.2.1
      hjoint_clust.2.2.2.2.2.1 hjoint_clust.2.2.2.2.2.2.1 hjoint_clust.2.2.2.2.2.2.2
      (fun r _ a _ ↦ hjoint_clust.2.1 r a) (fun r _ u _ ↦ hjoint_clust.1 r u) hPart
  have hsymm : ∀ x y : Fin 4, W x y = W y x := fun x y ↦ by
    by_cases h : x = y <;> simp [W, h, eq_comm]
  have hW_nonneg : ∀ x y : Fin 4, 0 ≤ W x y := fun x y ↦ by
    by_cases h : x = y <;> simp [W, h]
  have hgain :
      algebraicConnectivity (graphLaplacian W) ≤
        jointConnectivityObjective (graphLaplacian W) R_set U_set A_set Z X
          (clusterSICSINR U_set ord γ_tilde γ_hat K m α_ord) := by
    refine algebraicConnectivity_le_jointConnectivityObjective (by decide)
      (bddBelow_graphLaplacian_fiedlerSphere hsymm hW_nonneg) R_set U_set A_set
      (fun r _ u _ ↦ multiRoundNOMA_Z_nonneg (ueRoundSlice u_sorted) σ r u)
      (fun r _ a _ ↦ uavRISMatrix_nonneg R_set (fun _ ↦ 0) r a) ?_
    intro r _ a _ u hu
    rw [clusterSICSINR_of_mem _ _ _ _ _ _ _ _ _ hu]
    exact sicSINR_nonneg K (α_ord r a) ((ord r).symm ⟨u, hu⟩)
      (fun i ↦ by dsimp [γ_tilde]; split_ifs <;> norm_num)
      (fun _ ↦ le_of_lt (div_pos zero_lt_one hm)) (le_of_lt hm)
  exact ⟨by rw [isDenseNetwork_iff]; decide, by linarith [hCa],
    isFeasibleLSAMatrix_permLSAMatrix (σ 0), hJoint, hgain,
    hasConvergedConnectivity_self (by norm_num) _⟩

end Papers.arxiv_2505_00658
