module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11396.HJBPde
public import Papers.arxiv_2510_11396.Schemes

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Counterexamples for Literal Statement Discrepancies in arXiv:2510.11396

Formal disproofs on canonical `State3`, `WteParams`, `wteField`, `wteHamiltonian`,
`llfHamiltonian`, `wteUpwindHam`, and `nonAnticipativeValue` carriers demonstrating why each
repaired mathematical statement in the formalization departs from a literal formula in
`elsarticle-template-num.tex`.

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

- **Assumption (A1) global Lipschitz & linear-growth failures**:
  `wteField_not_lipschitzOn_nonnegOrthant3_fixed`, `wteField_not_lipschitzOn_nonnegOrthant3`,
  `wteField_not_linearGrowth_nonnegOrthant3`.
- **Hamiltonian convexity & coercivity failures (Theorem `\label{thm:HJB}`, Step 3)**:
  `wteHamiltonian_not_convexOn`, `wteHamiltonian_not_convexOn_table2Params`,
  `wteHamiltonian_ray_neg_one_eq_zero`, `wteHamiltonian_ray_one_eq_neg`,
  `wteHamiltonian_not_coercive`, `wteHamiltonian_not_bddBelow`.
- **Literal explicit Hamiltonian discrepancy (Section 3.5)**:
  `literalSec35Ham`, `literalSec35Ham_def`, `literalSec35Ham_ne_wteHamiltonian`.
- **LLF `+H` vs explicit upwind `-H` sign discrepancy (Section 4.2 vs Section 4.3)**:
  `llfHamiltonian_wteHamiltonian_ne_wteUpwindHam`.
- **Literal Eq. `\eqref{eq:HJB}` PDE sign refutations (Section 3.4)**:
  `not_isLiteralHJBSolution_nonAnticipativeValue_interior`,
  `not_isLiteralHJBSolution_nonAnticipativeClampedValue`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

noncomputable section

open Bornology Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### 1. Assumption (A1): Global Lipschitz and Linear-Growth Failures of `wteField` -/

private lemma eta25_mem_disturbBox_table2 : (25 : ℝ) ∈ disturbBox table2Params := by
  rw [mem_disturbBox_iff]
  exact ⟨by change (22.5 : ℝ) ≤ 25; norm_num, by change (25 : ℝ) ≤ 27.5; norm_num⟩

private lemma u10_mem_controlBox_table2 : ((1 : ℝ), (0 : ℝ)) ∈ controlBox table2Params := by
  rw [mem_controlBox_iff]
  exact ⟨⟨by norm_num, by change (1 : ℝ) ≤ 1; norm_num⟩,
    ⟨by norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩⟩

private lemma abs_coord_zero_le_norm (v : State3) : |v 0| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0

/-- Even for fixed `η = 25 ∈ disturbBox table2Params` and `u = (1, 0) ∈ controlBox table2Params`,
the bilinear vector field `wteField table2Params · η u` is not globally Lipschitz on
`nonnegOrthant3`. -/
theorem wteField_not_lipschitzOn_nonnegOrthant3_fixed :
    ¬ ∃ L : ℝ≥0, LipschitzOnWith L (fun z ↦ wteField table2Params z 25 (1, 0)) nonnegOrthant3 := by
  rintro ⟨L, hL⟩
  set K : ℝ := (L : ℝ) + 1
  have hK_nn : 0 ≤ K := by positivity
  let z₁ : State3 := mkState3 0 K 0
  let z₂ : State3 := mkState3 1 K 0
  have hz₁ : z₁ ∈ nonnegOrthant3 := by
    simp only [mem_nonnegOrthant3_iff, z₁, mkState3_zero, mkState3_one, mkState3_two]
    exact ⟨le_rfl, hK_nn, le_rfl⟩
  have hz₂ : z₂ ∈ nonnegOrthant3 := by
    simp only [mem_nonnegOrthant3_iff, z₂, mkState3_zero, mkState3_one, mkState3_two]
    exact ⟨zero_le_one, hK_nn, le_rfl⟩
  have hdist_z : dist z₁ z₂ = 1 := by
    have hsq : dist z₁ z₂ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      simp [z₁, z₂, Real.dist_eq]
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp hsq
  have hdiff0 : |wteField table2Params z₁ 25 (1, 0) 0 - wteField table2Params z₂ 25 (1, 0) 0| =
      (L : ℝ) + 1.2 := by
    have hβ : table2Params.beta = 0.2 := rfl
    simp only [wteField_zero, z₁, z₂, mkState3_zero, mkState3_one, hβ]
    rw [show 25 - (0.2 + 1 * K) * 0 - (25 - (0.2 + 1 * K) * 1) = (L : ℝ) + 1.2 by
      dsimp only [K]; ring, abs_of_nonneg (by positivity)]
  have hnorm_le := abs_coord_zero_le_norm
    (wteField table2Params z₁ 25 (1, 0) - wteField table2Params z₂ 25 (1, 0))
  change |wteField table2Params z₁ 25 (1, 0) 0 - wteField table2Params z₂ 25 (1, 0) 0| ≤
    ‖wteField table2Params z₁ 25 (1, 0) - wteField table2Params z₂ 25 (1, 0)‖ at hnorm_le
  have hbound : (L : ℝ) + 1.2 ≤ dist (wteField table2Params z₁ 25 (1, 0))
      (wteField table2Params z₂ 25 (1, 0)) := by
    rw [dist_eq_norm, ← hdiff0]; exact hnorm_le
  have hlip := hL.dist_le_mul z₁ hz₁ z₂ hz₂
  rw [hdist_z, mul_one] at hlip
  linarith

/-- Disproof of the uniform global Lipschitz clause of Assumption `(A1)` on `nonnegOrthant3`:
there is no `L : ℝ≥0` uniform over `nonnegOrthant3`, `disturbBox`, and `controlBox`. -/
theorem wteField_not_lipschitzOn_nonnegOrthant3 :
    ¬ ∃ L : ℝ≥0, ∀ η ∈ disturbBox table2Params, ∀ u ∈ controlBox table2Params,
      LipschitzOnWith L (fun z ↦ wteField table2Params z η u) nonnegOrthant3 := by
  rintro ⟨L, hL⟩
  exact wteField_not_lipschitzOn_nonnegOrthant3_fixed
    ⟨L, hL 25 eta25_mem_disturbBox_table2 (1, 0) u10_mem_controlBox_table2⟩

/-- Disproof of the global linear-growth clause of Assumption `(A1)` on `nonnegOrthant3`:
due to `-q K x` and `μ q K x`, `‖wteField‖` grows quadratically along `(R, R, 0)`. -/
theorem wteField_not_linearGrowth_nonnegOrthant3 :
    ¬ ∃ C : ℝ, ∀ z ∈ nonnegOrthant3, ∀ η ∈ disturbBox table2Params,
      ∀ u ∈ controlBox table2Params, ‖wteField table2Params z η u‖ ≤ C * (1 + ‖z‖) := by
  rintro ⟨C, hC⟩
  set M : ℝ := max C 0
  set R : ℝ := 4 * M + 10
  have hM : 0 ≤ M := le_max_right C 0
  have hCM : C ≤ M := le_max_left C 0
  have hR : 10 ≤ R := by dsimp only [R]; linarith
  let z : State3 := mkState3 R R 0
  have hz : z ∈ nonnegOrthant3 := by
    simp only [mem_nonnegOrthant3_iff, z, mkState3_zero, mkState3_one, mkState3_two]
    exact ⟨by linarith, by linarith, le_rfl⟩
  have hnorm_z : ‖z‖ ≤ 2 * R := by
    have hsq : ‖z‖ ^ 2 ≤ (2 * R) ^ 2 := by
      simp only [z, norm_mkState3_sq]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg z) (by linarith)).mp hsq
  have hfield_lo : R ^ 2 + 0.2 * R - 25 ≤ ‖wteField table2Params z 25 (1, 0)‖ := by
    have hβ : table2Params.beta = 0.2 := rfl
    have h0 : wteField table2Params z 25 (1, 0) 0 = 25 - (0.2 + 1 * R) * R := by
      simp only [wteField_zero, z, mkState3_zero, mkState3_one, hβ]
    have hpos : 0 ≤ R ^ 2 + 0.2 * R - 25 := by nlinarith
    have habs : R ^ 2 + 0.2 * R - 25 ≤ |wteField table2Params z 25 (1, 0) 0| := by
      rw [h0, show 25 - (0.2 + 1 * R) * R = -(R ^ 2 + 0.2 * R - 25) by ring, abs_neg,
        abs_of_nonneg hpos]
    exact habs.trans (abs_coord_zero_le_norm _)
  have hgrow := hC z hz 25 eta25_mem_disturbBox_table2 (1, 0) u10_mem_controlBox_table2
  have hrhs : C * (1 + ‖z‖) ≤ M * (3 * R) := by
    have h1 : C * (1 + ‖z‖) ≤ M * (1 + ‖z‖) :=
      mul_le_mul_of_nonneg_right hCM (by linarith [norm_nonneg z])
    have h2 : M * (1 + ‖z‖) ≤ M * (3 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) hM
    exact h1.trans h2
  have hdiff : M * (3 * R) < R ^ 2 + 0.2 * R - 25 := by
    dsimp only [R]; nlinarith
  linarith

/-! ### 2. Step 3 of Theorem `\label{thm:HJB}`: Non-Convexity and Non-Coercivity of `H` -/

/-- For every parameter choice with `0 < p.IMax` and every state `z`, `wteHamiltonian p z` fails
convexity on `Set.univ`: along `(0, ±1, 0)`, `min_I (p_K I)` makes the Hamiltonian strictly
concave across `p_K = 0`. -/
theorem wteHamiltonian_not_convexOn (p : WteParams) (hIM : 0 < p.IMax) (z : State3) :
    ¬ ConvexOn ℝ Set.univ (wteHamiltonian p z) := by
  intro hconv
  let p₁ : State3 := mkState3 0 (-1) 0
  let p₂ : State3 := mkState3 0 1 0
  have hmid : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = 0 := by
    ext i; fin_cases i <;> simp [p₁, p₂]
  have hineq := hconv.2 (mem_univ p₁) (mem_univ p₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  have h0 : wteHamiltonian p z 0 = 0 := by
    rw [wteHamiltonian_eq_explicit]
    simp
  have h1 : wteHamiltonian p z p₁ = p.gamma * z 1 - p.IMax := by
    rw [wteHamiltonian_eq_explicit]
    simp only [p₁, mkState3_zero, mkState3_one, mkState3_two, mul_zero, mul_neg, mul_one,
      zero_mul, sub_zero, add_zero, neg_zero, sub_self, max_self, zero_sub]
    rw [min_eq_right (by linarith), min_eq_left le_rfl]
    ring
  have h2 : wteHamiltonian p z p₂ = -(p.gamma * z 1) := by
    rw [wteHamiltonian_eq_explicit]
    simp only [p₂, mkState3_zero, mkState3_one, mkState3_two, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, neg_zero, sub_self, max_self, zero_sub]
    rw [min_eq_left hIM.le, min_eq_left le_rfl]
    ring
  rw [h0, h1, h2] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- Specialization of `wteHamiltonian_not_convexOn` at the interior target state `(10, 5, 1)` on
`table2Params`. -/
theorem wteHamiltonian_not_convexOn_table2Params :
    let z := mkState3 10 5 1
    z ∈ targetRegion table2Params ∧ ¬ ConvexOn ℝ Set.univ (wteHamiltonian table2Params z) := by
  intro z
  have hz : z ∈ targetRegion table2Params := by
    rw [mem_targetRegion_iff, mem_feasibleDomain_iff]
    have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
    have hEM : table2Params.EMax = 50 := rfl; have hQ : table2Params.Q = 15 := rfl
    have hKeff : table2Params.Keff = 10 := rfl; have hEmin : table2Params.Emin = 0 := rfl
    simp only [z, mkState3_zero, mkState3_one, mkState3_two, hxM, hKM, hEM, hQ, hKeff, hEmin]
    norm_num
  have hIM : (0 : ℝ) < table2Params.IMax := by change (0 : ℝ) < 1; norm_num
  exact ⟨hz, wteHamiltonian_not_convexOn table2Params hIM z⟩

/-- Along the unbounded ray `t • (0, -1, 0)` (`t ≥ 0`) at `(10, 5, 1)`, `wteHamiltonian` is
identically `0`. -/
theorem wteHamiltonian_ray_neg_one_eq_zero {t : ℝ} (ht : 0 ≤ t) :
    wteHamiltonian table2Params (mkState3 10 5 1) (t • mkState3 0 (-1) 0) = 0 := by
  rw [wteHamiltonian_eq_explicit]
  have hγ : table2Params.gamma = 0.2 := rfl; have hIM : table2Params.IMax = 1 := rfl
  simp only [mkState3_smul, mul_zero, mul_neg, mul_one, mkState3_zero, mkState3_one, mkState3_two,
    hγ, hIM, sub_zero, add_zero, neg_zero, sub_self, max_self, zero_mul, zero_sub]
  rw [min_eq_right (by linarith), min_eq_left le_rfl]
  ring

/-- Along the unbounded ray `t • (0, 1, 0)` (`t ≥ 0`) at `(10, 5, 1)`, `wteHamiltonian`
decreases linearly as `-t`. -/
theorem wteHamiltonian_ray_one_eq_neg {t : ℝ} (ht : 0 ≤ t) :
    wteHamiltonian table2Params (mkState3 10 5 1) (t • mkState3 0 1 0) = -t := by
  rw [wteHamiltonian_eq_explicit]
  have hγ : table2Params.gamma = 0.2 := rfl; have hIM : table2Params.IMax = 1 := rfl
  simp only [mkState3_smul, mul_zero, mul_one, mkState3_zero, mkState3_one, mkState3_two,
    hγ, hIM, sub_zero, add_zero, neg_zero, sub_self, max_self, zero_mul, zero_sub]
  simp only [one_mul, min_self, add_zero, min_eq_left ht]
  ring

/-- `wteHamiltonian table2Params (mkState3 10 5 1)` is not coercive (`¬ Tendsto ... cobounded
atTop`). -/
theorem wteHamiltonian_not_coercive :
    ¬ Tendsto (wteHamiltonian table2Params (mkState3 10 5 1)) (cobounded State3) atTop := by
  intro hco
  have hev : ∀ᶠ cov in cobounded State3, (1 : ℝ) ≤
      wteHamiltonian table2Params (mkState3 10 5 1) cov :=
    hco (Ici_mem_atTop 1)
  obtain ⟨R, _, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : State3)).eventually_iff.mp
    hev
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by dsimp only [t]; linarith [le_max_right R 0]
  let cov : State3 := t • mkState3 0 (-1) 0
  have hnorm : R < ‖cov‖ := by
    have hunit : ‖mkState3 0 (-1) 0‖ = 1 := by
      have hsq : ‖mkState3 0 (-1) 0‖ ^ 2 = 1 ^ 2 := by
        rw [norm_mkState3_sq]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [show ‖cov‖ = |t| * ‖mkState3 0 (-1) 0‖ from norm_smul t _, hunit, mul_one,
      abs_of_pos ht_pos]
    dsimp only [t]; linarith [le_max_left R 0]
  have hmem : cov ∈ (closedBall (0 : State3) R)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    exact hnorm
  have hge := hR hmem
  rw [wteHamiltonian_ray_neg_one_eq_zero ht_pos.le] at hge
  linarith

/-- `wteHamiltonian table2Params (mkState3 10 5 1)` is unbounded below on `State3`. -/
theorem wteHamiltonian_not_bddBelow :
    ¬ BddBelow (Set.range (wteHamiltonian table2Params (mkState3 10 5 1))) := by
  rintro ⟨B, hB⟩
  let t : ℝ := max (-B) 0 + 1
  have ht : 0 ≤ t := by dsimp only [t]; linarith [le_max_right (-B) 0]
  have hle := hB ⟨t • mkState3 0 1 0, rfl⟩
  rw [wteHamiltonian_ray_one_eq_neg ht] at hle
  dsimp only [t] at hle
  linarith [le_max_left (-B) 0]

/-! ### 3. Section 3.5 Literal Explicit Hamiltonian and Section 4.2/4.3 LLF Sign Discrepancy -/

/-- Literal display formula for the explicit Hamiltonian in Section 3.5, retaining both
`-p_x q K x` and `min_q (μ p_E - p_x) q K x`. -/
noncomputable def literalSec35Ham (p : WteParams) (q : ℝ) (z cov : State3) : ℝ :=
  cov 0 * (-(p.beta * z 0) - q * z 1 * z 0) +
    cov 1 * (-(p.gamma * z 1)) +
    cov 2 * (-(p.alpha * z 2) - p.alphaK * z 1) +
    max (p.etaMin * cov 0) (p.etaMax * cov 0) +
    min 0 (p.IMax * cov 1) +
    min 0 ((p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0)

/-- Definitional formula for `literalSec35Ham`. -/
theorem literalSec35Ham_def (p : WteParams) (q : ℝ) (z cov : State3) :
    literalSec35Ham p q z cov =
      cov 0 * (-(p.beta * z 0) - q * z 1 * z 0) +
        cov 1 * (-(p.gamma * z 1)) +
        cov 2 * (-(p.alpha * z 2) - p.alphaK * z 1) +
        max (p.etaMin * cov 0) (p.etaMax * cov 0) +
        min 0 (p.IMax * cov 1) +
        min 0 ((p.mu * cov 2 - cov 0) * p.qMax * z 1 * z 0) := rfl

/-- At `(10, 5, 1) ∈ targetRegion table2Params` and `cov = (1, 0, 0)`, the optimal processing
rate is `q* = 1`, where `literalSec35Ham` yields `-74.5 ≠ -24.5 = wteHamiltonian`. -/
theorem literalSec35Ham_ne_wteHamiltonian :
    let z := mkState3 10 5 1
    let cov := mkState3 1 0 0
    z ∈ targetRegion table2Params ∧
      bangBangQ table2Params cov = 1 ∧
      literalSec35Ham table2Params (bangBangQ table2Params cov) z cov = -74.5 ∧
      wteHamiltonian table2Params z cov = -24.5 ∧
      literalSec35Ham table2Params (bangBangQ table2Params cov) z cov ≠
        wteHamiltonian table2Params z cov := by
  intro z cov
  have hz := wteHamiltonian_not_convexOn_table2Params.1
  have hq : bangBangQ table2Params cov = 1 := by
    rw [bangBangQ_def]
    have hμ : table2Params.mu = 0.8 := rfl; have hqM : table2Params.qMax = 1 := rfl
    simp only [cov, mkState3_zero, mkState3_two, hμ, hqM]
    rw [ite_eq_right_iff]; intro h; exfalso; revert h; norm_num
  have hlit : literalSec35Ham table2Params (bangBangQ table2Params cov) z cov = -74.5 := by
    rw [hq, literalSec35Ham_def]
    have hβ : table2Params.beta = 0.2 := rfl; have hμ : table2Params.mu = 0.8 := rfl
    have hηmin : table2Params.etaMin = 22.5 := rfl; have hηmax : table2Params.etaMax = 27.5 := rfl
    have hqM : table2Params.qMax = 1 := rfl
    simp only [z, cov, mkState3_zero, mkState3_one, mkState3_two, hβ, hμ, hηmin, hηmax, hqM]
    norm_num
  have hham : wteHamiltonian table2Params z cov = -24.5 := by
    rw [wteHamiltonian_eq_explicit]
    have hβ : table2Params.beta = 0.2 := rfl; have hμ : table2Params.mu = 0.8 := rfl
    have hηmin : table2Params.etaMin = 22.5 := rfl; have hηmax : table2Params.etaMax = 27.5 := rfl
    have hqM : table2Params.qMax = 1 := rfl
    simp only [z, cov, mkState3_zero, mkState3_one, mkState3_two, hβ, hμ, hηmin, hηmax, hqM]
    norm_num
  exact ⟨hz, hq, hlit, hham, by rw [hlit, hham]; norm_num⟩

/-- At `(10, 5, 1) ∈ targetRegion table2Params` and `cov = (1, 0, 0)`, the Section 4.2 LLF
Hamiltonian around `+wteHamiltonian` evaluates to `-24.5` while Section 4.3's explicit upwind
formula `wteUpwindHam` evaluates to `+24.5`. -/
theorem llfHamiltonian_wteHamiltonian_ne_wteUpwindHam :
    let z := mkState3 10 5 1
    let cov := mkState3 1 0 0
    z ∈ targetRegion table2Params ∧
      llfHamiltonian (wteHamiltonian table2Params) (wteMaxSpeedVec table2Params) z cov cov =
        -24.5 ∧
      wteUpwindHam table2Params z cov cov = 24.5 ∧
      llfHamiltonian (wteHamiltonian table2Params) (wteMaxSpeedVec table2Params) z cov cov ≠
        wteUpwindHam table2Params z cov cov := by
  intro z cov
  obtain ⟨hz, _, _, hham, _⟩ := literalSec35Ham_ne_wteHamiltonian
  have hllf : llfHamiltonian (wteHamiltonian table2Params) (wteMaxSpeedVec table2Params)
      z cov cov = -24.5 := by
    rw [llfHamiltonian_consistent, hham]
  have hup : wteUpwindHam table2Params z cov cov = 24.5 := by
    rw [wteUpwindHam_consistent_neg_of_mem_nonnegOrthant3 table2Params
      (feasibleDomain_subset_nonnegOrthant3 table2Params hz.1), hham]
    norm_num
  exact ⟨hz, hllf, hup, by rw [hllf, hup]; norm_num⟩

/-! ### 4. Literal Eq. `\eqref{eq:HJB}` Sign Counterexamples -/

private lemma closedBall_five255_mem_bounds {y : State3}
    (hy : y ∈ closedBall (mkState3 5 25 5) 1) :
    (4 ≤ y 0 ∧ y 0 ≤ 6) ∧ (24 ≤ y 1 ∧ y 1 ≤ 26) ∧ (4 ≤ y 2 ∧ y 2 ≤ 6) := by
  rw [mem_closedBall, dist_eq_norm] at hy
  have hcoord : ∀ i : Fin 3, |y i - mkState3 5 25 5 i| ≤ 1 := fun i ↦ by
    have hle : |y i - mkState3 5 25 5 i| ≤ ‖y - mkState3 5 25 5‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (y - mkState3 5 25 5) i
    exact hle.trans hy
  obtain ⟨h0a, h0b⟩ := abs_le.mp (hcoord 0)
  obtain ⟨h1a, h1b⟩ := abs_le.mp (hcoord 1)
  obtain ⟨h2a, h2b⟩ := abs_le.mp (hcoord 2)
  rw [mkState3_zero] at h0a h0b
  rw [mkState3_one] at h1a h1b
  rw [mkState3_two] at h2a h2b
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma ball_five255_subset_interior_feasibleDomain :
    ball (mkState3 5 25 5) 1 ⊆ interior (feasibleDomain table2Params) := by
  refine interior_maximal (fun y hy ↦ ?_) isOpen_ball
  obtain ⟨h0, h1, h2⟩ := closedBall_five255_mem_bounds (ball_subset_closedBall hy)
  rw [mem_feasibleDomain_iff]
  have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
  have hEM : table2Params.EMax = 50 := rfl
  rw [hxM, hKM, hEM]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma closedBall_five255_subset_feasibleDomain :
    closedBall (mkState3 5 25 5) 1 ⊆ feasibleDomain table2Params := fun y hy ↦ by
  obtain ⟨h0, h1, h2⟩ := closedBall_five255_mem_bounds hy
  rw [mem_feasibleDomain_iff]
  have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
  have hEM : table2Params.EMax = 50 := rfl
  rw [hxM, hKM, hEM]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma sub_ten_le_gQ_of_gt_ten {w : State3} (hw : 10 < w 1) :
    w 1 - 10 ≤ gQ table2Params w := by
  have hinf : w 1 - 10 ≤ Metric.infDist w (targetRegion table2Params) := by
    refine (Metric.le_infDist (nonempty_targetRegion table2Params)).mpr fun v hv ↦ ?_
    have hv1 : v 1 ≤ 10 := ((mem_targetRegion_iff table2Params v).mp hv).2.2.1
    have hcoord : |w 1 - v 1| ≤ dist w v := by
      rw [dist_eq_norm]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (w - v) 1
    exact (by linarith [le_abs_self (w 1 - v 1)] : w 1 - 10 ≤ |w 1 - v 1|).trans hcoord
  have hcompl : Metric.infDist w (targetRegion table2Params)ᶜ = 0 :=
    Metric.infDist_zero_of_mem fun hm ↦
      hw.not_ge ((mem_targetRegion_iff table2Params w).mp hm).2.2.1
  rw [gQ_def, Metric.orientedDist_apply, hcompl, sub_zero]
  exact hinf

private lemma exp_neg_point_two_bounds :
    (0.8 : ℝ) ≤ Real.exp (-0.2) ∧ Real.exp (-0.2) ≤ 5 / 6 := by
  refine ⟨by linarith [Real.add_one_le_exp (-0.2 : ℝ)], ?_⟩
  have hpos : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) hpos).trans_eq (by norm_num)

private lemma wteTraj_two_picard_table2 (y : State3) {u : ℝ → ℝ × ℝ} {η : ℝ → ℝ}
    (hu : IsAdmissibleControl table2Params u) (hη : IsAdmissibleDisturb table2Params η)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    wteTraj table2Params 0 1 y u η s 2 =
      y 2 + ∫ τ in 0..s, wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ) (u τ) 2 ∧
    IntervalIntegrable
      (fun τ ↦ wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ) (u τ) 2)
      volume 0 s := by
  have hz_cont := continuousOn_wteTraj table2Params le_rfl zero_le_one y hu hη
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hf_int : IntegrableOn
      (fun τ ↦ wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ) (u τ))
      (Icc 0 1) := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := wteClampedBound table2Params (max C 0))).mono'
      ((continuous_wteField table2Params).comp_aestronglyMeasurable
        ((hz_cont.aestronglyMeasurable measurableSet_Icc).prodMk
          (((isAdmissibleDisturb_iff table2Params η).mp hη).1.aestronglyMeasurable.restrict.prodMk
            ((isAdmissibleControl_iff table2Params u).mp hu).1.aestronglyMeasurable.restrict)))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [wteField_eq_wteClampedField_of_norm_le table2Params (le_max_right C 0)
      ((hC τ hτ).trans (le_max_left C 0))]
    exact norm_wteClampedField_le table2Params (le_max_right C 0) _
      (((isAdmissibleDisturb_iff table2Params η).mp hη).2 τ hτ.1)
      (((isAdmissibleControl_iff table2Params u).mp hu).2 τ hτ.1)
  have hint : IntervalIntegrable
      (fun τ ↦ wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ) (u τ))
      volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right hs.2))
  have hint2 : IntervalIntegrable
      (fun τ ↦ wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ) (u τ) 2)
      volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 : State3 →L[ℝ] ℝ).integrable_comp
        (hf_int.mono_set (Icc_subset_Icc_right hs.2)))
  have hcomm : (∫ τ in 0..s, wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ)
      (u τ)) 2 = ∫ τ in 0..s, wteField table2Params (wteTraj table2Params 0 1 y u η τ) (η τ)
      (u τ) 2 :=
    (ContinuousLinearMap.intervalIntegral_comp_comm
      (L := (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 : State3 →L[ℝ] ℝ)) hint).symm
  have hpic := congrArg (fun w : State3 ↦ w 2)
    (wteTraj_eq_picard table2Params le_rfl zero_le_one y hu hη s hs)
  rw [ODE.picard_apply, PiLp.add_apply, hcomm] at hpic
  exact ⟨hpic, hint2⟩

private lemma nonAnticipativeValue_five255_zero_le :
    nonAnticipativeValue table2Params 1 0 (mkState3 5 25 5) ≤ 65 / 6 := by
  let y₀ := mkState3 5 25 5
  refine (nonAnticipativeValue_le_openLoopValue table2Params le_rfl zero_le_one y₀).trans ?_
  let u : ℝ → ℝ × ℝ := fun _ ↦ (0.1, 0)
  have hu : IsAdmissibleControl table2Params u := isAdmissibleControl_const table2Params (by
    rw [mem_controlBox_iff]
    exact ⟨⟨by norm_num, by change (0.1 : ℝ) ≤ 1; norm_num⟩,
      ⟨le_rfl, by change (0 : ℝ) ≤ 1; norm_num⟩⟩)
  have hdist_ne : {η : ℝ → ℝ | IsAdmissibleDisturb table2Params η}.Nonempty :=
    ⟨_, isAdmissibleDisturb_const table2Params eta25_mem_disturbBox_table2⟩
  refine (csInf_le (bddBelow_sup_trajReachCost_control table2Params le_rfl zero_le_one y₀)
    ⟨u, hu, rfl⟩).trans (csSup_le (hdist_ne.image _) ?_)
  rintro _ ⟨η, hη, rfl⟩
  let z := wteTraj table2Params 0 1 y₀ u η
  have hβ : table2Params.beta = 0.2 := rfl; have hγ : table2Params.gamma = 0.2 := rfl
  have hμ : table2Params.mu = 0.8 := rfl; have hα : table2Params.alpha = 0.2 := rfl
  have hαK : table2Params.alphaK = 0.2 := rfl
  have hηmin : table2Params.etaMin = 22.5 := rfl
  have hηmax : table2Params.etaMax = 27.5 := rfl
  have hK_eq : ∀ s ∈ Icc 0 1, z s 1 = Real.exp (-0.2 * s) * 25 := fun s hs ↦ by
    have hvar := wteTraj_one_eq_variation table2Params le_rfl zero_le_one y₀ hu hη hs
    simpa only [u, mul_zero, intervalIntegral.integral_zero, add_zero, sub_zero, y₀,
      mkState3_one, hγ] using hvar
  have hK_mem : ∀ s ∈ Icc 0 1, z s 1 ∈ Icc 20 25 := fun s hs ↦ by
    rw [hK_eq s hs]
    have hlo : (0.8 : ℝ) ≤ Real.exp (-0.2 * s) :=
      exp_neg_point_two_bounds.1.trans (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2]))
    have hhi : Real.exp (-0.2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    exact ⟨by linarith, by linarith⟩
  have hK1_le : z 1 1 ≤ 125 / 6 := by
    rw [hK_eq 1 (right_mem_Icc.mpr zero_le_one), mul_one]
    linarith [exp_neg_point_two_bounds.2]
  have hx_mem : ∀ s ∈ Icc 0 1, z s 0 ∈ Icc 5 12.5 := by
    refine wteTraj_zero_mem_Icc_of_bounds table2Params le_rfl zero_le_one
      ⟨by simp only [y₀, mkState3_zero]; norm_num, by simp only [y₀, mkState3_zero]; norm_num⟩
      hu hη fun τ hτ ↦ ?_
    have hηb := (mem_disturbBox_iff table2Params (η τ)).mp
      (((isAdmissibleDisturb_iff table2Params η).mp hη).2 τ hτ.1)
    rw [hηmin, hηmax] at hηb
    have hKτ := hK_mem τ hτ
    change 5 * (table2Params.beta + 0.1 * z τ 1) ≤ η τ ∧
      η τ ≤ 12.5 * (table2Params.beta + 0.1 * z τ 1)
    rw [hβ]
    exact ⟨by linarith [hKτ.2, hηb.1], by linarith [hKτ.1, hηb.2]⟩
  have hgE_mem : ∀ τ ∈ Icc 0 1,
      table2Params.mu * (u τ).1 * z τ 1 * z τ 0 - table2Params.alphaK * z τ 1 ∈ Icc 4 20 :=
    fun τ hτ ↦ by
      have hKτ := hK_mem τ hτ; have hxτ := hx_mem τ hτ
      have hfact : table2Params.mu * (u τ).1 * z τ 1 * z τ 0 - table2Params.alphaK * z τ 1 =
          z τ 1 * (0.08 * z τ 0 - 0.2) := by
        change table2Params.mu * 0.1 * z τ 1 * z τ 0 - table2Params.alphaK * z τ 1 = _
        rw [hμ, hαK]; ring
      rw [hfact]
      refine ⟨?_, ?_⟩
      · calc (4 : ℝ) = 20 * (0.08 * 5 - 0.2) := by norm_num
          _ ≤ z τ 1 * (0.08 * z τ 0 - 0.2) := mul_le_mul hKτ.1 (by linarith [hxτ.1])
              (by norm_num) (by linarith [hKτ.1])
      · calc z τ 1 * (0.08 * z τ 0 - 0.2) ≤ 25 * (0.08 * 12.5 - 0.2) :=
              mul_le_mul hKτ.2 (by linarith [hxτ.2]) (by linarith [hxτ.1]) (by norm_num)
          _ = 20 := by norm_num
  have hE_ge5 : ∀ s ∈ Icc 0 1, z s 2 ∈ Icc 5 100 :=
    wteTraj_two_mem_Icc_of_bounds table2Params le_rfl zero_le_one
      ⟨by simp only [y₀, mkState3_two]; norm_num, by simp only [y₀, mkState3_two]; norm_num⟩
      hu hη fun τ hτ ↦ by
        have hge := hgE_mem τ hτ
        dsimp only [z] at hge
        rw [show table2Params.alpha = 1 / 5 by rw [hα]; norm_num]
        exact ⟨(by norm_num : (5 : ℝ) * (1 / 5) ≤ 4).trans hge.1,
          hge.2.trans (by norm_num : (20 : ℝ) ≤ 100 * (1 / 5))⟩
  have hE_le24 : ∀ s ∈ Icc 0 1, z s 2 ≤ 24 := fun s hs ↦ by
    obtain ⟨hvar, hint⟩ := wteTraj_two_picard_table2 y₀ hu hη hs
    simp only [y₀, mkState3_two] at hvar
    change z s 2 = 5 + ∫ τ in 0..s, wteField table2Params (z τ) (η τ) (u τ) 2 at hvar
    rw [hvar]
    calc 5 + ∫ τ in 0..s, wteField table2Params (z τ) (η τ) (u τ) 2
        ≤ 5 + ∫ _ in 0..s, (19 : ℝ) := add_le_add le_rfl
          (intervalIntegral.integral_mono_on hs.1 hint intervalIntegrable_const fun τ hτ ↦ by
            have hτ' : τ ∈ Icc 0 1 := ⟨hτ.1, hτ.2.trans hs.2⟩
            have hhi := (hgE_mem τ hτ').2
            have hlo := (hE_ge5 τ hτ').1
            dsimp only [z] at hhi hlo ⊢
            rw [wteField_two, show table2Params.alpha = 1 / 5 by rw [hα]; norm_num]
            have hlin : ∀ A B E : ℝ, A - B ≤ 20 → 5 ≤ E → A - 1 / 5 * E - B ≤ 19 :=
              fun _ _ _ h1 h2 ↦ by linarith
            exact hlin _ _ _ hhi hlo)
      _ = 5 + 19 * s := by simp [smul_eq_mul, mul_comm]
      _ ≤ 24 := by linarith [hs.2]
  have hfeas : ∀ s ∈ Icc 0 1, z s ∈ feasibleDomain table2Params := fun s hs ↦ by
    rw [mem_feasibleDomain_iff]
    have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
    have hEM : table2Params.EMax = 50 := rfl
    rw [hxM, hKM, hEM]
    exact ⟨⟨by linarith [(hx_mem s hs).1], by linarith [(hx_mem s hs).2]⟩,
      ⟨by linarith [(hK_mem s hs).1], by linarith [(hK_mem s hs).2]⟩,
      ⟨by linarith [(hE_ge5 s hs).1], by linarith [hE_le24 s hs]⟩⟩
  have hmaxD : trajMaxConstraintCost table2Params 0 1 z ≤ 0 :=
    trajMaxConstraintCost_le table2Params zero_le_one fun s hs ↦
      (gD_nonpos_iff table2Params _).mpr (hfeas s hs)
  have hgQ1 : gQ table2Params (z 1) ≤ 65 / 6 := by
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    let w : State3 := mkState3 (z 1 0) 10 (z 1 2)
    have hw : w ∈ targetRegion table2Params := by
      rw [mem_targetRegion_iff, mem_feasibleDomain_iff]
      have hxM : table2Params.xMax = 50 := rfl; have hKM : table2Params.KMax = 50 := rfl
      have hEM : table2Params.EMax = 50 := rfl; have hQ : table2Params.Q = 15 := rfl
      have hKeff : table2Params.Keff = 10 := rfl; have hEmin : table2Params.Emin = 0 := rfl
      simp only [w, mkState3_zero, mkState3_one, mkState3_two, hxM, hKM, hEM, hQ, hKeff, hEmin]
      exact ⟨⟨⟨by linarith [(hx_mem 1 h1).1], by linarith [(hx_mem 1 h1).2]⟩,
          ⟨by norm_num, by norm_num⟩,
          ⟨by linarith [(hE_ge5 1 h1).1], by linarith [hE_le24 1 h1]⟩⟩,
        by linarith [(hx_mem 1 h1).2], le_rfl, by linarith [(hE_ge5 1 h1).1]⟩
    have hdist : dist (z 1) w ≤ 65 / 6 := by
      have hdiff : z 1 - w = mkState3 0 (z 1 1 - 10) 0 := by
        ext i; fin_cases i <;> simp [w]
      rw [dist_eq_norm, hdiff]
      have hsq : ‖mkState3 0 (z 1 1 - 10) 0‖ ^ 2 = (z 1 1 - 10) ^ 2 := by
        rw [norm_mkState3_sq]; ring
      have hpos : 0 ≤ z 1 1 - 10 := by linarith [(hK_mem 1 h1).1]
      have hnorm : ‖mkState3 0 (z 1 1 - 10) 0‖ = z 1 1 - 10 :=
        (sq_eq_sq₀ (norm_nonneg _) hpos).mp hsq
      linarith
    have hinf := (Metric.infDist_le_dist_of_mem hw).trans hdist
    rw [gQ_def, Metric.orientedDist_apply]
    linarith [Metric.infDist_nonneg (x := z 1) (s := (targetRegion table2Params)ᶜ)]
  change trajReachCost table2Params 0 1 z ≤ 65 / 6
  rw [trajReachCost_def]
  exact max_le hgQ1 (hmaxD.trans (by norm_num))

private lemma nonAnticipativeValue_five255_closedBall_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {y : State3} (hy : y ∈ closedBall (mkState3 5 25 5) 1) :
    9.2 ≤ nonAnticipativeValue table2Params 1 t y := by
  have hy1 : 24 ≤ y 1 := (closedBall_five255_mem_bounds hy).2.1.1
  rw [nonAnticipativeValue_def]
  have hstrat_ne : ((fun α : NonAnticipativeStrategy table2Params t 1 ↦
      sSup ((fun η ↦ trajReachCost table2Params t 1 (wteTraj table2Params t 1 y (α η) η)) ''
        {η | IsAdmissibleDisturb table2Params η})) '' Set.univ).Nonempty :=
    ⟨_, (nonempty_nonAnticipativeStrategy table2Params t 1).some, mem_univ _, rfl⟩
  refine le_csInf hstrat_ne ?_
  rintro _ ⟨α, _, rfl⟩
  let η : ℝ → ℝ := fun _ ↦ 25
  have hη : IsAdmissibleDisturb table2Params η :=
    isAdmissibleDisturb_const table2Params eta25_mem_disturbBox_table2
  have h1 : (1 : ℝ) ∈ Icc t 1 := right_mem_Icc.mpr ht.2
  have hK1 : 19.2 ≤ wteTraj table2Params t 1 y (α η) η 1 1 := by
    have hvar := wteTraj_one_eq_variation table2Params ht.1 ht.2 y (α.admissible η hη) hη h1
    have hγ : table2Params.gamma = 0.2 := rfl
    rw [hvar, hγ]
    have hint_nn : 0 ≤ ∫ τ in t..1, Real.exp (-0.2 * (1 - τ)) * (α η τ).2 :=
      intervalIntegral.integral_nonneg ht.2 fun τ hτ ↦ mul_nonneg (Real.exp_nonneg _)
        ((mem_controlBox_iff table2Params _).mp (((isAdmissibleControl_iff table2Params _).mp
          (α.admissible η hη)).2 τ (ht.1.trans hτ.1))).2.1
    have hexp : 0.8 ≤ Real.exp (-0.2 * (1 - t)) :=
      exp_neg_point_two_bounds.1.trans (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    nlinarith
  have hgQ : 9.2 ≤ gQ table2Params (wteTraj table2Params t 1 y (α η) η 1) := by
    linarith [sub_ten_le_gQ_of_gt_ten (by linarith : 10 < wteTraj table2Params t 1 y (α η) η 1 1)]
  have hle_rc : gQ table2Params (wteTraj table2Params t 1 y (α η) η 1) ≤
      trajReachCost table2Params t 1 (wteTraj table2Params t 1 y (α η) η) := by
    rw [trajReachCost_def]
    exact le_max_left _ _
  exact (hgQ.trans hle_rc).trans
    (le_csSup (bddAbove_trajReachCost_strategy table2Params ht.1 ht.2 y α) ⟨η, hη, rfl⟩)

private lemma nonAnticipativeValue_five255_one_closedBall_ge {y : State3}
    (hy : y ∈ closedBall (mkState3 5 25 5) 1) :
    14 ≤ nonAnticipativeValue table2Params 1 1 y := by
  rw [nonAnticipativeValue_self]
  have hy1 : 24 ≤ y 1 := (closedBall_five255_mem_bounds hy).2.1.1
  linarith [sub_ten_le_gQ_of_gt_ten (by linarith : 10 < y 1)]

private lemma exists_touching_from_below_five255 :
    ∃ (tStar : ℝ) (yStar : State3) (φ : ℝ → State3 → ℝ),
      tStar ∈ Ico (0 : ℝ) 1 ∧
      yStar ∈ ball (mkState3 5 25 5) 1 ∧
      ContDiffAt ℝ 1 (Function.uncurry φ) (tStar, yStar) ∧
      deriv (fun t ↦ φ t yStar) tStar = 2 ∧
      φ tStar yStar = nonAnticipativeValue table2Params 1 tStar yStar ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (mkState3 5 25 5) 1,
        φ t y ≤ nonAnticipativeValue table2Params 1 t y := by
  let y₀ := mkState3 5 25 5
  let S : Set (ℝ × State3) := Icc (0 : ℝ) 1 ×ˢ closedBall y₀ 1
  have hS_comp : IsCompact S := isCompact_Icc.prod (isCompact_closedBall y₀ 1)
  have hS0 : ((0 : ℝ), y₀) ∈ S :=
    ⟨left_mem_Icc.mpr zero_le_one, mem_closedBall_self zero_le_one⟩
  have hS_ne : S.Nonempty := ⟨(0, y₀), hS0⟩
  have hR := wteDomainTrajBound_nonneg table2Params 1
  have hM := wteDomainDistBound_nonneg table2Params 1
  obtain ⟨hcoinc, _, _, _⟩ :=
    wte_hjb_domain_coincidence table2Params hR hM zero_le_one le_rfl le_rfl
  have hV_cont : ContinuousOn (Function.uncurry (nonAnticipativeValue table2Params 1)) S := by
    have hc := (uniformContinuousOn_nonAnticipativeClampedValue table2Params hR hM
      zero_le_one).continuousOn.mono (Set.prod_mono Subset.rfl (subset_univ (closedBall y₀ 1)))
    exact hc.congr fun q hq ↦ hcoinc q.1 hq.1 q.2 (closedBall_five255_subset_feasibleDomain hq.2)
  let ψ : ℝ × State3 → ℝ := fun q ↦
    nonAnticipativeValue table2Params 1 q.1 q.2 - 2 * q.1 + 50 * ‖q.2 - y₀‖ ^ 2
  have hψ_cont : ContinuousOn ψ S :=
    (hV_cont.sub (continuous_const.mul continuous_fst).continuousOn).add
      ((continuous_const.mul ((continuous_snd.sub continuous_const).norm.pow 2)).continuousOn)
  obtain ⟨⟨tStar, yStar⟩, hmem, hmin⟩ := hS_comp.exists_isMinOn hS_ne hψ_cont
  have hψ_le : ψ (tStar, yStar) ≤ 65 / 6 := by
    have h0 : ψ (tStar, yStar) ≤ ψ (0, y₀) := hmin hS0
    have hval := nonAnticipativeValue_five255_zero_le
    have hψ0 : ψ (0, y₀) = nonAnticipativeValue table2Params 1 0 y₀ := by
      dsimp only [ψ]; simp
    rw [hψ0] at h0
    linarith
  have ht_lt : tStar < 1 := by
    by_contra hge
    have ht1 : tStar = 1 := le_antisymm hmem.1.2 (le_of_not_gt hge)
    subst ht1
    have h1 := nonAnticipativeValue_five255_one_closedBall_ge hmem.2
    have hsq : 0 ≤ 50 * ‖yStar - y₀‖ ^ 2 := by positivity
    dsimp only [ψ] at hψ_le
    linarith
  have hy_lt : ‖yStar - y₀‖ < 1 := by
    by_contra hge
    have hnorm1 : ‖yStar - y₀‖ = 1 :=
      le_antisymm (by simpa only [mem_closedBall, dist_eq_norm] using hmem.2) (le_of_not_gt hge)
    have hlo := nonAnticipativeValue_five255_closedBall_ge hmem.1 hmem.2
    have ht_bd := hmem.1.2
    dsimp only [ψ] at hψ_le
    rw [hnorm1] at hψ_le
    linarith
  let c : ℝ := ψ (tStar, yStar)
  let φ : ℝ → State3 → ℝ := fun t y ↦ c + 2 * t - 50 * ‖y - y₀‖ ^ 2
  refine ⟨tStar, yStar, φ, ⟨hmem.1.1, ht_lt⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [mem_ball, dist_eq_norm]
  · have hcd : ContDiff ℝ ⊤ (fun q : ℝ × State3 ↦ c + 2 * q.1 - 50 * ‖q.2 - y₀‖ ^ 2) :=
      (contDiff_const.add (contDiff_const.mul contDiff_fst)).sub
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)))
    exact (hcd.of_le le_top).contDiffAt
  · have hd : HasDerivAt (fun t : ℝ ↦ c + 2 * t - 50 * ‖yStar - y₀‖ ^ 2) 2 tStar := by
      have h1 := ((hasDerivAt_id' tStar).const_mul 2).const_add c
      simpa only [mul_one, id] using h1.sub_const (50 * ‖yStar - y₀‖ ^ 2)
    exact hd.deriv
  · have hcancel : ∀ v : ℝ, (v - 2 * tStar + 50 * ‖yStar - y₀‖ ^ 2) +
        2 * tStar - 50 * ‖yStar - y₀‖ ^ 2 = v := fun _ ↦ by ring
    exact hcancel (nonAnticipativeValue table2Params 1 tStar yStar)
  · intro t ht y hy
    have hle : ψ (tStar, yStar) ≤ ψ (t, y) := hmin ⟨ht, hy⟩
    dsimp only [ψ] at hle
    dsimp only [φ, c, ψ]
    have hlin : ∀ a b e d : ℝ, a ≤ b - e + d → a + e - d ≤ b := fun _ _ _ _ h ↦ by linarith
    exact hlin _ _ _ _ hle

private lemma touchesEvoFromBelow_five255 {Ω : Set State3} (hΩ : ball (mkState3 5 25 5) 1 ⊆ Ω)
    {u : ℝ → State3 → ℝ}
    (hu_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (mkState3 5 25 5) 1,
      u t y = nonAnticipativeValue table2Params 1 t y) :
    ∃ (tStar : ℝ) (yStar : State3) (φ : ℝ → State3 → ℝ),
      tStar ∈ Ico (0 : ℝ) 1 ∧
      yStar ∈ Ω ∧
      ContDiffAt ℝ 1 (Function.uncurry φ) (tStar, yStar) ∧
      deriv (fun t ↦ φ t yStar) tStar = 2 ∧
      TauCeti.PDE.TouchesEvoFromBelowOn (Ico 0 1) Ω u φ tStar yStar := by
  obtain ⟨tStar, yStar, φ, ht, hy, hφ_cd, hdt, heq, hle⟩ := exists_touching_from_below_five255
  refine ⟨tStar, yStar, φ, ht, hΩ hy, hφ_cd, hdt, ?_⟩
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
  refine ⟨ht, hΩ hy, (heq.trans (hu_eq tStar (Ico_subset_Icc_self ht) yStar
    (ball_subset_closedBall hy)).symm).symm, ?_⟩
  have hmem : (Set.univ ×ˢ ball (mkState3 5 25 5) 1 : Set (ℝ × State3)) ∈ 𝓝 (tStar, yStar) :=
    (isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hy⟩
  refine Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hmem))
    fun q hq ↦ ?_
  have hqI : q.1 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hq.1.1
  have hqB : q.2 ∈ closedBall (mkState3 5 25 5) 1 := ball_subset_closedBall hq.2.2
  exact (hle q.1 hqI q.2 hqB).trans_eq (hu_eq q.1 hqI q.2 hqB).symm

/-- Disproof of the literal Eq. `\eqref{eq:HJB}` sign (`-\partial_t V + H`) for the unclamped
value function `nonAnticipativeValue table2Params 1` on `interior (feasibleDomain table2Params)`.
-/
theorem not_isLiteralHJBSolution_nonAnticipativeValue_interior :
    ¬ IsLiteralHJBSolution (wteHamiltonian table2Params) (gD table2Params) 1
      (interior (feasibleDomain table2Params)) (nonAnticipativeValue table2Params 1) := by
  intro hlit
  obtain ⟨tStar, yStar, φ, _, _, hφ_cd, hdt, htouch⟩ := touchesEvoFromBelow_five255
    ball_five255_subset_interior_feasibleDomain (fun _ _ _ _ ↦ rfl)
  have hsup_rep := (isObstacleHJSupersolution_iff.mp ((isObstacleHJSolution_iff.mp
    (isObstacleHJSolution_nonAnticipativeValue_interior table2Params zero_le_one)).2))
    tStar yStar φ hφ_cd htouch
  have hsup_lit := (isLiteralHJBSupersolution_iff.mp hlit.2) tStar yStar φ hφ_cd htouch
  have h1 : 0 ≤ -deriv (fun t ↦ φ t yStar) tStar -
      wteHamiltonian table2Params yStar (gradient (φ tStar) yStar) :=
    (le_min_iff.mp hsup_rep).1
  have h2 : 0 ≤ -deriv (fun t ↦ φ t yStar) tStar +
      wteHamiltonian table2Params yStar (gradient (φ tStar) yStar) :=
    (le_min_iff.mp hsup_lit).1
  rw [hdt] at h1 h2
  linarith

/-- Disproof of the literal Eq. `\eqref{eq:HJB}` sign (`-\partial_t V + H`) for the globally
clamped value function `nonAnticipativeClampedValue` on `[0, 1) ×ˢ Set.univ`. -/
theorem not_isLiteralHJBSolution_nonAnticipativeClampedValue :
    let hR := wteDomainTrajBound_nonneg table2Params 1
    let hM := wteDomainDistBound_nonneg table2Params 1
    ¬ IsLiteralHJBSolution (wteClampedHamiltonian table2Params hR) (gDClamped table2Params hM) 1
      Set.univ (nonAnticipativeClampedValue table2Params hR hM 1) := by
  intro hR hM hlit
  obtain ⟨hcoinc, _, _, _⟩ :=
    wte_hjb_domain_coincidence table2Params hR hM zero_le_one le_rfl le_rfl
  obtain ⟨tStar, yStar, φ, _, _, hφ_cd, hdt, htouch⟩ := touchesEvoFromBelow_five255
    (subset_univ _) fun t ht y hy ↦
      (hcoinc t ht y (closedBall_five255_subset_feasibleDomain hy)).symm
  have hsup_rep := (isObstacleHJSupersolution_iff.mp ((isObstacleHJSolution_iff.mp
    (isObstacleHJSolution_nonAnticipativeClampedValue table2Params hR hM zero_le_one)).2))
    tStar yStar φ hφ_cd htouch
  have hsup_lit := (isLiteralHJBSupersolution_iff.mp hlit.2) tStar yStar φ hφ_cd htouch
  have h1 : 0 ≤ -deriv (fun t ↦ φ t yStar) tStar -
      wteClampedHamiltonian table2Params hR yStar (gradient (φ tStar) yStar) :=
    (le_min_iff.mp hsup_rep).1
  have h2 : 0 ≤ -deriv (fun t ↦ φ t yStar) tStar +
      wteClampedHamiltonian table2Params hR yStar (gradient (φ tStar) yStar) :=
    (le_min_iff.mp hsup_lit).1
  rw [hdt] at h1 h2
  linarith

end

end Papers.arxiv_2510_11396
