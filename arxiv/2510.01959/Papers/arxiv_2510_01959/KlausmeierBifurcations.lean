module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A. Sanders, Robbin Bastiaansen, "Early
   warning of critical transitions: distinguishing tipping points from Turing destabilizations",
   arXiv:2510.01959, https://arxiv.org/abs/2510.01959. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01959.DispersionTheory
public import Papers.arxiv_2510_01959.KlausmeierEquilibria

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Turing Bifurcation Theory and Global Stability Dichotomy in the Extended Klausmeier Model

This module formalizes under standard Lean axioms the general two-species Turing bifurcation
characterization and the complete spatially heterogeneous stability and Turing bifurcation dichotomy
for the modified extended Klausmeier dryland ecosystem model studied by Paul A. Sanders and Robbin
Bastiaansen (`arXiv:2510.01959`, Section 3.1 and Appendix A):

1. **General Turing critical wavenumber, sign dichotomy, and Hurwitz sign erratum counterexample**:
   existence and uniqueness of the heterogeneous critical wavenumber
   `k_c = √((M 0 0 * δ + M 1 1) / (2 * δ))` and the indirect tangency relation
   `(M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0`, the minimal activator-inhibitor sign
   dichotomy `(a < 0 ∧ d > 0 ∧ b c < 0 ∧ 0 < δ < 1) ∨ (a > 0 ∧ d < 0 ∧ b c < 0 ∧ δ > 1)`, and a
   combined counterexample refuting the reversed Routh–Hurwitz sign print on Appendix A line 487.
2. **Extended Klausmeier linearization entries, Fréchet Jacobian bridge, and Turing conditions**:
   exact identification `reactionJacobian_klausmeier` between the general PDE Fréchet Jacobian
   `reactionJacobian` and `klausmeierJacobian`, the upper-branch vegetated Jacobian
   `klausmeierVegJacobian` and its scalar entries `klausmeierAKL`, `klausmeierBKL`, `klausmeierCKL`,
   `klausmeierDKL`, the balance identity `klausmeierBKL * klausmeierCKL = -2 * m * v_2 ^ 2`,
   unconditional dispersion stability when `klausmeierDKL ≤ 0` or `m ≤ δ`, and exact
   characterizations of `TauCeti.PDE.IsTuringUnstable` and heterogeneous Turing bifurcations.
3. **Biomass monotonicity, Turing stability margin, critical diffusion, and `p_T` dichotomy**:
   strict monotonicity of the upper-branch biomass `p ↦ v_2(p)` on `[p_SN, ∞)`, strict
   anti-monotonicity and continuity of the scalar Turing stability margin `klausmeierTuringMargin`
   on `[p_SN, ∞)`, closed-form saddle-node value controlled by the critical diffusion ratio
   `klausmeierCriticalDiffusion m h = m / (2 * (1 + h ^ 2))`, necessary and sufficient condition
   `δ < m / (2 * (1 + h ^ 2))` for existence (and uniqueness) of a Turing bifurcation point
   `p_T > p_SN`, dispersion stability for all `p > max p_SN p_T` with Turing instability on
   `(p_SN, p_T)` when `p_T` exists, and dispersion stability for all `p > p_SN` when `p_T` does not
   exist.

Benchmark numerical enclosures (`m = 1 / 2, h = 1 / 10`) and pre-bifurcation dominant-wavenumber
separation are formalized in `Papers.arxiv_2510_01959.KlausmeierBenchmarks`.

## Main declarations

* **General Turing critical wavenumber & minimal sign dichotomy**:
  `Papers.arxiv_2510_01959.dominantGrowthRate2D_zero_indep`,
  `Papers.arxiv_2510_01959.not_isCriticalBifurcationWavenumber_zero_of_hurwitz`,
  `Papers.arxiv_2510_01959.exists_pos_criticalBifurcationWavenumber_iff`,
  `Papers.arxiv_2510_01959.isCriticalBifurcationWavenumber_iff_eq_sqrt`,
  `Papers.arxiv_2510_01959.exists_isCriticalBifurcationWavenumber_iff_of_hurwitz`,
  `Papers.arxiv_2510_01959.turing_minimal_sign_dichotomy`,
  `Papers.arxiv_2510_01959.turing_minimal_sign_dichotomy_of_hurwitz`,
  `Papers.arxiv_2510_01959.erratum_hurwitz_signs_line487_counterexample`.
* **Klausmeier Fréchet Jacobian bridge, entries & Turing conditions**:
  `Papers.arxiv_2510_01959.reactionJacobian_klausmeier`,
  `Papers.arxiv_2510_01959.klausmeierVegJacobian`,
  `Papers.arxiv_2510_01959.klausmeierAKL`,
  `Papers.arxiv_2510_01959.klausmeierBKL`,
  `Papers.arxiv_2510_01959.klausmeierCKL`,
  `Papers.arxiv_2510_01959.klausmeierDKL`,
  `Papers.arxiv_2510_01959.klausmeierBKL_mul_klausmeierCKL`,
  `Papers.arxiv_2510_01959.isDispersionStable_klausmeier_of_dKL_nonpos`,
  `Papers.arxiv_2510_01959.isTuringUnstable_klausmeier_iff`,
  `Papers.arxiv_2510_01959.isTuringUnstable_klausmeier_dKL_pos_and_delta_lt_one`,
  `Papers.arxiv_2510_01959.klausmeier_turing_bifurcation_iff`,
  `Papers.arxiv_2510_01959.klausmeier_criticalBifurcationWavenumber_iff_eq_sqrt`,
  `Papers.arxiv_2510_01959.klausmeierDKL_lt_mul_abs_klausmeierAKL_of_le`,
  `Papers.arxiv_2510_01959.isDispersionStable_klausmeier_of_le`,
  `Papers.arxiv_2510_01959.klausmeierTuringResidual`,
  `Papers.arxiv_2510_01959.one_sub_sq_mul_klausmeierTuringResidual`.
* **Monotonicity, critical diffusion & global Section 3.1 Turing dichotomy**:
  `Papers.arxiv_2510_01959.strictMonoOn_klausmeierVegState2_snd`,
  `Papers.arxiv_2510_01959.klausmeierCriticalDiffusion`,
  `Papers.arxiv_2510_01959.klausmeierCriticalDiffusion_pos`,
  `Papers.arxiv_2510_01959.klausmeierTuringMargin`,
  `Papers.arxiv_2510_01959.isDispersionStable_klausmeier_iff_turingMargin_neg`,
  `Papers.arxiv_2510_01959.klausmeier_turing_bifurcation_iff_turingMargin_eq_zero`,
  `Papers.arxiv_2510_01959.isTuringUnstable_klausmeier_iff_turingMargin_pos`,
  `Papers.arxiv_2510_01959.strictAntiOn_klausmeierTuringMargin`,
  `Papers.arxiv_2510_01959.klausmeierTuringMargin_at_saddleNode`,
  `Papers.arxiv_2510_01959.continuousOn_klausmeierTuringMargin`,
  `Papers.arxiv_2510_01959.exists_klausmeier_turing_point_iff`,
  `Papers.arxiv_2510_01959.existsUnique_klausmeier_turing_point`,
  `Papers.arxiv_2510_01959.klausmeier_stability_of_criticalDiffusion_le`,
  `Papers.arxiv_2510_01959.klausmeier_stability_of_no_turing_point`,
  `Papers.arxiv_2510_01959.klausmeier_stability_and_instability_of_turing_point`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{sec:method_model}`, lines
  281–289): Turing bifurcation threshold `p_T` characterized by combining Appendix A conditions
  `(A.7)`–`(A.8)`, dispersion stability of the upper vegetated state `(u_*, v_*)` for
  `p > \max\{p_SN, p_T\}` when `p_T` exists and for all `p > p_SN` when `p_T` does not exist, and
  destabilization via Turing instability on `(p_SN, p_T)` versus saddle-node tipping at `p_SN`.
* `main.tex`, Appendix A (`\label{app:analysis_klausmeier}`, lines
  479–501): critical wavenumber `k_c = \sqrt{(a \delta + d) / (2 \delta)}`, indirect tangency
  relation `(A.5)` (`(a \delta - d)^2 = -4 \delta b c`), minimal activator-inhibitor sign dichotomy
  `(A.6)`, Klausmeier Jacobian entries `a_KL, b_KL, c_KL, d_KL`, and Turing conditions `(A.7)`
  and `(A.8)`.

## Formalization Notes

* In `arXiv:2510.01959`, Appendix A, line 487, the prose states the homogeneous Routh–Hurwitz
  stability conditions for the trace and determinant with reversed inequality signs (`a + d > 0` and
  `a d - b c < 0`) instead of `a + d < 0` and `a d - b c > 0` (as stated on line 466). Under the
  standard Hurwitz inequalities `a + d < 0` and `a d - b c > 0`, the sign dichotomy `(A.6)` on lines
  489–490 follows cleanly (`turing_minimal_sign_dichotomy`); under the literal reversed inequalities
  on line 487, both homogeneous stability and `(A.6)` fail, and the Klausmeier upper vegetated state
  at baseline parameters `p = 6, m = 1 / 2, h = 1 / 10` is homogeneously locally asymptotically
  stable while satisfying `a + d < 0` and `a d - b c > 0`
  (`erratum_hurwitz_signs_line487_counterexample`).
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2510_01959

/-! ### 1. General Turing Critical Wavenumber, Sign Dichotomy, and Hurwitz Sign Erratum -/

/-- At homogeneous wavenumber `k = 0`, `dominantGrowthRate2D M δ 0` is independent of the
diffusivity ratio `δ`. -/
theorem dominantGrowthRate2D_zero_indep (M : Matrix (Fin 2) (Fin 2) ℝ) (δ₁ δ₂ : ℝ) :
    dominantGrowthRate2D M δ₁ 0 = dominantGrowthRate2D M δ₂ 0 := by
  simp only [dominantGrowthRate2D_eq, TauCeti.PDE.dispersionDisc_def,
    TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, sq, zero_mul, sub_zero,
    mul_zero]

/-- A homogeneously Hurwitz-stable Jacobian (`M.trace < 0` and `0 < M.det`) never has `k_c = 0` as
a critical bifurcation wavenumber. -/
theorem not_isCriticalBifurcationWavenumber_zero_of_hurwitz {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ : ℝ} (htr : M.trace < 0) (hdet : 0 < M.det) :
    ¬ IsCriticalBifurcationWavenumber M δ 0 := by
  intro hc
  rcases (dominantGrowthRate2D_zero_eq_zero_iff M δ).mp hc.2.1 with ⟨hdet0, _⟩ | ⟨htr0, _⟩ <;>
    linarith

/-- **Existence of Heterogeneous Critical Turing Wavenumber and Indirect Relation**: for any `2 × 2`
real matrix `M` and `0 < δ` with `M.trace < 0`, a strictly positive critical bifurcation wavenumber
`k_c > 0` exists if and only if `0 < M 0 0 * δ + M 1 1` and
`(M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0`. -/
theorem exists_pos_criticalBifurcationWavenumber_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hδ : 0 < δ) (htr : M.trace < 0) :
    (∃ k_c > 0, IsCriticalBifurcationWavenumber M δ k_c) ↔
      0 < M 0 0 * δ + M 1 1 ∧ (M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0 := by
  simp_rw [isCriticalBifurcationWavenumber_pos_iff hδ htr]
  have hlin_comm : δ * M 0 0 + M 1 1 = M 0 0 * δ + M 1 1 := by ring
  have hsq_comm : (δ * M 0 0 - M 1 1) ^ 2 = (M 0 0 * δ - M 1 1) ^ 2 := by ring
  rw [hlin_comm, hsq_comm]
  exact ⟨fun ⟨_, hlin, htang, _⟩ ↦ ⟨hlin, htang⟩,
    fun ⟨hlin, htang⟩ ↦ ⟨Real.sqrt ((M 0 0 * δ + M 1 1) / (2 * δ)), hlin, htang, rfl⟩⟩

/-- **Uniqueness of Non-Negative Critical Turing Wavenumber**: when `0 < δ`, `M.trace < 0`,
`0 < M 0 0 * δ + M 1 1`, and `(M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0`, the unique
critical bifurcation wavenumber (among all `k_c : ℝ`, including `k_c = 0`) is
`Real.sqrt ((M 0 0 * δ + M 1 1) / (2 * δ))`. -/
theorem isCriticalBifurcationWavenumber_iff_eq_sqrt {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k_c : ℝ}
    (hδ : 0 < δ) (htr : M.trace < 0) (hlin : 0 < M 0 0 * δ + M 1 1)
    (htang : (M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0) :
    IsCriticalBifurcationWavenumber M δ k_c ↔
      k_c = Real.sqrt ((M 0 0 * δ + M 1 1) / (2 * δ)) := by
  have h4det : 4 * δ * M.det = (M 0 0 * δ + M 1 1) ^ 2 := by
    rw [Matrix.det_fin_two]; linear_combination -htang
  have hdet_pos : 0 < M.det :=
    pos_of_mul_pos_right (by nlinarith [sq_pos_of_pos hlin] : 0 < 4 * δ * M.det) (by positivity)
  have hlin' : 0 < δ * M 0 0 + M 1 1 := by linarith
  have htang' : (δ * M 0 0 - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0 := by
    linear_combination htang
  have hcomm : Real.sqrt ((δ * M 0 0 + M 1 1) / (2 * δ)) =
      Real.sqrt ((M 0 0 * δ + M 1 1) / (2 * δ)) := by congr 2; ring
  refine ⟨fun hc ↦ ?_, fun hk_eq ↦ ?_⟩
  · rcases eq_or_lt_of_le hc.1 with rfl | hk_pos
    · exact False.elim (not_isCriticalBifurcationWavenumber_zero_of_hurwitz htr hdet_pos hc)
    · exact ((isCriticalBifurcationWavenumber_pos_iff hδ htr).mp ⟨hk_pos, hc⟩).2.2.trans hcomm
  · exact ((isCriticalBifurcationWavenumber_pos_iff hδ htr).mpr
      ⟨hlin', htang', hk_eq.trans hcomm.symm⟩).2

/-- For any Hurwitz-stable matrix (`M.trace < 0`, `0 < M.det`) and `0 < δ`, a critical bifurcation
wavenumber `k_c` exists (over all `k_c : ℝ`) if and only if `0 < M 0 0 * δ + M 1 1` and
`(M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0`, in which case `k_c > 0`. -/
theorem exists_isCriticalBifurcationWavenumber_iff_of_hurwitz {M : Matrix (Fin 2) (Fin 2) ℝ}
    {δ : ℝ} (hδ : 0 < δ) (htr : M.trace < 0) (hdet : 0 < M.det) :
    (∃ k_c : ℝ, IsCriticalBifurcationWavenumber M δ k_c) ↔
      0 < M 0 0 * δ + M 1 1 ∧ (M 0 0 * δ - M 1 1) ^ 2 = -4 * δ * M 0 1 * M 1 0 := by
  rw [← exists_pos_criticalBifurcationWavenumber_iff hδ htr]
  refine ⟨fun ⟨k_c, hc⟩ ↦ ?_, fun ⟨k_c, _, hc⟩ ↦ ⟨k_c, hc⟩⟩
  rcases eq_or_lt_of_le hc.1 with rfl | hk_pos
  · exact False.elim (not_isCriticalBifurcationWavenumber_zero_of_hurwitz htr hdet hc)
  · exact ⟨k_c, hk_pos, hc⟩

/-- **Minimal Sign Dichotomy for Turing Patterns**: if `0 < δ`, the homogeneous steady state is
Hurwitz stable (`M 0 0 + M 1 1 < 0` and `0 < M 0 0 * M 1 1 - M 0 1 * M 1 0`), and
`0 < M 0 0 * δ + M 1 1`, then either
`M 0 0 < 0 ∧ 0 < M 1 1 ∧ M 0 1 * M 1 0 < 0 ∧ 0 < δ ∧ δ < 1` (species `1` self-inhibiting,
species `2` self-activating with slower diffusion `0 < δ < 1`) or
`0 < M 0 0 ∧ M 1 1 < 0 ∧ M 0 1 * M 1 0 < 0 ∧ 1 < δ` (species `1` self-activating, species `2`
self-inhibiting with faster diffusion `1 < δ`). -/
theorem turing_minimal_sign_dichotomy {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hδ : 0 < δ) (htr : M 0 0 + M 1 1 < 0)
    (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) (hlin : 0 < M 0 0 * δ + M 1 1) :
    (M 0 0 < 0 ∧ 0 < M 1 1 ∧ M 0 1 * M 1 0 < 0 ∧ 0 < δ ∧ δ < 1) ∨
      (0 < M 0 0 ∧ M 1 1 < 0 ∧ M 0 1 * M 1 0 < 0 ∧ 1 < δ) := by
  rcases lt_trichotomy δ 1 with hδ_lt | rfl | hδ_gt
  · left
    have h11_mul : 0 < (1 - δ) * M 1 1 := by
      have hid : (1 - δ) * M 1 1 = (M 0 0 * δ + M 1 1) - δ * (M 0 0 + M 1 1) := by ring
      rw [hid]; nlinarith
    have h11 : 0 < M 1 1 := pos_of_mul_pos_right h11_mul (by linarith)
    have h00 : M 0 0 < 0 := by linarith
    exact ⟨h00, h11, by nlinarith, hδ, hδ_lt⟩
  · exfalso; linarith
  · right
    have h00_mul : 0 < (δ - 1) * M 0 0 := by linarith
    have h00 : 0 < M 0 0 := pos_of_mul_pos_right h00_mul (by linarith)
    have h11 : M 1 1 < 0 := by linarith
    exact ⟨h00, h11, by nlinarith, hδ_gt⟩

/-- Matrix `trace`/`det` wrapper for `turing_minimal_sign_dichotomy`. -/
theorem turing_minimal_sign_dichotomy_of_hurwitz {M : Matrix (Fin 2) (Fin 2) ℝ} {δ : ℝ}
    (hδ : 0 < δ) (htr : M.trace < 0) (hdet : 0 < M.det) (hlin : 0 < M 0 0 * δ + M 1 1) :
    (M 0 0 < 0 ∧ 0 < M 1 1 ∧ M 0 1 * M 1 0 < 0 ∧ 0 < δ ∧ δ < 1) ∨
      (0 < M 0 0 ∧ M 1 1 < 0 ∧ M 0 1 * M 1 0 < 0 ∧ 1 < δ) := by
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  exact turing_minimal_sign_dichotomy hδ htr hdet hlin

/-- **Counterexample to Reversed Hurwitz Sign Print**:
1. At the baseline Klausmeier parameters `p = 6, m = 1 / 2, h = 1 / 10` (satisfying `0 < m`,
   `0 < h`, `m ≤ 2 + 2 * h ^ 2`, and `klausmeierSaddleNodeP m h < p`), the upper vegetated state
   `klausmeierVegState2 p m h` is locally asymptotically stable under `klausmeierVectorField p m h`,
   yet its Jacobian `J := klausmeierJacobian m h (klausmeierVegState2 p m h)` refutes both
   `0 < J 0 0 + J 1 1` and `J 0 0 * J 1 1 - J 0 1 * J 1 0 < 0`; and
2. For `M = ![![1, 1], ![2, 1]]` and `δ = 1`, the literal inequalities `0 < M 0 0 + M 1 1`,
   `M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0`, `0 < δ`, and `0 < M 0 0 * δ + M 1 1` all hold, yet `(0, 0)`
   is not Lyapunov stable under `ODE.prodMatrixCLM M` and the activator-inhibitor sign dichotomy
   fails. -/
theorem erratum_hurwitz_signs_line487_counterexample :
    (let p : ℝ := 6; let m : ℝ := 1 / 2; let h : ℝ := 1 / 10
     let J := klausmeierJacobian m h (klausmeierVegState2 p m h)
     0 < m ∧ 0 < h ∧ m ≤ 2 + 2 * h ^ 2 ∧ klausmeierSaddleNodeP m h < p ∧
       ODE.IsLocallyAsymptoticallyStable (klausmeierVectorField p m h)
         (klausmeierVegState2 p m h) ∧
       ¬ (0 < J 0 0 + J 1 1) ∧ ¬ (J 0 0 * J 1 1 - J 0 1 * J 1 0 < 0)) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 1]]
     let δ : ℝ := 1
     0 < M 0 0 + M 1 1 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0 ∧ 0 < δ ∧ 0 < M 0 0 * δ + M 1 1 ∧
       ¬ ODE.IsLyapunovStable (ODE.prodMatrixCLM M) 0 ∧
       ¬ ((M 0 0 < 0 ∧ 0 < M 1 1 ∧ M 0 1 * M 1 0 < 0 ∧ 0 < δ ∧ δ < 1) ∨
          (0 < M 0 0 ∧ M 1 1 < 0 ∧ M 0 1 * M 1 0 < 0 ∧ 1 < δ))) := by
  constructor
  · dsimp only
    have hm : (0 : ℝ) < 1 / 2 := by norm_num
    have hh_pos : (0 : ℝ) < 1 / 10 := by norm_num
    have hm_le : (1 / 2 : ℝ) ≤ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by norm_num
    have hp_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 6 := by
      rw [klausmeierSaddleNodeP_def]
      linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr
        (by norm_num : (1 : ℝ) + (1 / 10) ^ 2 < 2 ^ 2)]
    have htr_neg := trace_klausmeierJacobian_vegState2_neg hm hh_pos.le hm_le hp_gt
    have hdet_pos := det_klausmeierJacobian_vegState2_pos hm hh_pos.le hp_gt
    rw [Matrix.trace_fin_two] at htr_neg
    rw [Matrix.det_fin_two] at hdet_pos
    exact ⟨hm, hh_pos, hm_le, hp_gt,
      isLocallyAsymptoticallyStable_klausmeierVegState2 hm hh_pos.le hm_le hp_gt,
      not_lt_of_gt htr_neg, not_lt_of_gt hdet_pos⟩
  · dsimp only
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![2, 1]]
    have hdet_neg : M.det < 0 := by norm_num [M, Matrix.det_fin_two]
    have hnot_stab : ¬ ODE.IsLyapunovStable (ODE.prodMatrixCLM M) 0 :=
      ODE.not_isLyapunovStable_of_contDiffAt_det_neg (map_zero _)
        (ODE.prodMatrixCLM M).contDiff.contDiffAt (ODE.prodMatrixCLM M).hasFDerivAt hdet_neg
    refine ⟨by norm_num [M], by norm_num [M], by norm_num, by norm_num [M], hnot_stab, ?_⟩
    norm_num [M]

/-! ### 2. Extended Klausmeier Linearization Entries and Turing Conditions -/

/-- The general reaction Fréchet Jacobian `reactionJacobian` applied to the extended Klausmeier
water and vegetation kinetics equals `klausmeierJacobian m h pt` at every state `pt : ℝ × ℝ`. -/
@[simp, grind =] theorem reactionJacobian_klausmeier (p m h : ℝ) (pt : ℝ × ℝ) :
    reactionJacobian (klausmeierWaterReaction p) (klausmeierVegReaction m h) pt =
      klausmeierJacobian m h pt := by
  have heq : ODE.prodMatrixCLM
      (reactionJacobian (klausmeierWaterReaction p) (klausmeierVegReaction m h) pt) =
      ODE.prodMatrixCLM (klausmeierJacobian m h pt) :=
    (hasFDerivAt_reactionPair
      ((contDiff_klausmeierWaterReaction p).differentiable (by simp) pt)
      ((contDiff_klausmeierVegReaction m h).differentiable (by simp) pt)).unique
      (hasFDerivAt_klausmeierVectorField p m h pt)
  have h10 := congrArg (fun L ↦ L (1, 0)) heq
  have h01 := congrArg (fun L ↦ L (0, 1)) heq
  simp only [ODE.prodMatrixCLM_apply, mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq]
    at h10 h01
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact h10.1 | exact h01.1 | exact h10.2 | exact h01.2

/-- Homogeneous `2 × 2` Jacobian matrix of the extended Klausmeier model evaluated at the upper
vegetated steady state `klausmeierVegState2 p m h`. -/
noncomputable def klausmeierVegJacobian (p m h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  klausmeierJacobian m h (klausmeierVegState2 p m h)

@[grind =] theorem klausmeierVegJacobian_def (p m h : ℝ) :
    klausmeierVegJacobian p m h = klausmeierJacobian m h (klausmeierVegState2 p m h) := rfl

@[simp, grind =] theorem klausmeierVegJacobian_apply (p m h : ℝ) (i j : Fin 2) :
    klausmeierVegJacobian p m h i j = klausmeierJacobian m h (klausmeierVegState2 p m h) i j := rfl

/-- Upper-left `(0, 0)` Jacobian entry `a_KL = -1 - v_2 ^ 2` at `klausmeierVegState2 p m h`. -/
noncomputable def klausmeierAKL (p m h : ℝ) : ℝ := klausmeierVegJacobian p m h 0 0

theorem klausmeierAKL_def (p m h : ℝ) :
    klausmeierAKL p m h = klausmeierVegJacobian p m h 0 0 := rfl

@[simp, grind =] theorem klausmeierAKL_apply (p m h : ℝ) :
    klausmeierAKL p m h = -1 - (klausmeierVegState2 p m h).2 ^ 2 := rfl

/-- Upper-right `(0, 1)` Jacobian entry `b_KL = -2 * v_2 * u_2` at `klausmeierVegState2 p m h`. -/
noncomputable def klausmeierBKL (p m h : ℝ) : ℝ := klausmeierVegJacobian p m h 0 1

theorem klausmeierBKL_def (p m h : ℝ) :
    klausmeierBKL p m h = klausmeierVegJacobian p m h 0 1 := rfl

@[simp, grind =] theorem klausmeierBKL_apply (p m h : ℝ) :
    klausmeierBKL p m h = -2 * (klausmeierVegState2 p m h).2 * (klausmeierVegState2 p m h).1 := rfl

/-- Lower-left `(1, 0)` Jacobian entry `c_KL = v_2 ^ 2 * (1 - h * v_2)` at
`klausmeierVegState2 p m h`. -/
noncomputable def klausmeierCKL (p m h : ℝ) : ℝ := klausmeierVegJacobian p m h 1 0

theorem klausmeierCKL_def (p m h : ℝ) :
    klausmeierCKL p m h = klausmeierVegJacobian p m h 1 0 := rfl

@[simp, grind =] theorem klausmeierCKL_apply (p m h : ℝ) :
    klausmeierCKL p m h =
      (klausmeierVegState2 p m h).2 ^ 2 * (1 - h * (klausmeierVegState2 p m h).2) := rfl

/-- Lower-right `(1, 1)` Jacobian entry `d_KL = -m + 2 * u_2 * v_2 - 3 * h * u_2 * v_2 ^ 2` at
`klausmeierVegState2 p m h`. -/
noncomputable def klausmeierDKL (p m h : ℝ) : ℝ := klausmeierVegJacobian p m h 1 1

theorem klausmeierDKL_def (p m h : ℝ) :
    klausmeierDKL p m h = klausmeierVegJacobian p m h 1 1 := rfl

@[simp, grind =] theorem klausmeierDKL_apply (p m h : ℝ) :
    klausmeierDKL p m h =
      -m + 2 * (klausmeierVegState2 p m h).1 * (klausmeierVegState2 p m h).2 -
        3 * h * (klausmeierVegState2 p m h).1 * (klausmeierVegState2 p m h).2 ^ 2 := rfl

/-- Trace of `klausmeierVegJacobian p m h` in terms of `klausmeierAKL` and `klausmeierDKL`. -/
theorem trace_klausmeierVegJacobian (p m h : ℝ) :
    (klausmeierVegJacobian p m h).trace = klausmeierAKL p m h + klausmeierDKL p m h := by
  rw [Matrix.trace_fin_two, ← klausmeierAKL_def, ← klausmeierDKL_def]

/-- Determinant of `klausmeierVegJacobian p m h` in terms of `klausmeierAKL`, `klausmeierBKL`,
`klausmeierCKL`, and `klausmeierDKL`. -/
theorem det_klausmeierVegJacobian (p m h : ℝ) :
    (klausmeierVegJacobian p m h).det =
      klausmeierAKL p m h * klausmeierDKL p m h -
        klausmeierBKL p m h * klausmeierCKL p m h := by
  rw [Matrix.det_fin_two, ← klausmeierAKL_def, ← klausmeierBKL_def, ← klausmeierCKL_def,
    ← klausmeierDKL_def]

/-- Strict negativity `klausmeierAKL p m h < 0` across all parameters `p, m, h`. -/
theorem klausmeierAKL_neg (p m h : ℝ) : klausmeierAKL p m h < 0 := by
  rw [klausmeierAKL_apply]; nlinarith [sq_nonneg (klausmeierVegState2 p m h).2]

/-- Closed-form absolute value `|klausmeierAKL p m h| = 1 + v_2 ^ 2` across all parameters. -/
theorem abs_klausmeierAKL (p m h : ℝ) :
    |klausmeierAKL p m h| = 1 + (klausmeierVegState2 p m h).2 ^ 2 := by
  rw [abs_of_neg (klausmeierAKL_neg p m h), klausmeierAKL_apply]; ring

/-- Strict negativity `klausmeierBKL p m h < 0` for `0 < m`, `0 ≤ h`, and
`klausmeierSaddleNodeP m h ≤ p`. -/
theorem klausmeierBKL_neg {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : klausmeierBKL p m h < 0 :=
  (klausmeierJacobian_vegState2_entries hm hh hp).2.1

/-- Strict positivity `0 < klausmeierCKL p m h` for `0 < m`, `0 ≤ h`, and
`klausmeierSaddleNodeP m h ≤ p`. -/
theorem klausmeierCKL_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < klausmeierCKL p m h :=
  (klausmeierJacobian_vegState2_entries hm hh hp).2.2.1

/-- Simplified product form `klausmeierDKL p m h = u_2 * v_2 * (1 - 2 * h * v_2)` for `0 < m`,
`0 ≤ h`, and `klausmeierSaddleNodeP m h ≤ p`. -/
theorem klausmeierDKL_eq_mul {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierDKL p m h =
      (klausmeierVegState2 p m h).1 * (klausmeierVegState2 p m h).2 *
        (1 - 2 * h * (klausmeierVegState2 p m h).2) :=
  (klausmeierJacobian_vegState2_entries hm hh hp).2.2.2

/-- Rational vegetation-biomass form
`klausmeierDKL p m h = m * (1 - 2 * h * v_2) / (1 - h * v_2)` for `0 < m`, `0 ≤ h`, and
`klausmeierSaddleNodeP m h ≤ p`. -/
theorem klausmeierDKL_eq_div {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierDKL p m h =
      m * (1 - 2 * h * (klausmeierVegState2 p m h).2) /
        (1 - h * (klausmeierVegState2 p m h).2) := by
  have hv₂ : (klausmeierVegState2 p m h).2 ≠ 0 := (klausmeierVegState2_snd_pos hm hh hp).ne'
  have h1hv₂ : 1 - h * (klausmeierVegState2 p m h).2 ≠ 0 :=
    (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  rw [klausmeierDKL_eq_mul hm hh hp, klausmeierVegState2_fst_eq_div_mul_one_sub hm hh hp]
  field_simp [hv₂, h1hv₂]

/-- **Off-Diagonal Product Balance Identity**: for `0 < m`, `0 ≤ h`, and
`klausmeierSaddleNodeP m h ≤ p`, `klausmeierBKL p m h * klausmeierCKL p m h = -2 * m * v_2 ^ 2`. -/
theorem klausmeierBKL_mul_klausmeierCKL {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierBKL p m h * klausmeierCKL p m h = -2 * m * (klausmeierVegState2 p m h).2 ^ 2 := by
  have hv₂ : (klausmeierVegState2 p m h).2 ≠ 0 := (klausmeierVegState2_snd_pos hm hh hp).ne'
  have h1hv₂ : 1 - h * (klausmeierVegState2 p m h).2 ≠ 0 :=
    (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  rw [klausmeierBKL_apply, klausmeierCKL_apply,
    klausmeierVegState2_fst_eq_div_mul_one_sub hm hh hp]
  have h1hv₂' : 1 - (klausmeierVegState2 p m h).2 * h ≠ 0 := by
    rw [mul_comm]; exact h1hv₂
  field_simp [hv₂, h1hv₂, h1hv₂']

/-- **Unconditional Dispersion Stability for Non-Positive `d_KL`**: for `0 < m`, `0 ≤ h`,
`klausmeierSaddleNodeP m h < p`, and `0 < δ`, whenever `klausmeierDKL p m h ≤ 0`, the upper
vegetated state is linearly dispersion-stable across all spatial wavenumbers (without even needing
`m ≤ 2 + 2 * h ^ 2`). -/
theorem isDispersionStable_klausmeier_of_dKL_nonpos {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) (hδ : 0 < δ) (hd : klausmeierDKL p m h ≤ 0) :
    IsDispersionStable (klausmeierVegJacobian p m h) δ := by
  have ha_neg : klausmeierAKL p m h < 0 := klausmeierAKL_neg p m h
  rw [isDispersionStable_iff_routhHurwitz hδ, trace_klausmeierVegJacobian, ← klausmeierAKL_def,
    ← klausmeierDKL_def]
  exact ⟨by linarith, det_klausmeierJacobian_vegState2_pos hm hh hp, Or.inl (by nlinarith)⟩

/-- **Klausmeier Turing Diffusion-Driven Instability Criterion**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, `0 < δ`, and `klausmeierSaddleNodeP m h < p`, the upper vegetated Jacobian
`klausmeierVegJacobian p m h` is Turing unstable at diffusivity ratio `δ` if and only if
`δ * |klausmeierAKL p m h| < klausmeierDKL p m h` and
`-4 * δ * klausmeierBKL p m h * klausmeierCKL p m h <
  (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2`. -/
theorem isTuringUnstable_klausmeier_iff {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ) (hp : klausmeierSaddleNodeP m h < p) :
    TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ ↔
      δ * |klausmeierAKL p m h| < klausmeierDKL p m h ∧
        -4 * δ * klausmeierBKL p m h * klausmeierCKL p m h <
          (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 := by
  have htr : (klausmeierVegJacobian p m h).trace < 0 :=
    trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp
  have hdet : 0 < (klausmeierVegJacobian p m h).det :=
    det_klausmeierJacobian_vegState2_pos hm hh hp
  have habs : |klausmeierAKL p m h| = -klausmeierAKL p m h := abs_of_neg (klausmeierAKL_neg p m h)
  have hdet_id : (δ * klausmeierAKL p m h + klausmeierDKL p m h) ^ 2 -
      4 * δ * (klausmeierVegJacobian p m h).det =
      (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 +
        4 * δ * klausmeierBKL p m h * klausmeierCKL p m h := by
    rw [det_klausmeierVegJacobian]; ring
  rw [TauCeti.PDE.isTuringUnstable_iff, ← klausmeierAKL_def, ← klausmeierDKL_def, habs]
  exact ⟨fun ⟨_, _, _, hlin, hdisc⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlin, hdisc⟩ ↦ ⟨hδ, htr, hdet, by linarith, by linarith⟩⟩

/-- Any Turing instability of `klausmeierVegJacobian p m h` forces `0 < klausmeierDKL p m h` and
`δ < 1`. -/
theorem isTuringUnstable_klausmeier_dKL_pos_and_delta_lt_one {p m h δ : ℝ}
    (hT : TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ) :
    0 < klausmeierDKL p m h ∧ δ < 1 := by
  obtain ⟨hδ, htr, hdet, hlin, _⟩ := TauCeti.PDE.isTuringUnstable_iff.mp hT
  have hlin' : 0 < klausmeierVegJacobian p m h 0 0 * δ + klausmeierVegJacobian p m h 1 1 := by
    linarith
  rcases turing_minimal_sign_dichotomy_of_hurwitz hδ htr hdet hlin' with
      ⟨_, hd_pos, _, _, hδ_lt⟩ | ⟨ha_pos, _, _, _⟩
  · exact ⟨hd_pos, hδ_lt⟩
  · exact False.elim (not_lt_of_gt (klausmeierAKL_neg p m h) ha_pos)

/-- **Klausmeier Turing Bifurcation Criterion**: for `0 < m`, `0 ≤ h`, `m ≤ 2 + 2 * h ^ 2`, `0 < δ`,
and `klausmeierSaddleNodeP m h < p`, a strictly positive critical bifurcation wavenumber `k_c > 0`
exists for `(klausmeierVegJacobian p m h, δ)` if and only if
`δ * |klausmeierAKL p m h| < klausmeierDKL p m h` and
`(δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 =
  -4 * δ * klausmeierBKL p m h * klausmeierCKL p m h`. -/
theorem klausmeier_turing_bifurcation_iff {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ) (hp : klausmeierSaddleNodeP m h < p) :
    (∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p m h) δ k_c) ↔
      δ * |klausmeierAKL p m h| < klausmeierDKL p m h ∧
        (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 =
          -4 * δ * klausmeierBKL p m h * klausmeierCKL p m h := by
  have htr : (klausmeierVegJacobian p m h).trace < 0 :=
    trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp
  have habs : |klausmeierAKL p m h| = -klausmeierAKL p m h := abs_of_neg (klausmeierAKL_neg p m h)
  rw [exists_pos_criticalBifurcationWavenumber_iff hδ htr, ← klausmeierAKL_def,
    ← klausmeierBKL_def, ← klausmeierCKL_def, ← klausmeierDKL_def, habs]
  have hsq : (klausmeierAKL p m h * δ - klausmeierDKL p m h) ^ 2 =
      (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 := by ring
  rw [hsq]
  exact ⟨fun ⟨hlin, htang⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hlin, htang⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- At any Klausmeier Turing bifurcation point (`δ * |a_KL| < d_KL` and
`(δ * a_KL - d_KL) ^ 2 = -4 * δ * b_KL * c_KL`), the unique critical bifurcation wavenumber is
`Real.sqrt ((klausmeierDKL p m h - δ * |klausmeierAKL p m h|) / (2 * δ))`. -/
theorem klausmeier_criticalBifurcationWavenumber_iff_eq_sqrt {p m h δ k_c : ℝ}
    (hm : 0 < m) (hh : 0 ≤ h) (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hp : klausmeierSaddleNodeP m h < p)
    (hcond1 : δ * |klausmeierAKL p m h| < klausmeierDKL p m h)
    (hcond2 : (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 =
      -4 * δ * klausmeierBKL p m h * klausmeierCKL p m h) :
    IsCriticalBifurcationWavenumber (klausmeierVegJacobian p m h) δ k_c ↔
      k_c = Real.sqrt ((klausmeierDKL p m h - δ * |klausmeierAKL p m h|) / (2 * δ)) := by
  have htr : (klausmeierVegJacobian p m h).trace < 0 :=
    trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp
  have habs : |klausmeierAKL p m h| = -klausmeierAKL p m h := abs_of_neg (klausmeierAKL_neg p m h)
  have hlin : 0 < klausmeierVegJacobian p m h 0 0 * δ + klausmeierVegJacobian p m h 1 1 := by
    rw [← klausmeierAKL_def, ← klausmeierDKL_def]
    have hcond1' : δ * (-klausmeierAKL p m h) < klausmeierDKL p m h := habs ▸ hcond1
    linarith
  have htang : (klausmeierVegJacobian p m h 0 0 * δ - klausmeierVegJacobian p m h 1 1) ^ 2 =
      -4 * δ * klausmeierVegJacobian p m h 0 1 * klausmeierVegJacobian p m h 1 0 := by
    rw [← klausmeierAKL_def, ← klausmeierBKL_def, ← klausmeierCKL_def, ← klausmeierDKL_def]
    linear_combination hcond2
  rw [isCriticalBifurcationWavenumber_iff_eq_sqrt hδ htr hlin htang]
  have hnum : klausmeierVegJacobian p m h 0 0 * δ + klausmeierVegJacobian p m h 1 1 =
      klausmeierDKL p m h - δ * |klausmeierAKL p m h| := by
    rw [← klausmeierAKL_def, ← klausmeierDKL_def, habs]; ring
  rw [hnum]

/-- **Universal Exclusion of Turing Condition 1 for `m ≤ δ`**: whenever `0 < m`, `0 ≤ h`, `m ≤ δ`,
and `klausmeierSaddleNodeP m h ≤ p`, `klausmeierDKL p m h < δ * |klausmeierAKL p m h|`. -/
theorem klausmeierDKL_lt_mul_abs_klausmeierAKL_of_le {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hmδ : m ≤ δ) (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierDKL p m h < δ * |klausmeierAKL p m h| := by
  let v₂ := (klausmeierVegState2 p m h).2
  have hv₂_pos : 0 < v₂ := klausmeierVegState2_snd_pos hm hh hp
  have h1hv₂_pos : 0 < 1 - h * v₂ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp
  have hd_le_m : klausmeierDKL p m h ≤ m := by
    rw [klausmeierDKL_eq_div hm hh hp, div_le_iff₀ h1hv₂_pos]
    have hhv₂ : 0 ≤ h * v₂ := mul_nonneg hh hv₂_pos.le
    nlinarith
  have hδ_pos : 0 < δ := hm.trans_le hmδ
  rw [abs_klausmeierAKL]
  change klausmeierDKL p m h < δ * (1 + v₂ ^ 2)
  nlinarith [sq_pos_of_pos hv₂_pos]

/-- **Global Dispersion Stability and Absence of Turing Bifurcations for `m ≤ δ`**: whenever
`0 < m`, `0 ≤ h`, `m ≤ 2 + 2 * h ^ 2`, and `m ≤ δ`, for every `p > klausmeierSaddleNodeP m h`, the
upper vegetated state is linearly dispersion-stable across all spatial wavenumbers, is not Turing
unstable, and admits no positive critical bifurcation wavenumber. -/
theorem isDispersionStable_klausmeier_of_le {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hmδ : m ≤ δ) (hp : klausmeierSaddleNodeP m h < p) :
    IsDispersionStable (klausmeierVegJacobian p m h) δ ∧
      ¬ TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ ∧
      ¬ ∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p m h) δ k_c := by
  have hδ_pos : 0 < δ := hm.trans_le hmδ
  have hlt := klausmeierDKL_lt_mul_abs_klausmeierAKL_of_le hm hh hmδ hp.le
  have habs : |klausmeierAKL p m h| = -klausmeierAKL p m h := abs_of_neg (klausmeierAKL_neg p m h)
  have hlt' : klausmeierDKL p m h < δ * (-klausmeierAKL p m h) := habs ▸ hlt
  have hstab : IsDispersionStable (klausmeierVegJacobian p m h) δ := by
    rw [isDispersionStable_iff_routhHurwitz hδ_pos, ← klausmeierAKL_def, ← klausmeierDKL_def]
    exact ⟨trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp,
      det_klausmeierJacobian_vegState2_pos hm hh hp, Or.inl (by linarith)⟩
  refine ⟨hstab, ?_, ?_⟩
  · rw [isTuringUnstable_klausmeier_iff hm hh hm_le hδ_pos hp]
    exact fun ⟨hcond1, _⟩ ↦ not_lt_of_gt hlt hcond1
  · rw [klausmeier_turing_bifurcation_iff hm hh hm_le hδ_pos hp]
    exact fun ⟨hcond1, _⟩ ↦ not_lt_of_gt hlt hcond1

/-- Scalar Turing tangency residual
`(δ * a_KL - d_KL) ^ 2 + 4 * δ * b_KL * c_KL` whose roots with `δ * |a_KL| < d_KL` locate Turing
bifurcation points `p_T`, with positive values corresponding to Turing instability and negative
values to dispersion stability. -/
noncomputable def klausmeierTuringResidual (p m h δ : ℝ) : ℝ :=
  (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 +
    4 * δ * klausmeierBKL p m h * klausmeierCKL p m h

theorem klausmeierTuringResidual_def (p m h δ : ℝ) :
    klausmeierTuringResidual p m h δ =
      (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 +
        4 * δ * klausmeierBKL p m h * klausmeierCKL p m h := rfl

@[simp, grind =] theorem klausmeierTuringResidual_apply (p m h δ : ℝ) :
    klausmeierTuringResidual p m h δ =
      (δ * klausmeierAKL p m h - klausmeierDKL p m h) ^ 2 +
        4 * δ * klausmeierBKL p m h * klausmeierCKL p m h := rfl

/-- **Polynomial Reduction of the Klausmeier Turing Residual**: multiplying
`klausmeierTuringResidual p m h δ` by `(1 - h * v_2) ^ 2` (`0 < m`, `0 ≤ h`, `p_SN ≤ p`) clears all
denominators and expresses the Turing residual purely as a polynomial in `v_2`:
`(δ * (1 + v_2 ^ 2) * (1 - h * v_2) + m * (1 - 2 * h * v_2)) ^ 2 -
  8 * δ * m * v_2 ^ 2 * (1 - h * v_2) ^ 2`. -/
theorem one_sub_sq_mul_klausmeierTuringResidual {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    let v₂ := (klausmeierVegState2 p m h).2
    (1 - h * v₂) ^ 2 * klausmeierTuringResidual p m h δ =
      (δ * (1 + v₂ ^ 2) * (1 - h * v₂) + m * (1 - 2 * h * v₂)) ^ 2 -
        8 * δ * m * v₂ ^ 2 * (1 - h * v₂) ^ 2 := by
  intro v₂
  have h1hv₂ : 1 - h * v₂ ≠ 0 := (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  have hbc := klausmeierBKL_mul_klausmeierCKL hm hh hp
  have hd := klausmeierDKL_eq_div hm hh hp
  rw [klausmeierTuringResidual_def,
    show 4 * δ * klausmeierBKL p m h * klausmeierCKL p m h =
      4 * δ * (klausmeierBKL p m h * klausmeierCKL p m h) by ring,
    hbc, hd, klausmeierAKL_apply]
  change (1 - h * v₂) ^ 2 *
      ((δ * (-1 - v₂ ^ 2) - m * (1 - 2 * h * v₂) / (1 - h * v₂)) ^ 2 +
        4 * δ * (-2 * m * v₂ ^ 2)) = _
  field_simp [h1hv₂]
  ring

private lemma continuousOn_klausmeierEntries {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    ContinuousOn (fun p ↦ klausmeierAKL p m h) (Ici 0) ∧
      ContinuousOn (fun p ↦ klausmeierBKL p m h) (Ici 0) ∧
      ContinuousOn (fun p ↦ klausmeierCKL p m h) (Ici 0) ∧
      ContinuousOn (fun p ↦ klausmeierDKL p m h) (Ici 0) := by
  have hdisc : ContinuousOn (fun p ↦ Real.sqrt (klausmeierDisc p m h)) (Ici 0) := by
    have hc : Continuous (fun p ↦ Real.sqrt (p ^ 2 - 4 * h * m * p - 4 * m ^ 2)) := by fun_prop
    simpa only [klausmeierDisc_def] using hc.continuousOn
  have hden1 : ∀ p ∈ Ici (0 : ℝ), (2 + 2 * h ^ 2 : ℝ) ≠ 0 := fun _ _ ↦ by positivity
  have hden2 : ∀ p ∈ Ici (0 : ℝ), 2 * m + 2 * h * p ≠ 0 := fun p hp ↦ by
    have hp0 : 0 ≤ p := hp
    exact (by positivity : 0 < 2 * m + 2 * h * p).ne'
  have hu : ContinuousOn (fun p ↦ (klausmeierVegState2 p m h).1) (Ici 0) := by
    simp only [klausmeierVegState2_fst]
    exact (((continuousOn_const.add continuousOn_id).add
      (continuousOn_const.mul continuousOn_id)).sub hdisc).div continuousOn_const hden1
  have hv : ContinuousOn (fun p ↦ (klausmeierVegState2 p m h).2) (Ici 0) := by
    simp only [klausmeierVegState2_snd]
    exact (continuousOn_id.add hdisc).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hden2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [klausmeierAKL_apply]; exact continuousOn_const.sub (hv.pow 2)
  · simp only [klausmeierBKL_apply]; exact (continuousOn_const.mul hv).mul hu
  · simp only [klausmeierCKL_apply]
    exact (hv.pow 2).mul (continuousOn_const.sub (continuousOn_const.mul hv))
  · simp only [klausmeierDKL_apply]
    exact ((continuousOn_const.add ((continuousOn_const.mul hu).mul hv)).sub
      (((continuousOn_const.mul hu).mul (hv.pow 2))))

/-- Continuity of `p ↦ klausmeierTuringResidual p m h δ` on `[0, ∞)` for `0 < m` and `0 ≤ h`. -/
theorem continuousOn_klausmeierTuringResidual {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (δ : ℝ) :
    ContinuousOn (fun p ↦ klausmeierTuringResidual p m h δ) (Ici 0) := by
  obtain ⟨ha, hb, hc, hd⟩ := continuousOn_klausmeierEntries hm hh
  simp only [klausmeierTuringResidual_def]
  exact (((continuousOn_const.mul ha).sub hd).pow 2).add (((continuousOn_const.mul hb).mul hc))

private lemma exists_mem_Ioo_eq_zero_of_pos_of_neg {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hb : g b < 0) :
    ∃ x ∈ Ioo a b, g x = 0 := by
  have hmem : (0 : ℝ) ∈ g '' Icc a b :=
    intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  rcases hmem with ⟨x, ⟨hax, hxb⟩, hx0⟩
  have hne_a : x ≠ a := fun h ↦ by subst h; linarith
  have hne_b : x ≠ b := fun h ↦ by subst h; linarith
  exact ⟨x, ⟨lt_of_le_of_ne hax hne_a.symm, lt_of_le_of_ne hxb hne_b⟩, hx0⟩

/-! ### 3. Biomass Monotonicity, Turing Margin, Critical Diffusion, and Stability Dichotomy -/

private lemma klausmeierVegState2_p_mul_eq {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    p * ((klausmeierVegState2 p m h).2 * (1 - h * (klausmeierVegState2 p m h).2)) =
      m * (1 + (klausmeierVegState2 p m h).2 ^ 2) := by
  let v := (klausmeierVegState2 p m h).2
  have hdiv : p / (1 + v ^ 2) = m / (v * (1 - h * v)) :=
    (klausmeierVegState2_fst_eq_div_one_add_sq hm hh hp).symm.trans
      (klausmeierVegState2_fst_eq_div_mul_one_sub hm hh hp)
  have hden1 : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : v * (1 - h * v) ≠ 0 :=
    mul_ne_zero (klausmeierVegState2_snd_pos hm hh hp).ne'
      (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  exact (div_eq_div_iff hden1 hden2).mp hdiv

/-- Nonnegativity `0 ≤ v_2 ^ 2 + 2 * h * v_2 - 1` along the upper vegetated branch for all
`p ≥ klausmeierSaddleNodeP m h` (`0 < m`, `0 ≤ h`). -/
theorem klausmeierVegState2_quad_nonneg {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    0 ≤ (klausmeierVegState2 p m h).2 ^ 2 + 2 * h * (klausmeierVegState2 p m h).2 - 1 := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [klausmeierVegState2_snd_at_saddleNode hm]
    have hsq : Real.sqrt (1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  · exact (klausmeierVegState2_quad_pos hm hh hgt).le

/-- **Strict Monotonicity of Upper-Branch Vegetation Biomass**: for `0 < m` and `0 ≤ h`, the upper
vegetated steady-state biomass `p ↦ (klausmeierVegState2 p m h).2` is strictly increasing on
`[klausmeierSaddleNodeP m h, ∞)`. -/
theorem strictMonoOn_klausmeierVegState2_snd {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    StrictMonoOn (fun p ↦ (klausmeierVegState2 p m h).2) (Ici (klausmeierSaddleNodeP m h)) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hp₁_le : klausmeierSaddleNodeP m h ≤ p₁ := hp₁
  have hp₂_le : klausmeierSaddleNodeP m h ≤ p₂ := hp₂
  have hp₂_gt : klausmeierSaddleNodeP m h < p₂ := hp₁_le.trans_lt hlt
  set v := (klausmeierVegState2 p₁ m h).2
  set w := (klausmeierVegState2 p₂ m h).2
  have hv_pos : 0 < v := klausmeierVegState2_snd_pos hm hh hp₁_le
  have hw_pos : 0 < w := klausmeierVegState2_snd_pos hm hh hp₂_le
  have h1hv : 0 < 1 - h * v := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp₁_le
  have h1hw : 0 < 1 - h * w := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp₂_le
  have heq₁ : p₁ * (v * (1 - h * v)) = m * (1 + v ^ 2) :=
    klausmeierVegState2_p_mul_eq hm hh hp₁_le
  have heq₂ : p₂ * (w * (1 - h * w)) = m * (1 + w ^ 2) :=
    klausmeierVegState2_p_mul_eq hm hh hp₂_le
  have hid : m * (w - v) * (v * w + h * (v + w) - 1) =
      (p₂ - p₁) * (v * (1 - h * v)) * (w * (1 - h * w)) := by
    linear_combination -(v * (1 - h * v)) * heq₂ + (w * (1 - h * w)) * heq₁
  have hrhs_pos : 0 < (p₂ - p₁) * (v * (1 - h * v)) * (w * (1 - h * w)) :=
    mul_pos (mul_pos (sub_pos.mpr hlt) (mul_pos hv_pos h1hv)) (mul_pos hw_pos h1hw)
  have hw_quad : 0 < w ^ 2 + 2 * h * w - 1 := klausmeierVegState2_quad_pos hm hh hp₂_gt
  by_contra hle; push Not at hle
  have hfac_pos : 0 < v * w + h * (v + w) - 1 := by
    have hdiff : 0 ≤ (v - w) * (w + h) := mul_nonneg (sub_nonneg.mpr hle) (by positivity)
    linarith [show (v * w + h * (v + w) - 1) - (w ^ 2 + 2 * h * w - 1) = (v - w) * (w + h) by ring]
  have hnonpos : m * (w - v) * (v * w + h * (v + w) - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hle))
      hfac_pos.le
  linarith

/-- Rational vegetation-biomass formula for the upper-branch Jacobian determinant: for `0 < m`,
`0 ≤ h`, and `p ≥ klausmeierSaddleNodeP m h`,
`(klausmeierVegJacobian p m h).det = m * (v_2 ^ 2 + 2 * h * v_2 - 1) / (1 - h * v_2)`. -/
theorem det_klausmeierVegJacobian_eq_div {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierVegJacobian p m h).det =
      m * ((klausmeierVegState2 p m h).2 ^ 2 + 2 * h * (klausmeierVegState2 p m h).2 - 1) /
        (1 - h * (klausmeierVegState2 p m h).2) := by
  let u := (klausmeierVegState2 p m h).1
  let v := (klausmeierVegState2 p m h).2
  have hv : v ≠ 0 := (klausmeierVegState2_snd_pos hm hh hp).ne'
  have h1hv : 1 - h * v ≠ 0 := (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  have h1hv' : 1 - v * h ≠ 0 := by rw [mul_comm]; exact h1hv
  have hu_eq : u = m / (v * (1 - h * v)) := klausmeierVegState2_fst_eq_div_mul_one_sub hm hh hp
  have hveg : u * v * (1 - h * v) = m := by rw [hu_eq]; field_simp [hv, h1hv, h1hv']
  rw [klausmeierVegJacobian_def, ← Prod.mk.eta (p := klausmeierVegState2 p m h),
    det_klausmeierJacobian_of_veg_balance hveg]
  change u * v * (v ^ 2 + 2 * h * v - 1) = m * (v ^ 2 + 2 * h * v - 1) / (1 - h * v)
  rw [hu_eq]; field_simp [hv, h1hv, h1hv']

/-- Critical diffusivity threshold `klausmeierCriticalDiffusion m h = m / (2 * (1 + h ^ 2))`
separating the pattern-forming Turing regime (`0 < δ < m / (2 * (1 + h ^ 2))`) from the purely
homogeneous saddle-node tipping regime (`δ ≥ m / (2 * (1 + h ^ 2))`). -/
noncomputable def klausmeierCriticalDiffusion (m h : ℝ) : ℝ := m / (2 * (1 + h ^ 2))

theorem klausmeierCriticalDiffusion_def (m h : ℝ) :
    klausmeierCriticalDiffusion m h = m / (2 * (1 + h ^ 2)) := rfl

@[simp, grind =] theorem klausmeierCriticalDiffusion_apply (m h : ℝ) :
    klausmeierCriticalDiffusion m h = m / (2 * (1 + h ^ 2)) := rfl

/-- Strict positivity `0 < klausmeierCriticalDiffusion m h` for `0 < m` and every `h : ℝ`. -/
theorem klausmeierCriticalDiffusion_pos {m : ℝ} (hm : 0 < m) (h : ℝ) :
    0 < klausmeierCriticalDiffusion m h := by
  rw [klausmeierCriticalDiffusion_def]; positivity

/-- Strict bound `klausmeierCriticalDiffusion m h < m` for `0 < m` and every `h : ℝ`. -/
theorem klausmeierCriticalDiffusion_lt_self {m : ℝ} (hm : 0 < m) (h : ℝ) :
    klausmeierCriticalDiffusion m h < m := by
  rw [klausmeierCriticalDiffusion_def, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg h]

/-- Scalar Turing stability margin
`klausmeierDKL p m h + δ * klausmeierAKL p m h - 2 * √(δ * det(klausmeierVegJacobian p m h))`
along the upper vegetated branch: negative values characterize dispersion stability, zero
characterizes heterogeneous Turing bifurcation points `p_T`, and positive values characterize
Turing diffusion-driven instability. -/
noncomputable def klausmeierTuringMargin (p m h δ : ℝ) : ℝ :=
  klausmeierDKL p m h + δ * klausmeierAKL p m h -
    2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det)

theorem klausmeierTuringMargin_def (p m h δ : ℝ) :
    klausmeierTuringMargin p m h δ =
      klausmeierDKL p m h + δ * klausmeierAKL p m h -
        2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det) := rfl

@[simp, grind =] theorem klausmeierTuringMargin_apply (p m h δ : ℝ) :
    klausmeierTuringMargin p m h δ =
      klausmeierDKL p m h + δ * klausmeierAKL p m h -
        2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det) := rfl

private lemma sub_neg_iff_nonpos_or_sq_lt {A B : ℝ} (hB : 0 < B) :
    A - B < 0 ↔ A ≤ 0 ∨ A ^ 2 < B ^ 2 := by
  refine ⟨fun hlt ↦ ?_, fun hor ↦ ?_⟩
  · rcases le_or_gt A 0 with hle | hgt
    · exact Or.inl hle
    · exact Or.inr (by nlinarith)
  · rcases hor with hle | hsq
    · linarith
    · by_contra hge; push Not at hge; nlinarith

private lemma sub_eq_zero_iff_pos_and_sq_eq {A B : ℝ} (hB : 0 < B) :
    A - B = 0 ↔ 0 < A ∧ A ^ 2 = B ^ 2 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hA, hsq⟩ ↦ ?_⟩
  · have hAB : A = B := sub_eq_zero.mp h0
    exact ⟨hAB ▸ hB, by rw [hAB]⟩
  · have hfac : (A - B) * (A + B) = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp hfac).resolve_right (by linarith)

private lemma sub_pos_iff_pos_and_sq_gt {A B : ℝ} (hB : 0 < B) :
    0 < A - B ↔ 0 < A ∧ B ^ 2 < A ^ 2 := by
  refine ⟨fun hpos ↦ ⟨by linarith, by nlinarith⟩, fun ⟨hA, hsq⟩ ↦ ?_⟩
  by_contra hle; push Not at hle; nlinarith

private lemma turingMargin_sqrt_pos_and_sq {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hp : klausmeierSaddleNodeP m h < p) :
    let B := 2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det)
    0 < B ∧ B ^ 2 = 4 * δ * (klausmeierVegJacobian p m h).det := by
  intro B
  have hdet : 0 < (klausmeierVegJacobian p m h).det :=
    det_klausmeierJacobian_vegState2_pos hm hh hp
  exact ⟨mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hδ hdet)),
    by dsimp [B]; rw [mul_pow, Real.sq_sqrt (mul_pos hδ hdet).le]; ring⟩

/-- **Turing Margin Characterization of Dispersion Stability**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, `0 < δ`, and `klausmeierSaddleNodeP m h < p`, the upper vegetated state is
linearly dispersion-stable across all spatial wavenumbers iff
`klausmeierTuringMargin p m h δ < 0`. -/
theorem isDispersionStable_klausmeier_iff_turingMargin_neg {p m h δ : ℝ} (hm : 0 < m)
    (hh : 0 ≤ h) (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hp : klausmeierSaddleNodeP m h < p) :
    IsDispersionStable (klausmeierVegJacobian p m h) δ ↔
      klausmeierTuringMargin p m h δ < 0 := by
  obtain ⟨hB_pos, hB_sq⟩ := turingMargin_sqrt_pos_and_sq hm hh hδ hp
  set A := klausmeierDKL p m h + δ * klausmeierAKL p m h
  set B := 2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det)
  have hA_comm : δ * klausmeierVegJacobian p m h 0 0 + klausmeierVegJacobian p m h 1 1 = A := by
    rw [← klausmeierAKL_def, ← klausmeierDKL_def]; ring
  rw [isDispersionStable_iff_routhHurwitz hδ, hA_comm, ← hB_sq, klausmeierTuringMargin_def,
    show klausmeierDKL p m h + δ * klausmeierAKL p m h - B = A - B from rfl,
    sub_neg_iff_nonpos_or_sq_lt hB_pos]
  exact ⟨fun ⟨_, _, hor⟩ ↦ hor, fun hor ↦ ⟨trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp,
    det_klausmeierJacobian_vegState2_pos hm hh hp, hor⟩⟩

/-- **Turing Margin Characterization of Turing Bifurcation Points**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, `0 < δ`, and `klausmeierSaddleNodeP m h < p`, a strictly positive critical
bifurcation wavenumber `k_c > 0` exists iff `klausmeierTuringMargin p m h δ = 0`. -/
theorem klausmeier_turing_bifurcation_iff_turingMargin_eq_zero {p m h δ : ℝ} (hm : 0 < m)
    (hh : 0 ≤ h) (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hp : klausmeierSaddleNodeP m h < p) :
    (∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p m h) δ k_c) ↔
      klausmeierTuringMargin p m h δ = 0 := by
  obtain ⟨hB_pos, hB_sq⟩ := turingMargin_sqrt_pos_and_sq hm hh hδ hp
  set A := klausmeierDKL p m h + δ * klausmeierAKL p m h
  set B := 2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det)
  have htang_iff : (klausmeierVegJacobian p m h 0 0 * δ - klausmeierVegJacobian p m h 1 1) ^ 2 =
      -4 * δ * klausmeierVegJacobian p m h 0 1 * klausmeierVegJacobian p m h 1 0 ↔
      A ^ 2 = B ^ 2 := by
    rw [hB_sq, det_klausmeierVegJacobian, ← klausmeierAKL_def, ← klausmeierBKL_def,
      ← klausmeierCKL_def, ← klausmeierDKL_def]
    have hid : A ^ 2 - 4 * δ * (klausmeierAKL p m h * klausmeierDKL p m h -
        klausmeierBKL p m h * klausmeierCKL p m h) =
        (klausmeierAKL p m h * δ - klausmeierDKL p m h) ^ 2 +
          4 * δ * klausmeierBKL p m h * klausmeierCKL p m h := by dsimp [A]; ring
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hA_comm : klausmeierVegJacobian p m h 0 0 * δ + klausmeierVegJacobian p m h 1 1 = A := by
    rw [← klausmeierAKL_def, ← klausmeierDKL_def]; ring
  have htr : (klausmeierVegJacobian p m h).trace < 0 :=
    trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp
  rw [exists_pos_criticalBifurcationWavenumber_iff hδ htr, hA_comm, htang_iff,
    klausmeierTuringMargin_def,
    show klausmeierDKL p m h + δ * klausmeierAKL p m h - B = A - B from rfl,
    sub_eq_zero_iff_pos_and_sq_eq hB_pos]

/-- **Turing Margin Characterization of Turing Instability**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, `0 < δ`, and `klausmeierSaddleNodeP m h < p`, the upper vegetated state is
Turing unstable iff `0 < klausmeierTuringMargin p m h δ`. -/
theorem isTuringUnstable_klausmeier_iff_turingMargin_pos {p m h δ : ℝ} (hm : 0 < m)
    (hh : 0 ≤ h) (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hp : klausmeierSaddleNodeP m h < p) :
    TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ ↔
      0 < klausmeierTuringMargin p m h δ := by
  obtain ⟨hB_pos, hB_sq⟩ := turingMargin_sqrt_pos_and_sq hm hh hδ hp
  set A := klausmeierDKL p m h + δ * klausmeierAKL p m h
  set B := 2 * Real.sqrt (δ * (klausmeierVegJacobian p m h).det)
  have hA_comm : δ * klausmeierVegJacobian p m h 0 0 + klausmeierVegJacobian p m h 1 1 = A := by
    rw [← klausmeierAKL_def, ← klausmeierDKL_def]; ring
  rw [TauCeti.PDE.isTuringUnstable_iff, hA_comm, ← hB_sq, klausmeierTuringMargin_def,
    show klausmeierDKL p m h + δ * klausmeierAKL p m h - B = A - B from rfl,
    sub_pos_iff_pos_and_sq_gt hB_pos]
  exact ⟨fun ⟨_, _, _, hA, hsq⟩ ↦ ⟨hA, hsq⟩,
    fun ⟨hA, hsq⟩ ↦ ⟨hδ, trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp,
      det_klausmeierJacobian_vegState2_pos hm hh hp, hA, hsq⟩⟩

/-- **Strict Anti-Monotonicity of the Klausmeier Turing Margin**: for `0 < m`, `0 ≤ h`, and
`0 < δ`, `p ↦ klausmeierTuringMargin p m h δ` is strictly decreasing on
`[klausmeierSaddleNodeP m h, ∞)`. -/
theorem strictAntiOn_klausmeierTuringMargin {m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hδ : 0 < δ) :
    StrictAntiOn (fun p ↦ klausmeierTuringMargin p m h δ) (Ici (klausmeierSaddleNodeP m h)) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hp₁_le : klausmeierSaddleNodeP m h ≤ p₁ := hp₁
  have hp₂_le : klausmeierSaddleNodeP m h ≤ p₂ := hp₂
  have hv_lt : (klausmeierVegState2 p₁ m h).2 < (klausmeierVegState2 p₂ m h).2 :=
    strictMonoOn_klausmeierVegState2_snd hm hh hp₁ hp₂ hlt
  set v₁ := (klausmeierVegState2 p₁ m h).2
  set v₂ := (klausmeierVegState2 p₂ m h).2
  have hv₁_pos : 0 < v₁ := klausmeierVegState2_snd_pos hm hh hp₁_le
  have h1hv₁ : 0 < 1 - h * v₁ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp₁_le
  have h1hv₂ : 0 < 1 - h * v₂ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp₂_le
  have hq₁_nn : 0 ≤ v₁ ^ 2 + 2 * h * v₁ - 1 := klausmeierVegState2_quad_nonneg hm hh hp₁_le
  have hq_lt : v₁ ^ 2 + 2 * h * v₁ - 1 < v₂ ^ 2 + 2 * h * v₂ - 1 := by
    have hfac : 0 < (v₂ - v₁) * (v₂ + v₁ + 2 * h) :=
      mul_pos (sub_pos.mpr hv_lt) (by linarith)
    linarith [show (v₂ ^ 2 + 2 * h * v₂ - 1) - (v₁ ^ 2 + 2 * h * v₁ - 1) =
      (v₂ - v₁) * (v₂ + v₁ + 2 * h) by ring]
  have hd_le : klausmeierDKL p₂ m h ≤ klausmeierDKL p₁ m h := by
    rw [klausmeierDKL_eq_div hm hh hp₂_le, klausmeierDKL_eq_div hm hh hp₁_le]
    change m * (1 - 2 * h * v₂) / (1 - h * v₂) ≤ m * (1 - 2 * h * v₁) / (1 - h * v₁)
    rw [div_le_div_iff₀ h1hv₂ h1hv₁]
    have hdiff : m * (1 - 2 * h * v₂) * (1 - h * v₁) - m * (1 - 2 * h * v₁) * (1 - h * v₂) =
        -(m * h * (v₂ - v₁)) := by ring
    have hnn : 0 ≤ m * h * (v₂ - v₁) :=
      mul_nonneg (mul_nonneg hm.le hh) (sub_nonneg.mpr hv_lt.le)
    linarith
  have ha_lt : δ * klausmeierAKL p₂ m h < δ * klausmeierAKL p₁ m h := by
    rw [klausmeierAKL_apply, klausmeierAKL_apply]
    change δ * (-1 - v₂ ^ 2) < δ * (-1 - v₁ ^ 2)
    have hsq_lt : v₁ ^ 2 < v₂ ^ 2 := by nlinarith
    nlinarith
  have hdet₁_nn : 0 ≤ δ * (klausmeierVegJacobian p₁ m h).det := by
    rw [det_klausmeierVegJacobian_eq_div hm hh hp₁_le]
    change 0 ≤ δ * (m * (v₁ ^ 2 + 2 * h * v₁ - 1) / (1 - h * v₁))
    positivity
  have hdet_lt : δ * (klausmeierVegJacobian p₁ m h).det <
      δ * (klausmeierVegJacobian p₂ m h).det := by
    rw [det_klausmeierVegJacobian_eq_div hm hh hp₁_le,
      det_klausmeierVegJacobian_eq_div hm hh hp₂_le]
    change δ * (m * (v₁ ^ 2 + 2 * h * v₁ - 1) / (1 - h * v₁)) <
      δ * (m * (v₂ ^ 2 + 2 * h * v₂ - 1) / (1 - h * v₂))
    refine mul_lt_mul_of_pos_left ((div_lt_div_iff₀ h1hv₁ h1hv₂).mpr ?_) hδ
    have hle_den : 1 - h * v₂ ≤ 1 - h * v₁ := by nlinarith
    have hstep1 : m * (v₁ ^ 2 + 2 * h * v₁ - 1) * (1 - h * v₂) ≤
        m * (v₁ ^ 2 + 2 * h * v₁ - 1) * (1 - h * v₁) :=
      mul_le_mul_of_nonneg_left hle_den (mul_nonneg hm.le hq₁_nn)
    have hstep2 : m * (v₁ ^ 2 + 2 * h * v₁ - 1) * (1 - h * v₁) <
        m * (v₂ ^ 2 + 2 * h * v₂ - 1) * (1 - h * v₁) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq_lt hm) h1hv₁
    exact hstep1.trans_lt hstep2
  have hsqrt_lt : Real.sqrt (δ * (klausmeierVegJacobian p₁ m h).det) <
      Real.sqrt (δ * (klausmeierVegJacobian p₂ m h).det) :=
    Real.sqrt_lt_sqrt hdet₁_nn hdet_lt
  dsimp only
  rw [klausmeierTuringMargin_def, klausmeierTuringMargin_def]
  linarith

/-- **Closed-Form Turing Margin at the Saddle-Node Threshold**: for `0 < m`, `0 ≤ h`, and every
`δ : ℝ`,
`klausmeierTuringMargin (klausmeierSaddleNodeP m h) m h δ =
  (1 + v_SN ^ 2) * (klausmeierCriticalDiffusion m h - δ)`,
where `v_SN = (klausmeierVegState2 (klausmeierSaddleNodeP m h) m h).2`. -/
theorem klausmeierTuringMargin_at_saddleNode {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (δ : ℝ) :
    klausmeierTuringMargin (klausmeierSaddleNodeP m h) m h δ =
      (1 + (klausmeierVegState2 (klausmeierSaddleNodeP m h) m h).2 ^ 2) *
        (klausmeierCriticalDiffusion m h - δ) := by
  let p_sn := klausmeierSaddleNodeP m h
  let v_sn := (klausmeierVegState2 p_sn m h).2
  let s := Real.sqrt (1 + h ^ 2)
  have hs_sq : s ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hv_eq : v_sn = s - h := klausmeierVegState2_snd_at_saddleNode hm
  have h1hv : 1 - h * v_sn ≠ 0 := (one_sub_mul_klausmeierVegState2_snd_pos hm hh le_rfl).ne'
  have h2h : (2 * (1 + h ^ 2) : ℝ) ≠ 0 := by positivity
  have hdet0 : (klausmeierVegJacobian p_sn m h).det = 0 :=
    det_klausmeierJacobian_vegState2_at_saddleNode hm hh
  have hd_id : m * (1 - 2 * h * v_sn) / (1 - h * v_sn) =
      (1 + v_sn ^ 2) * (m / (2 * (1 + h ^ 2))) := by
    rw [mul_div_assoc', eq_div_iff h2h, div_mul_eq_mul_div, div_eq_iff h1hv, hv_eq]
    linear_combination m * (h * s - (1 + 3 * h ^ 2)) * hs_sq
  rw [klausmeierTuringMargin_def, hdet0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero,
    klausmeierDKL_eq_div hm hh le_rfl, klausmeierAKL_apply, klausmeierCriticalDiffusion_def]
  change m * (1 - 2 * h * v_sn) / (1 - h * v_sn) + δ * (-1 - v_sn ^ 2) =
    (1 + v_sn ^ 2) * (m / (2 * (1 + h ^ 2)) - δ)
  rw [hd_id]; ring

/-- Continuity of `p ↦ klausmeierTuringMargin p m h δ` on `[klausmeierSaddleNodeP m h, ∞)` for
`0 < m`, `0 ≤ h`, and every `δ : ℝ`. -/
theorem continuousOn_klausmeierTuringMargin {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (δ : ℝ) :
    ContinuousOn (fun p ↦ klausmeierTuringMargin p m h δ) (Ici (klausmeierSaddleNodeP m h)) := by
  obtain ⟨ha, hb, hc, hd⟩ := continuousOn_klausmeierEntries hm hh
  have hdet : ContinuousOn (fun p ↦ (klausmeierVegJacobian p m h).det) (Ici 0) := by
    simp only [det_klausmeierVegJacobian]; exact (ha.mul hd).sub (hb.mul hc)
  have hmargin0 : ContinuousOn (fun p ↦ klausmeierTuringMargin p m h δ) (Ici 0) := by
    simp only [klausmeierTuringMargin_def]
    exact (hd.add (continuousOn_const.mul ha)).sub
      (continuousOn_const.mul
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hdet)))
  exact hmargin0.mono fun p hp ↦
    (klausmeierSaddleNodeP_pos hm).le.trans (show klausmeierSaddleNodeP m h ≤ p from hp)

/-- **High-Rainfall Dispersion Stability Margin Negativity**: for `0 < m`, `0 ≤ h`, and `0 < δ`,
there exists a sufficiently large rainfall `p_hi > klausmeierSaddleNodeP m h` at which
`klausmeierTuringMargin p_hi m h δ < 0`. -/
theorem exists_klausmeierTuringMargin_neg_of_gt_saddleNode {m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hδ : 0 < δ) :
    ∃ p_hi > klausmeierSaddleNodeP m h, klausmeierTuringMargin p_hi m h δ < 0 := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · let p_hi := klausmeierSaddleNodeP m 0 + 2 * m * (m / δ + 1)
    have hstep : 0 < 2 * m * (m / δ + 1) := by positivity
    have hp_gt : klausmeierSaddleNodeP m 0 < p_hi := by dsimp [p_hi]; linarith
    have hp_pos : 0 < klausmeierSaddleNodeP m 0 := klausmeierSaddleNodeP_pos hm
    set v := (klausmeierVegState2 p_hi m 0).2
    have hv_ge : m / δ + 1 < v := by
      have hden : 2 * m + 2 * (0 : ℝ) * p_hi = 2 * m := by ring
      have hnum : 2 * m * (m / δ + 1) < p_hi + Real.sqrt (klausmeierDisc p_hi m 0) := by
        dsimp [p_hi]; linarith [Real.sqrt_nonneg (klausmeierDisc p_hi m 0)]
      dsimp [v]; rw [hden, lt_div_iff₀ (by positivity)]
      linarith
    have hmd_pos : 0 < m / δ := div_pos hm hδ
    have hv_sq : m / δ < 1 + v ^ 2 := by nlinarith
    have hd_lt : m < δ * (1 + v ^ 2) := by linarith [(div_lt_iff₀ hδ).mp hv_sq]
    have hd_eq : klausmeierDKL p_hi m 0 = m := by
      rw [klausmeierDKL_eq_div hm le_rfl hp_gt.le]; ring
    refine ⟨p_hi, hp_gt, ?_⟩
    rw [klausmeierTuringMargin_def, hd_eq, klausmeierAKL_apply]
    change m + δ * (-1 - v ^ 2) -
      2 * Real.sqrt (δ * (klausmeierVegJacobian p_hi m 0).det) < 0
    linarith [Real.sqrt_nonneg (δ * (klausmeierVegJacobian p_hi m 0).det)]
  · let q := 2 * m + 2 * m / h
    let p_hi := max (klausmeierSaddleNodeP m h + 1) (4 * h * m + q)
    have hp_gt : klausmeierSaddleNodeP m h < p_hi :=
      (lt_add_one _).trans_le (le_max_left _ _)
    have hp_ge : 4 * h * m + q ≤ p_hi := le_max_right _ _
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hdisc_gt : (m / h) ^ 2 < klausmeierDisc p_hi m h := by
      have hp_sub : q ≤ p_hi - 4 * h * m := by linarith
      have hp_q : q ≤ p_hi := by linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hh_pos) hm]
      have hprod : q ^ 2 ≤ p_hi * (p_hi - 4 * h * m) := by nlinarith
      have hq_sq : (m / h) ^ 2 < q ^ 2 - 4 * m ^ 2 := by
        have hid : h ^ 2 * (q ^ 2 - 4 * m ^ 2 - (m / h) ^ 2) = 8 * h * m ^ 2 + 3 * m ^ 2 := by
          dsimp [q]; field_simp [hh_pos.ne']; ring
        exact sub_pos.mp (pos_of_mul_pos_right (by rw [hid]; positivity) (sq_nonneg h))
      rw [klausmeierDisc_def]
      linarith [show p_hi ^ 2 - 4 * h * m * p_hi - 4 * m ^ 2 =
        p_hi * (p_hi - 4 * h * m) - 4 * m ^ 2 by ring]
    have hsqrt_gt : m / h < Real.sqrt (klausmeierDisc p_hi m h) :=
      (Real.lt_sqrt (by positivity)).mpr hdisc_gt
    set v := (klausmeierVegState2 p_hi m h).2
    have hp_hi_pos : 0 < p_hi := (klausmeierSaddleNodeP_pos hm).trans hp_gt
    have hv_gt : 1 < 2 * h * v := by
      have h2h_sqrt : 2 * m < 2 * h * Real.sqrt (klausmeierDisc p_hi m h) := by
        have := mul_lt_mul_of_pos_left hsqrt_gt (by positivity : 0 < 2 * h)
        rwa [show 2 * h * (m / h) = 2 * m by field_simp [hh_pos.ne']] at this
      have hden_pos : 0 < 2 * m + 2 * h * p_hi := by positivity
      dsimp [v]; rw [mul_div_assoc', one_lt_div hden_pos]
      linarith
    have h1hv : 0 < 1 - h * v := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp_gt.le
    have hd_neg : klausmeierDKL p_hi m h < 0 := by
      rw [klausmeierDKL_eq_div hm hh hp_gt.le]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm (by linarith)) h1hv
    have ha_neg : δ * klausmeierAKL p_hi m h < 0 :=
      mul_neg_of_pos_of_neg hδ (klausmeierAKL_neg p_hi m h)
    refine ⟨p_hi, hp_gt, ?_⟩
    rw [klausmeierTuringMargin_def]
    linarith [Real.sqrt_nonneg (δ * (klausmeierVegJacobian p_hi m h).det)]

/-- **Exact Existence Criterion for the Klausmeier Turing Point**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, and `0 < δ`, there exists a Turing bifurcation rainfall threshold
`p_T > klausmeierSaddleNodeP m h` admitting a positive critical bifurcation wavenumber `k_c > 0`
if and only if `δ < klausmeierCriticalDiffusion m h`. -/
theorem exists_klausmeier_turing_point_iff {m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ) :
    (∃ p_T > klausmeierSaddleNodeP m h,
        ∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p_T m h) δ k_c) ↔
      δ < klausmeierCriticalDiffusion m h := by
  let p_sn := klausmeierSaddleNodeP m h
  have hv_fac_pos : 0 < 1 + (klausmeierVegState2 p_sn m h).2 ^ 2 := by positivity
  refine ⟨fun ⟨p_T, hp_T, hc⟩ ↦ ?_, fun hδ_lt ↦ ?_⟩
  · have h0 : klausmeierTuringMargin p_T m h δ = 0 :=
      (klausmeier_turing_bifurcation_iff_turingMargin_eq_zero hm hh hm_le hδ hp_T).mp hc
    have hpos : 0 < klausmeierTuringMargin p_sn m h δ := by
      have hlt := strictAntiOn_klausmeierTuringMargin hm hh hδ
        (le_rfl : p_sn ≤ p_sn) hp_T.le hp_T
      linarith
    rw [klausmeierTuringMargin_at_saddleNode hm hh δ] at hpos
    exact sub_pos.mp (pos_of_mul_pos_right hpos hv_fac_pos.le)
  · have hpos : 0 < klausmeierTuringMargin p_sn m h δ := by
      rw [klausmeierTuringMargin_at_saddleNode hm hh δ]
      exact mul_pos hv_fac_pos (sub_pos.mpr hδ_lt)
    obtain ⟨p_hi, hp_hi, hneg⟩ := exists_klausmeierTuringMargin_neg_of_gt_saddleNode hm hh hδ
    have hcont : ContinuousOn (fun p ↦ klausmeierTuringMargin p m h δ) (Icc p_sn p_hi) :=
      (continuousOn_klausmeierTuringMargin hm hh δ).mono fun _ hp ↦ hp.1
    obtain ⟨p_T, hp_T_mem, hp_T_zero⟩ :=
      exists_mem_Ioo_eq_zero_of_pos_of_neg hp_hi hcont hpos hneg
    exact ⟨p_T, hp_T_mem.1,
      (klausmeier_turing_bifurcation_iff_turingMargin_eq_zero hm hh hm_le hδ hp_T_mem.1).mpr
        hp_T_zero⟩

/-- **Existence and Uniqueness of the Klausmeier Turing Bifurcation Point**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, and `0 < δ < klausmeierCriticalDiffusion m h`, there exists a unique rainfall
threshold `p_T > klausmeierSaddleNodeP m h` at which `(klausmeierVegJacobian p_T m h, δ)` admits a
strictly positive critical bifurcation wavenumber `k_c > 0`. -/
theorem existsUnique_klausmeier_turing_point {m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hδ_lt : δ < klausmeierCriticalDiffusion m h) :
    ∃! p_T : ℝ, klausmeierSaddleNodeP m h < p_T ∧
      ∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p_T m h) δ k_c := by
  obtain ⟨p_T, hp_T, hc⟩ := (exists_klausmeier_turing_point_iff hm hh hm_le hδ).mpr hδ_lt
  refine ⟨p_T, ⟨hp_T, hc⟩, fun q ⟨hq, hcq⟩ ↦ ?_⟩
  have h0_T : klausmeierTuringMargin p_T m h δ = 0 :=
    (klausmeier_turing_bifurcation_iff_turingMargin_eq_zero hm hh hm_le hδ hp_T).mp hc
  have h0_q : klausmeierTuringMargin q m h δ = 0 :=
    (klausmeier_turing_bifurcation_iff_turingMargin_eq_zero hm hh hm_le hδ hq).mp hcq
  exact (strictAntiOn_klausmeierTuringMargin hm hh hδ).injOn hq.le hp_T.le (h0_q.trans h0_T.symm)

/-- **Global Dispersion Stability for `klausmeierCriticalDiffusion m h ≤ δ`**: whenever `0 < m`,
`0 ≤ h`, `m ≤ 2 + 2 * h ^ 2`, and `klausmeierCriticalDiffusion m h ≤ δ`, the upper vegetated state
is linearly dispersion-stable across all spatial wavenumbers and never Turing unstable for every
`p > klausmeierSaddleNodeP m h`. -/
theorem klausmeier_stability_of_criticalDiffusion_le {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ_ge : klausmeierCriticalDiffusion m h ≤ δ)
    (hp : klausmeierSaddleNodeP m h < p) :
    IsDispersionStable (klausmeierVegJacobian p m h) δ ∧
      ¬ TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ := by
  have hδ : 0 < δ := (klausmeierCriticalDiffusion_pos hm h).trans_le hδ_ge
  have hsn_nonpos : klausmeierTuringMargin (klausmeierSaddleNodeP m h) m h δ ≤ 0 := by
    rw [klausmeierTuringMargin_at_saddleNode hm hh δ]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hδ_ge)
  have hneg : klausmeierTuringMargin p m h δ < 0 :=
    (strictAntiOn_klausmeierTuringMargin hm hh hδ le_rfl hp.le hp).trans_le hsn_nonpos
  exact ⟨(isDispersionStable_klausmeier_iff_turingMargin_neg hm hh hm_le hδ hp).mpr hneg,
    fun hT ↦ not_lt_of_gt hneg
      ((isTuringUnstable_klausmeier_iff_turingMargin_pos hm hh hm_le hδ hp).mp hT)⟩

/-- **Global Dispersion Stability When No Turing Point Exists**: for `0 < m`, `0 ≤ h`,
`m ≤ 2 + 2 * h ^ 2`, and `0 < δ`, if no Turing bifurcation point `p_T > klausmeierSaddleNodeP m h`
exists, then for every `p > klausmeierSaddleNodeP m h`, `klausmeierVegJacobian p m h` is linearly
dispersion-stable across all spatial wavenumbers and is not Turing unstable. -/
theorem klausmeier_stability_of_no_turing_point {m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hno : ¬ ∃ p_T > klausmeierSaddleNodeP m h,
        ∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p_T m h) δ k_c)
    {p : ℝ} (hp : klausmeierSaddleNodeP m h < p) :
    IsDispersionStable (klausmeierVegJacobian p m h) δ ∧
      ¬ TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ := by
  rw [exists_klausmeier_turing_point_iff hm hh hm_le hδ, not_lt] at hno
  exact klausmeier_stability_of_criticalDiffusion_le hm hh hm_le hno hp

/-- **Global Stability Above `max p_SN p_T` and Turing Instability on `(p_SN, p_T)`**: for `0 < m`,
`0 ≤ h`, `m ≤ 2 + 2 * h ^ 2`, and `0 < δ`, if `p_T > klausmeierSaddleNodeP m h` is a Turing
bifurcation point (`∃ k_c > 0`, critical wavenumber of `(klausmeierVegJacobian p_T m h, δ)`), then
the upper vegetated state is linearly dispersion-stable for every
`p > max (klausmeierSaddleNodeP m h) p_T` and Turing unstable for every
`p ∈ Set.Ioo (klausmeierSaddleNodeP m h) p_T`. -/
theorem klausmeier_stability_and_instability_of_turing_point {m h δ p_T : ℝ}
    (hm : 0 < m) (hh : 0 ≤ h) (hm_le : m ≤ 2 + 2 * h ^ 2) (hδ : 0 < δ)
    (hp_T : klausmeierSaddleNodeP m h < p_T)
    (hc : ∃ k_c > 0, IsCriticalBifurcationWavenumber (klausmeierVegJacobian p_T m h) δ k_c) :
    (∀ p > max (klausmeierSaddleNodeP m h) p_T,
        IsDispersionStable (klausmeierVegJacobian p m h) δ) ∧
      (∀ p ∈ Set.Ioo (klausmeierSaddleNodeP m h) p_T,
        TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p m h) δ) := by
  have h0 : klausmeierTuringMargin p_T m h δ = 0 :=
    (klausmeier_turing_bifurcation_iff_turingMargin_eq_zero hm hh hm_le hδ hp_T).mp hc
  have hanti := strictAntiOn_klausmeierTuringMargin hm hh hδ
  refine ⟨fun p hp_max ↦ ?_, fun p hp_mem ↦ ?_⟩
  · have hp_sn : klausmeierSaddleNodeP m h < p := (le_max_left _ _).trans_lt hp_max
    have hp_gt : p_T < p := (le_max_right _ _).trans_lt hp_max
    have hneg : klausmeierTuringMargin p m h δ < 0 := by
      linarith [hanti hp_T.le hp_sn.le hp_gt]
    exact (isDispersionStable_klausmeier_iff_turingMargin_neg hm hh hm_le hδ hp_sn).mpr hneg
  · have hpos : 0 < klausmeierTuringMargin p m h δ := by
      linarith [hanti hp_mem.1.le hp_T.le hp_mem.2]
    exact (isTuringUnstable_klausmeier_iff_turingMargin_pos hm hh hm_le hδ hp_mem.1).mpr hpos

end Papers.arxiv_2510_01959
end
