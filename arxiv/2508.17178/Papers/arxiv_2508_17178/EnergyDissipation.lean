module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.GradientStructure
public import Papers.arxiv_2508_17178.ManufacturedAndGronwall

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Discrete Energy Dissipation Law, Classical Limit, and Numerical Experiments

Operator evolution identity `\label{eq.4.1}`, modified compatible energy dissipation via DST-I
lifting and Young interpolation, first-step decay and $\alpha \to 1^-$ asymptotics, and
Examples 5.2--5.4 of `arXiv:2508.17178v1` (Sections 4.3 and 5.2--5.4), all under standard Lean
axioms.

## Main declarations

* `tfch_operator_evolution_eq_4_1`, `cahnHilliard_reaction_diff_le`,
  `gridInner_cahnHilliard_reaction_backDiff_le`, `gridInner_compactLaplacianOp_backDiff`,
  `gridNorm_sq_le_compactGrad_add_negHInv`, `discreteGradFunctionalGH_nonneg`,
  `negHInvInner_discreteCaputoL2_ge`, `modified_energy_dissipation`,
  `tfch_unique_solvability_and_energy_dissipation`, `first_step_free_energy_decay`,
  `tendsto_auxKernelJ_one_left`, `tendsto_modifiedDiscreteEnergy_one_left`,
  `bdf2_energy_correction_le_of_lipschitz`, `example_5_2_3_4_joint_instantiation`,
  `example_5_4_neumann_mass_positive_conserved`.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`): `\label{eq.4.1}`--
  `\label{eq.4.5}`, `\label{Th.4.5}` (L824--924), `\label{Re.2}` (L926--933),
  `\label{ex.5.2}`--`\label{ex.5.4}` (L1186--1300).

## Formalization Notes

* In `\label{Re.2}` (L928--932), $J_{n-k}^{(n)} \to 0$ as $\alpha \to 1^-$, leaving a local
  BDF2-type term $\frac{\rho_{n+1}^{3/2}}{2\kappa(1+\rho_{n+1})\tau_n}
  \|\nabla_\tau u^n\|_{-\mathcal{H}}^2$ in the fixed-mesh limit of $\mathcal{E}^n$: it vanishes
  when $\nabla_\tau u^n = 0$, is strictly positive when $\nabla_\tau u^n \ne 0$ ($M \ge 2$,
  $h, \kappa > 0$), and is $\mathcal{O}(\tau_n)$ under $\|\nabla_\tau u^n\|_{-\mathcal{H}}
  \le C \tau_n$.
-/

public section
namespace Papers.arxiv_2508_17178
open Filter Set Topology
open scoped Matrix

/-! ### 1. Operator Evolution Identity -/
section OperatorEvolution
private theorem tfch_eliminated_step {N M : ℕ} {T : ℝ} {mesh : TemporalMesh N T}
    {α κ ε h : ℝ} {uInit : ZeroBoundaryGridVec M} {u v : ℕ → ZeroBoundaryGridVec M}
    (hsol : IsTFCHSchemeSolution mesh α κ ε h uInit u v) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    discreteCaputoL2 mesh α u n =
      κ • compactLaplacianOp M h (hadamardPow (u n) 3) - κ • compactLaplacianOp M h (u n) -
        (κ * ε ^ 2) • compactLaplacianOp M h (compactLaplacianOp M h (u n)) := by
  rw [isTFCHSchemeSolution_iff, isReactionTFCHSchemeSolution_iff] at hsol
  obtain ⟨heq1, heq2⟩ := hsol.2 n hn1 hnN
  have hv_eq : v n = -compactLaplacianOp M h (u n) := by
    rw [← compactAvgInvOp_compactAvgOp M (v n), heq2, map_neg,
      compactLaplacianOp_eq_inv_secondDiffOp]
  have hreac_eq : mapReactionGrid cahnHilliardReaction (u n) = hadamardPow (u n) 3 - u n :=
    (interiorVecEquiv M).injective (funext fun k ↦ by simp [cahnHilliardReaction_apply])
  have happly := congrArg (compactAvgInvOp M) heq1
  rw [compactAvgInvOp_compactAvgOp, map_add, map_smul, map_smul,
    ← compactLaplacianOp_eq_inv_secondDiffOp, ← compactLaplacianOp_eq_inv_secondDiffOp,
    hv_eq, hreac_eq, map_neg, map_sub, smul_sub, smul_neg] at happly
  rw [happly]; abel

/-- Eliminated discrete Caputo operator evolution identity in
$\mathcal{H} = \mathscr{A}^{-1}\delta_x^2$ for $2 \le n \le N$. -/
theorem tfch_operator_evolution_eq_4_1 {N M : ℕ} {T : ℝ} {mesh : TemporalMesh N T}
    {α κ ε h : ℝ} {uInit : ZeroBoundaryGridVec M} {u v : ℕ → ZeroBoundaryGridVec M}
    (hsol : IsTFCHSchemeSolution mesh α κ ε h uInit u v) {n : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ N) :
    (splittingTheta α * kernelC mesh α n 0 +
        (mesh.ratio n / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff u n -
      ((mesh.ratio n ^ 2 / (1 + mesh.ratio n)) * kernelD mesh α n 0) • backDiff u (n - 1) +
      ∑ k ∈ Finset.Icc 1 n, kernelCTilde mesh α n (n - k) • backDiff u k =
      κ • compactLaplacianOp M h (hadamardPow (u n) 3) -
        κ • compactLaplacianOp M h (u n) -
        (κ * ε ^ 2) • compactLaplacianOp M h (compactLaplacianOp M h (u n)) := by
  rw [← discreteCaputoL2_eq_splitting mesh α u hn2]
  exact tfch_eliminated_step hsol (by omega) hnN
end OperatorEvolution

/-! ### 2. Grid Inner-Product Inequalities and DST-I Spectral Gradient Lifting -/
section EnergyInequalities
private theorem negHInvInner_eq_weighted_coord {M : ℕ} {h : ℝ} (hh : h ≠ 0)
    (u v : ZeroBoundaryGridVec M) :
    negHInvInner h u v = ∑ k : Fin (M - 1),
      (h ^ 3 * Matrix.compactAvgEig (M - 1) k / Matrix.poissonTridiagEig (M - 1) k) *
        ((Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M u) k *
          (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M v) k) := by
  rw [negHInvInner_def, gridInner_def, interiorVecEquiv_negCompactLaplacianInvOp,
    Matrix.compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal (M - 1) hh]
  simp_rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [← (Matrix.isSymm_dstOneMatrix (M - 1)).dotProduct_mulVec_comm, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mulVec_diagonal]; ring

private theorem negHInvInner_compactLaplacianOp_left {M : ℕ} {h : ℝ} (hh : h ≠ 0)
    (w v : ZeroBoundaryGridVec M) :
    negHInvInner h (compactLaplacianOp M h w) v = -gridInner h w v := by
  rw [negHInvInner_symm, negHInvInner_def, gridInner_symm,
    show negCompactLaplacianInvOp M h (compactLaplacianOp M h w) = -w by
      rw [← neg_neg (compactLaplacianOp M h w), map_neg,
        negCompactLaplacianInvOp_neg_compactLaplacianOp hh],
    gridInner_def, gridInner_def, map_neg, neg_dotProduct, mul_neg]

private theorem negHInvNorm_sq_eq_dstOne_sum {M : ℕ} {h : ℝ} (hh : 0 < h)
    (w : ZeroBoundaryGridVec M) :
    (negHInvNorm h w) ^ 2 = ∑ k : Fin (M - 1),
      (h ^ 3 * Matrix.compactAvgEig (M - 1) k / Matrix.poissonTridiagEig (M - 1) k) *
        (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M w) k ^ 2 := by
  rw [negHInvNorm_sq hh, negHInvInner_eq_weighted_coord hh.ne']
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem dstOne_mode_coord_sub {M : ℕ} (a b : ZeroBoundaryGridVec M) (k : Fin (M - 1)) :
    (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M (a - b)) k =
      (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M a) k -
        (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M b) k := by
  rw [map_sub, Matrix.mulVec_sub, Pi.sub_apply]

private theorem discreteGradFunctionalGH_eq_dstOne_sum {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) {α h : ℝ} (hh : 0 < h) (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    discreteGradFunctionalGH mesh α h u n = ∑ k : Fin (M - 1),
      (h ^ 3 * Matrix.compactAvgEig (M - 1) k / Matrix.poissonTridiagEig (M - 1) k) *
        discreteGradFunctionalG mesh α
          (fun m ↦ (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M (u m)) k) n := by
  rw [discreteGradFunctionalGH_def]
  simp_rw [discreteGradFunctionalG_def, backDiff_apply, ← dstOne_mode_coord_sub, ← backDiff_apply,
    mul_add, Finset.sum_add_distrib]
  rw [negHInvNorm_sq_eq_dstOne_sum hh (backDiff u n), negHInvNorm_sq_eq_dstOne_sum hh (u n - u 0)]
  congr 1
  · congr 1
    · rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp_rw [negHInvNorm_sq_eq_dstOne_sum hh (u n - u _), dstOne_mode_coord_sub, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [dstOne_mode_coord_sub]; ring

/-- Scalar algebraic inequality $(a - a^3)(a - b) \le \frac{1}{2}(a - b)^2 -
\frac{1}{4}\bigl[(a^2 - 1)^2 - (b^2 - 1)^2\bigr]$. -/
theorem cahnHilliard_reaction_diff_le (a b : ℝ) :
    (a - a ^ 3) * (a - b) ≤
      (1 / 2 : ℝ) * (a - b) ^ 2 - (1 / 4 : ℝ) * ((a ^ 2 - 1) ^ 2 - (b ^ 2 - 1) ^ 2) := by
  have hsq : 0 ≤ (a - b) ^ 2 * ((a + b) ^ 2 + 2 * a ^ 2) := by positivity
  linarith [show (1 / 2 : ℝ) * (a - b) ^ 2 -
      (1 / 4 : ℝ) * ((a ^ 2 - 1) ^ 2 - (b ^ 2 - 1) ^ 2) - (a - a ^ 3) * (a - b) =
    (1 / 4 : ℝ) * ((a - b) ^ 2 * ((a + b) ^ 2 + 2 * a ^ 2)) by ring]

/-- Grid inner-product bound for $u^n - (u^n)^{\circ 3}$ against $\nabla_\tau u^n$ ($h \ge 0$). -/
theorem gridInner_cahnHilliard_reaction_backDiff_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    gridInner h (u n - hadamardPow (u n) 3) (backDiff u n) ≤
      (1 / 2 : ℝ) * (gridNorm h (backDiff u n)) ^ 2 -
        (1 / 4 : ℝ) * h * ∑ k : Fin (M - 1), ((interiorVecEquiv M (u n) k) ^ 2 - 1) ^ 2 +
        (1 / 4 : ℝ) * h * ∑ k : Fin (M - 1),
          ((interiorVecEquiv M (u (n - 1)) k) ^ 2 - 1) ^ 2 := by
  have hpt : ∑ k : Fin (M - 1), interiorVecEquiv M (u n - hadamardPow (u n) 3) k *
        interiorVecEquiv M (u n - u (n - 1)) k ≤
      ∑ k : Fin (M - 1), ((1 / 2 : ℝ) * (interiorVecEquiv M (u n - u (n - 1)) k) ^ 2 -
        (1 / 4 : ℝ) * (((interiorVecEquiv M (u n) k) ^ 2 - 1) ^ 2 -
          ((interiorVecEquiv M (u (n - 1)) k) ^ 2 - 1) ^ 2)) :=
    Finset.sum_le_sum fun k _ ↦ by
      simp only [map_sub, Pi.sub_apply, interiorVecEquiv_hadamardPow]
      exact cahnHilliard_reaction_diff_le _ _
  have hmul := mul_le_mul_of_nonneg_left hpt hh
  have hlhs : gridInner h (u n - hadamardPow (u n) 3) (backDiff u n) =
      h * ∑ k : Fin (M - 1), interiorVecEquiv M (u n - hadamardPow (u n) 3) k *
        interiorVecEquiv M (u n - u (n - 1)) k := by
    rw [gridInner_def, backDiff_apply, dotProduct]
  refine hlhs.symm ▸ hmul.trans_eq ?_
  rw [gridNorm_sq hh, gridInner_def, backDiff_apply, dotProduct]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]; ring

/-- Symmetric discrete gradient identity for $(\mathcal{H} u^n, \nabla_\tau u^n)$ on
$\mathring{\mathcal{U}}_h$. -/
theorem gridInner_compactLaplacianOp_backDiff {M : ℕ} (h : ℝ)
    (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    gridInner h (compactLaplacianOp M h (u n)) (backDiff u n) =
      (1 / 2 : ℝ) * compactGradNormSq h (u (n - 1)) - (1 / 2 : ℝ) * compactGradNormSq h (u n) -
        (1 / 2 : ℝ) * compactGradNormSq h (backDiff u n) := by
  have hneg (a b : ZeroBoundaryGridVec M) :
      gridInner h (-compactLaplacianOp M h a) b = -gridInner h (compactLaplacianOp M h a) b := by
    rw [gridInner_def, gridInner_def, map_neg, neg_dotProduct, mul_neg]
  have hcross : dotProduct (interiorVecEquiv M (compactLaplacianOp M h (u n)))
        (interiorVecEquiv M (u (n - 1))) =
      dotProduct (interiorVecEquiv M (compactLaplacianOp M h (u (n - 1))))
        (interiorVecEquiv M (u n)) := by
    have hs := compactLaplacianOp_symm h (u n) (u (n - 1)); rw [gridInner_symm h (u n)] at hs
    by_cases hh : h = 0
    · subst hh; simp only [interiorVecEquiv_compactLaplacianOp, Matrix.compactLaplacian1D_def,
        Matrix.compactNegLaplacian1D_zero, neg_zero, Matrix.zero_mulVec, zero_dotProduct]
    · exact mul_left_cancel₀ hh (by simpa only [gridInner_def] using hs)
  rw [compactGradNormSq_def, compactGradNormSq_def, compactGradNormSq_def, hneg, hneg, hneg,
    backDiff_apply, gridInner_def, gridInner_def, gridInner_def, gridInner_def]
  simp only [map_sub, dotProduct_sub, sub_dotProduct, hcross]; ring

/-- Generalized Young interpolation inequality on $\mathring{\mathcal{U}}_h$ for
$0 < \varepsilon$ and $0 < h$. -/
theorem gridNorm_sq_le_compactGrad_add_negHInv {M : ℕ} {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (w : ZeroBoundaryGridVec M) :
    (gridNorm h w) ^ 2 ≤
      ε ^ 2 * compactGradNormSq h w + (1 / (4 * ε ^ 2)) * (negHInvNorm h w) ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_left
    (Matrix.dotProduct_le_compactNegLaplacian1D_add_inv (M - 1) hh.ne' hε.ne'
      (interiorVecEquiv M w)) hh.le
  rw [gridNorm_sq hh.le, gridInner_def]
  have hgrad : compactGradNormSq h w = h * dotProduct (interiorVecEquiv M w)
      (Matrix.compactNegLaplacian1D (M - 1) h *ᵥ interiorVecEquiv M w) := by
    rw [compactGradNormSq_def, gridInner_symm, gridInner_def, map_neg,
      interiorVecEquiv_compactLaplacianOp, Matrix.compactLaplacian1D_def, Matrix.neg_mulVec,
      neg_neg]
  have hinv : (negHInvNorm h w) ^ 2 = h * dotProduct (interiorVecEquiv M w)
      ((Matrix.compactNegLaplacian1D (M - 1) h)⁻¹ *ᵥ interiorVecEquiv M w) := by
    rw [negHInvNorm_sq hh, negHInvInner_def, gridInner_def,
      interiorVecEquiv_negCompactLaplacianInvOp]
  rw [hgrad, hinv]; exact hmul.trans_eq (by ring)

private lemma dstWeight_nonneg {M : ℕ} {h : ℝ} (hh : 0 < h) (k : Fin (M - 1)) :
    0 ≤ h ^ 3 * Matrix.compactAvgEig (M - 1) k / Matrix.poissonTridiagEig (M - 1) k := by
  have hc := Matrix.compactAvgEig_pos (M - 1) k
  have hp := Matrix.poissonTridiagEig_pos (M - 1) k; positivity

/-- Nonnegativity $(\mathcal{G}[\nabla_\tau u^n], 1)_{-\mathcal{H}} \ge 0$ for $n \ge 1$,
$h > 0$, $\alpha \in (0, 1)$, and $\rho_k \ge 1$ ($2 \le k \le n$). -/
theorem discreteGradFunctionalGH_nonneg {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n)
    (hrat : ∀ k, 2 ≤ k → k ≤ n → 1 ≤ mesh.ratio k) (u : ℕ → ZeroBoundaryGridVec M) :
    0 ≤ discreteGradFunctionalGH mesh α h u n := by
  rw [discreteGradFunctionalGH_eq_dstOne_sum mesh hh u n]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (dstWeight_nonneg hh k) (discreteGradFunctionalG_nonneg mesh hα0 hα1 hn hrat _)

/-- DST-I spectral lifting of the discrete Caputo gradient inequality to $(-\mathcal{H})^{-1}$
for $\alpha \in (0, 1)$, $0 < h$, $n \ge 2$, and $\rho_k \ge 1$ ($2 \le k \le n$). -/
theorem negHInvInner_discreteCaputoL2_ge {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hh : 0 < h) {n : ℕ} (hn : 2 ≤ n)
    (hrat : ∀ k, 2 ≤ k → k ≤ n → 1 ≤ mesh.ratio k) (u : ℕ → ZeroBoundaryGridVec M) :
    negHInvInner h (discreteCaputoL2 mesh α u n) (backDiff u n) ≥
      discreteGradFunctionalGH mesh α h u n - discreteGradFunctionalGH mesh α h u (n - 1) +
        (stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α * (negHInvNorm h (backDiff u n)) ^ 2) /
          (2 * mesh.step n ^ α * Real.Gamma (3 - α)) := by
  let wt (k : Fin (M - 1)) : ℝ :=
    h ^ 3 * Matrix.compactAvgEig (M - 1) k / Matrix.poissonTridiagEig (M - 1) k
  let φ (k : Fin (M - 1)) (m : ℕ) : ℝ :=
    (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M (u m)) k
  have hcap (k : Fin (M - 1)) :
      (Matrix.dstOneMatrix (M - 1) *ᵥ interiorVecEquiv M (discreteCaputoL2 mesh α u n)) k =
        discreteCaputoL2 mesh α (φ k) n := by
    rw [discreteCaputoL2_def, discreteCaputoL2_real_apply, map_sum, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      backDiff_apply, dstOne_mode_coord_sub]; rfl
  have hlhs : negHInvInner h (discreteCaputoL2 mesh α u n) (backDiff u n) =
      ∑ k : Fin (M - 1), wt k * (discreteCaputoL2 mesh α (φ k) n * backDiff (φ k) n) := by
    rw [negHInvInner_eq_weighted_coord hh.ne']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcap k, backDiff_apply, backDiff_apply, dstOne_mode_coord_sub]
  have hrhs_norm : (stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α *
        (negHInvNorm h (backDiff u n)) ^ 2) / (2 * mesh.step n ^ α * Real.Gamma (3 - α)) =
      ∑ k : Fin (M - 1), wt k * ((stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α *
        (backDiff (φ k) n) ^ 2) / (2 * mesh.step n ^ α * Real.Gamma (3 - α))) := by
    rw [negHInvNorm_sq_eq_dstOne_sum hh (backDiff u n), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [wt, φ]; rw [backDiff_apply, backDiff_apply, dstOne_mode_coord_sub]; ring
  rw [hlhs, discreteGradFunctionalGH_eq_dstOne_sum mesh hh u n,
    discreteGradFunctionalGH_eq_dstOne_sum mesh hh u (n - 1), hrhs_norm,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hmul := mul_le_mul_of_nonneg_left
    (discrete_caputo_gradient_inequality mesh hα0 hα1 hn hrat (φ k)) (dstWeight_nonneg hh k)
  rw [mul_add, mul_sub] at hmul; exact hmul
end EnergyInequalities

/-! ### 3. Modified Compatible Energy Dissipation Law -/
section ModifiedEnergyDissipation
private theorem negHInvInner_smul_left {M : ℕ} (h c : ℝ) (a b : ZeroBoundaryGridVec M) :
    negHInvInner h (c • a) b = c * negHInvInner h a b := by
  rw [negHInvInner_def, negHInvInner_def, gridInner_def, gridInner_def, map_smul,
    smul_dotProduct, smul_eq_mul]; ring

private theorem tfch_negHInvInner_backDiff_eq {N M : ℕ} {T : ℝ} {mesh : TemporalMesh N T}
    {α κ ε h : ℝ} (hκ : 0 < κ) (hh : 0 < h) {uInit : ZeroBoundaryGridVec M}
    {u v : ℕ → ZeroBoundaryGridVec M}
    (hsol : IsTFCHSchemeSolution mesh α κ ε h uInit u v) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (1 / κ) * negHInvInner h (discreteCaputoL2 mesh α u n) (backDiff u n) =
      gridInner h (u n - hadamardPow (u n) 3) (backDiff u n) +
        ε ^ 2 * gridInner h (compactLaplacianOp M h (u n)) (backDiff u n) := by
  have hsub (a b c : ZeroBoundaryGridVec M) :
      negHInvInner h (a - b) c = negHInvInner h a c - negHInvInner h b c := by
    rw [negHInvInner_def, negHInvInner_def, negHInvInner_def, gridInner_def, gridInner_def,
      gridInner_def, map_sub, sub_dotProduct, mul_sub]
  have hgsub (a b c : ZeroBoundaryGridVec M) :
      gridInner h (a - b) c = gridInner h a c - gridInner h b c := by
    rw [gridInner_def, gridInner_def, gridInner_def, map_sub, sub_dotProduct, mul_sub]
  rw [tfch_eliminated_step hsol hn1 hnN, hsub, hsub, negHInvInner_smul_left,
    negHInvInner_smul_left, negHInvInner_smul_left, negHInvInner_compactLaplacianOp_left hh.ne',
    negHInvInner_compactLaplacianOp_left hh.ne', negHInvInner_compactLaplacianOp_left hh.ne',
    hgsub]
  field_simp [hκ.ne']; ring

private theorem reaction_plus_laplacian_backDiff_le {M : ℕ} {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h)
    (u : ℕ → ZeroBoundaryGridVec M) (n : ℕ) :
    gridInner h (u n - hadamardPow (u n) 3) (backDiff u n) +
        ε ^ 2 * gridInner h (compactLaplacianOp M h (u n)) (backDiff u n) ≤
      discreteFreeEnergy ε h (u (n - 1)) - discreteFreeEnergy ε h (u n) +
        (1 / (8 * ε ^ 2)) * (negHInvNorm h (backDiff u n)) ^ 2 := by
  have hr := gridInner_cahnHilliard_reaction_backDiff_le hh.le u n
  have hl : ε ^ 2 * gridInner h (compactLaplacianOp M h (u n)) (backDiff u n) =
      (ε ^ 2 / 2) * compactGradNormSq h (u (n - 1)) - (ε ^ 2 / 2) * compactGradNormSq h (u n) -
        (1 / 2 : ℝ) * (ε ^ 2 * compactGradNormSq h (backDiff u n)) := by
    rw [gridInner_compactLaplacianOp_backDiff]; ring
  have hy := mul_le_mul_of_nonneg_left
    (gridNorm_sq_le_compactGrad_add_negHInv hε hh (backDiff u n)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h8 : (1 / 2 : ℝ) * ((1 / (4 * ε ^ 2)) * (negHInvNorm h (backDiff u n)) ^ 2) =
      (1 / (8 * ε ^ 2)) * (negHInvNorm h (backDiff u n)) ^ 2 := by ring
  rw [mul_add, show (1 / 2 : ℝ) * (ε ^ 2 * compactGradNormSq h (backDiff u n)) =
    (1 / 2 : ℝ) * ε ^ 2 * compactGradNormSq h (backDiff u n) by ring, h8] at hy
  rw [discreteFreeEnergy_def, discreteFreeEnergy_def]; linarith

private lemma inv_eight_sq_le_of_rpow_le {ε q d τ α : ℝ} (hε : 0 < ε) (hq : 0 < q)
    (hd : 0 < d) (hτ : 0 < τ) (hα : 0 < α) (h : τ ≤ ((4 * ε ^ 2 * q) / d) ^ (1 / α)) :
    1 / (8 * ε ^ 2) ≤ q / (2 * d * τ ^ α) := by
  set B := (4 * ε ^ 2 * q) / d
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : τ ^ α ≤ B := (Real.rpow_le_rpow hτ.le h hα.le).trans_eq
    (by rw [← Real.rpow_mul hB.le, one_div_mul_cancel hα.ne', Real.rpow_one])
  have hτα : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (2 * d * τ ^ α) = 2 * d * τ ^ α := by ring
    _ ≤ 2 * d * B := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = q * (8 * ε ^ 2) := by dsimp [B]; field_simp [hd.ne']; ring

/-- Modified compatible discrete energy dissipation law: for $1 \le \rho_k \le \rho^*(\alpha)$
($2 \le k \le N + 1$) and $\tau_n \le \bigl(\frac{4\varepsilon^2 q(\rho_n, \rho_{n+1}, \alpha)}
{\kappa \Gamma(3-\alpha)}\bigr)^{1/\alpha}$ ($2 \le n \le N$), $E^n \le \mathcal{E}^n$,
$0 \le \mathcal{E}^n$ ($1 \le n \le N$), and $\mathcal{E}^n \le \mathcal{E}^{n-1}$
($2 \le n \le N$). -/
theorem modified_energy_dissipation {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hh : 0 < h)
    (hrat : ∀ k, 2 ≤ k → k ≤ N + 1 → 1 ≤ mesh.ratio k ∧ mesh.ratio k ≤ stepRatioStar α)
    (hstep : ∀ n, 2 ≤ n → n ≤ N →
      mesh.step n ≤ ((4 * ε ^ 2 * stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α) /
        (κ * Real.Gamma (3 - α))) ^ (1 / α))
    {uInit : ZeroBoundaryGridVec M} {u v : ℕ → ZeroBoundaryGridVec M}
    (hsol : IsTFCHSchemeSolution mesh α κ ε h uInit u v) :
    (∀ n, 1 ≤ n → n ≤ N →
      discreteFreeEnergy ε h (u n) ≤ modifiedDiscreteEnergy mesh α κ ε h u n ∧
        0 ≤ modifiedDiscreteEnergy mesh α κ ε h u n) ∧
      ∀ n, 2 ≤ n → n ≤ N →
        modifiedDiscreteEnergy mesh α κ ε h u n ≤
          modifiedDiscreteEnergy mesh α κ ε h u (n - 1) := by
  refine ⟨fun n hn1 _ ↦ ?_, fun n hn2 hnN ↦ ?_⟩
  · have hGH := discreteGradFunctionalGH_nonneg mesh hα0 hα1 hh hn1
      (fun k hk2 _ ↦ (hrat k hk2 (by omega)).1) u
    have hE_nn : 0 ≤ discreteFreeEnergy ε h (u n) := by
      rw [discreteFreeEnergy_def]; have hgrad := compactGradNormSq_nonneg hh.le (u n)
      have hpot : 0 ≤ ∑ k : Fin (M - 1), ((interiorVecEquiv M (u n) k) ^ 2 - 1) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have hinv_GH : 0 ≤ (1 / κ) * discreteGradFunctionalGH mesh α h u n := by positivity
    rw [modifiedDiscreteEnergy_def]; exact ⟨by linarith, by linarith⟩
  · have hid := tfch_negHInvInner_backDiff_eq hκ hh hsol (by omega) hnN
    have hlhs := mul_le_mul_of_nonneg_left (negHInvInner_discreteCaputoL2_ge mesh hα0 hα1 hh hn2
      (fun k hk2 _ ↦ (hrat k hk2 (by omega)).1) u) (by positivity : 0 ≤ 1 / κ)
    rw [mul_add, mul_sub] at hlhs
    have hrhs := reaction_plus_laplacian_backDiff_le hε hh u n
    have hq_pos := stepRatioQ_pos_of_le hα0 hα1 (hrat n hn2 (by omega)).1
      (hrat n hn2 (by omega)).2 (hrat (n + 1) (by omega) (by omega)).1
      (hrat (n + 1) (by omega) (by omega)).2
    have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hcoef := inv_eight_sq_le_of_rpow_le hε hq_pos (mul_pos hκ hΓ3)
      (mesh.step_pos (by omega)) hα0 (hstep n hn2 hnN)
    have hdrop : (1 / (8 * ε ^ 2)) * (negHInvNorm h (backDiff u n)) ^ 2 ≤
        (1 / κ) * ((stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α *
          (negHInvNorm h (backDiff u n)) ^ 2) / (2 * mesh.step n ^ α * Real.Gamma (3 - α))) := by
      rw [show (1 / κ) * ((stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α *
            (negHInvNorm h (backDiff u n)) ^ 2) / (2 * mesh.step n ^ α * Real.Gamma (3 - α))) =
          (stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α /
            (2 * (κ * Real.Gamma (3 - α)) * mesh.step n ^ α)) *
            (negHInvNorm h (backDiff u n)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    rw [modifiedDiscreteEnergy_def, modifiedDiscreteEnergy_def]; linarith

/-- Joint unique solvability and modified discrete energy dissipation for the fully discrete TFCH
scheme under the solvability, step-ratio, and dissipation time-step restrictions. -/
theorem tfch_unique_solvability_and_energy_dissipation {N M : ℕ} {T : ℝ}
    (mesh : TemporalMesh N T) {α κ ε h : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ)
    (hε : 0 < ε) (hh : 0 < h)
    (hstep_solv : ∀ n, 1 ≤ n → n ≤ N →
      mesh.maxStep ≤ (((2 - α + 2 * mesh.ratio n) * h ^ 2) /
        (12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α))) ^ (1 / α))
    (hrat : ∀ k, 2 ≤ k → k ≤ N + 1 → 1 ≤ mesh.ratio k ∧ mesh.ratio k ≤ stepRatioStar α)
    (hstep_diss : ∀ n, 2 ≤ n → n ≤ N →
      mesh.step n ≤ ((4 * ε ^ 2 * stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α) /
        (κ * Real.Gamma (3 - α))) ^ (1 / α))
    (uInit : ZeroBoundaryGridVec M) :
    (∃! uv : (ℕ → ZeroBoundaryGridVec M) × (ℕ → ZeroBoundaryGridVec M),
      IsTFCHSchemeSolution mesh α κ ε h uInit uv.1 uv.2 ∧ uv.2 0 = 0 ∧
        ∀ n, N < n → uv.1 n = 0 ∧ uv.2 n = 0) ∧
      ∀ u v : ℕ → ZeroBoundaryGridVec M, IsTFCHSchemeSolution mesh α κ ε h uInit u v →
        (∀ n, 1 ≤ n → n ≤ N →
          discreteFreeEnergy ε h (u n) ≤ modifiedDiscreteEnergy mesh α κ ε h u n ∧
            0 ≤ modifiedDiscreteEnergy mesh α κ ε h u n) ∧
          ∀ n, 2 ≤ n → n ≤ N →
            modifiedDiscreteEnergy mesh α κ ε h u n ≤
              modifiedDiscreteEnergy mesh α κ ε h u (n - 1) :=
  ⟨existsUnique_tfch_scheme_solution (ε := ε) mesh hα0 hα1 hκ hh hstep_solv uInit,
    fun _ _ hsol ↦ modified_energy_dissipation mesh hα0 hα1 hκ hε hh hrat hstep_diss hsol⟩
end ModifiedEnergyDissipation

/-! ### 4. First-Step Free-Energy Decay and $\alpha \to 1^-$ Asymptotics -/
section RemarkTwo
/-- First-step free-energy decay $E^1 \le E^0$ under $0 < \alpha < 1$,
$\kappa, \varepsilon, h > 0$, and
$\tau_1 \le (\frac{8\varepsilon^2}{\kappa \Gamma(2-\alpha)})^{1/\alpha}$. -/
theorem first_step_free_energy_decay {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T) {α κ ε h : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hε : 0 < ε) (hh : 0 < h)
    (hstep1 : mesh.step 1 ≤ ((8 * ε ^ 2) / (κ * Real.Gamma (2 - α))) ^ (1 / α))
    {uInit : ZeroBoundaryGridVec M} {u v : ℕ → ZeroBoundaryGridVec M}
    (hsol : IsTFCHSchemeSolution mesh α κ ε h uInit u v) :
    discreteFreeEnergy ε h (u 1) ≤ discreteFreeEnergy ε h (u 0) := by
  have hinner := tfch_negHInvInner_backDiff_eq hκ hh hsol le_rfl mesh.pos_N
  rw [discreteCaputoL2_one_apply, negHInvInner_smul_left, ← negHInvNorm_sq hh,
    (kernelC_and_D_zero_eq mesh hα1 le_rfl).1] at hinner
  have hrhs := reaction_plus_laplacian_backDiff_le hε hh u 1; simp only [Nat.sub_self] at hrhs
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hcoef := inv_eight_sq_le_of_rpow_le hε two_pos (mul_pos hκ hΓ2) (mesh.step_pos le_rfl) hα0
    (by simpa [show 4 * ε ^ 2 * 2 = 8 * ε ^ 2 by ring] using hstep1)
  have hdrop : (1 / (8 * ε ^ 2)) * (negHInvNorm h (backDiff u 1)) ^ 2 ≤
      (1 / κ) * (1 / (mesh.step 1 ^ α * Real.Gamma (2 - α)) *
        (negHInvNorm h (backDiff u 1)) ^ 2) := by
    rw [show (1 / κ) * (1 / (mesh.step 1 ^ α * Real.Gamma (2 - α)) *
          (negHInvNorm h (backDiff u 1)) ^ 2) =
        (2 / (2 * (κ * Real.Gamma (2 - α)) * mesh.step 1 ^ α)) *
          (negHInvNorm h (backDiff u 1)) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  linarith

private lemma tendsto_rpow_one_left {c p₀ : ℝ} (hc : 0 < c) {p : ℝ → ℝ}
    (hp : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 p₀)) :
    Tendsto (fun α ↦ c ^ p α) (𝓝[<] (1 : ℝ)) (𝓝 (c ^ p₀)) := by
  simp_rw [Real.rpow_def_of_pos hc]
  exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hp)

private lemma tendsto_rpow_sub_one_left {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun α ↦ c ^ (d - α)) (𝓝[<] (1 : ℝ)) (𝓝 (c ^ (d - 1))) :=
  tendsto_rpow_one_left hc (tendsto_const_nhds.sub (continuousAt_id.tendsto.mono_left
    nhdsWithin_le_nhds))

private lemma tendsto_gamma_sub_one_left {c : ℝ} (hc : ∀ m : ℕ, c - 1 ≠ -(m : ℝ)) :
    Tendsto (fun α ↦ Real.Gamma (c - α)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.Gamma (c - 1))) :=
  ((Real.differentiableAt_Gamma hc).continuousAt.comp
    (by fun_prop : ContinuousAt (fun α : ℝ ↦ c - α) 1)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_gamma_two_sub : Tendsto (fun α ↦ Real.Gamma (2 - α)) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
  (tendsto_gamma_sub_one_left fun m ↦ by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).trans_eq
    (by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one])

private lemma tendsto_gamma_three_sub :
    Tendsto (fun α ↦ Real.Gamma (3 - α)) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
  (tendsto_gamma_sub_one_left fun m ↦ by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).trans_eq
    (by rw [show (3 : ℝ) - 1 = ((1 : ℕ) + 1 : ℝ) by norm_num, Real.Gamma_nat_eq_factorial 1]
        norm_num)

private lemma tendsto_splittingTheta_one_left :
    Tendsto splittingTheta (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have h2m : Tendsto (fun α : ℝ ↦ 2 - α) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).sub hid).trans_eq (by norm_num)
  have hpow : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using tendsto_rpow_sub_one_left (by norm_num : (0 : ℝ) < 2) 1
  have hnum : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    convert ((hpow.mul (hid.pow 2)).add hid).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (hid.pow 2)) using 2; norm_num
  have hrb : 2 * (1 : ℝ) * (1 + rhoBar) ≠ 0 := by rw [rhoBar_def]; norm_num
  rw [show splittingTheta = _ from funext splittingTheta_def]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div h2m one_ne_zero).add
    (hnum.div (((tendsto_const_nhds (x := (2 : ℝ))).mul h2m).mul tendsto_const_nhds) hrb)

private lemma tendsto_kernelC_one_left {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Tendsto (fun α ↦ kernelC mesh α n (n - k)) (𝓝[<] (1 : ℝ))
      (𝓝 (if k = n then 1 / mesh.step n else 0)) := by
  simp_rw [kernelC_sub_apply mesh _ hk1 hkn]
  have hpa := tendsto_rpow_sub_one_left (sub_pos.mpr (mesh.strictMono_t (by omega) :
    mesh.t (k - 1) < mesh.t n)) 1
  have hden : Tendsto (fun α ↦ mesh.step k * Real.Gamma (2 - α))
      (𝓝[<] (1 : ℝ)) (𝓝 (mesh.step k)) := by
    simpa using (tendsto_const_nhds (x := mesh.step k)).mul tendsto_gamma_two_sub
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp only [↓reduceIte, sub_self]
    have hz : Tendsto (fun α ↦ (0 : ℝ) ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
      (tendsto_const_nhds (x := (0 : ℝ))).congr' (Filter.eventually_iff_exists_mem.mpr
        ⟨Iio 1, self_mem_nhdsWithin, fun α hα ↦
          (Real.zero_rpow (by linarith [mem_Iio.mp hα] : 1 - α ≠ 0)).symm⟩)
    have hsub : Tendsto (fun α ↦ (mesh.t k - mesh.t (k - 1)) ^ (1 - α) - (0 : ℝ) ^ (1 - α))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by simpa using hpa.sub hz
    exact hsub.div hden (mesh.step_ne_zero hk1)
  · simp only [show k ≠ n by omega, ↓reduceIte]
    have hpb := tendsto_rpow_sub_one_left (sub_pos.mpr (mesh.strictMono_t hlt)) 1
    have hsub : Tendsto (fun α ↦ (mesh.t n - mesh.t (k - 1)) ^ (1 - α) -
        (mesh.t n - mesh.t k) ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by simpa using hpa.sub hpb
    simpa [Pi.div_def, zero_div] using hsub.div hden (mesh.step_ne_zero hk1)

private lemma tendsto_kernelD_one_left {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {n k : ℕ} (hk1 : 1 ≤ k) (hlt : k < n) :
    Tendsto (fun α ↦ kernelD mesh α n (n - k)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  simp_rw [kernelD_sub_apply mesh _ hk1 hlt.le]
  have ha : 0 < mesh.t n - mesh.t (k - 1) := sub_pos.mpr (mesh.strictMono_t (by omega))
  have hb : 0 < mesh.t n - mesh.t k := sub_pos.mpr (mesh.strictMono_t hlt)
  have ha_eq : (mesh.t n - mesh.t (k - 1)) ^ (2 - (1 : ℝ)) -
      (mesh.t n - mesh.t k) ^ (2 - (1 : ℝ)) = mesh.step k := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      mesh.step_of_one_le hk1]; ring
  have hden2 : Tendsto (fun α ↦ mesh.step k ^ 2 * Real.Gamma (3 - α))
      (𝓝[<] (1 : ℝ)) (𝓝 (mesh.step k ^ 2)) := by
    simpa using (tendsto_const_nhds (x := mesh.step k ^ 2)).mul tendsto_gamma_three_sub
  have hden1 : Tendsto (fun α ↦ mesh.step k * Real.Gamma (2 - α))
      (𝓝[<] (1 : ℝ)) (𝓝 (mesh.step k)) := by
    simpa using (tendsto_const_nhds (x := mesh.step k)).mul tendsto_gamma_two_sub
  have hs := mesh.step_ne_zero hk1
  have h1 : Tendsto (fun α ↦ 2 * ((mesh.t n - mesh.t (k - 1)) ^ (2 - α) -
      (mesh.t n - mesh.t k) ^ (2 - α))) (𝓝[<] (1 : ℝ)) (𝓝 (2 * mesh.step k)) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_rpow_sub_one_left ha 2).sub (tendsto_rpow_sub_one_left hb 2))).trans_eq
        (by rw [ha_eq])
  have h2 : Tendsto (fun α ↦ (mesh.t n - mesh.t (k - 1)) ^ (1 - α) +
      (mesh.t n - mesh.t k) ^ (1 - α)) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
    simpa [one_add_one_eq_two] using
      (tendsto_rpow_sub_one_left ha 1).add (tendsto_rpow_sub_one_left hb 1)
  have hlim : 2 * mesh.step k / mesh.step k ^ 2 - 2 / mesh.step k = 0 := by field_simp [hs]; ring
  simpa [hlim] using (h1.div hden2 (pow_ne_zero 2 hs)).sub (h2.div hden1 hs)

/-- Vanishing of $J_{n-k}^{(n)} \to 0$ as $\alpha \to 1^-$ for any fixed mesh, $n \ge 1$, and
$1 \le k \le n$. -/
theorem tendsto_auxKernelJ_one_left {N : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Tendsto (fun α ↦ auxKernelJ mesh α n (n - k)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1θ : Tendsto (fun α ↦ 1 - splittingTheta α) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_splittingTheta_one_left
  have hct : Tendsto (fun α ↦ kernelCTilde mesh α n (n - k)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simp_rw [kernelCTilde_def]
    simp only [show n - k < n by omega, ↓reduceIte, show n - (n - k) = k by omega]
    split_ifs with hn1 hk_eq1 hk_eqn
    · subst hn1; obtain rfl : k = 1 := by omega
      simpa using h1θ.mul (by simpa using tendsto_kernelC_one_left mesh le_rfl le_rfl)
    · have hc0 : Tendsto (fun α ↦ kernelC mesh α n (n - 1)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [show (1 : ℕ) ≠ n by omega] using tendsto_kernelC_one_left mesh (n := n) le_rfl hn
      simpa using hc0.sub ((tendsto_kernelD_one_left mesh (n := n) le_rfl
        (by omega)).div_const (1 + mesh.ratio 2))
    · subst hk_eqn
      have hc := tendsto_kernelC_one_left mesh (n := k) hk1 le_rfl
      have hd := tendsto_kernelD_one_left mesh (n := k) (k := k - 1) (by omega) (by omega)
      rw [Nat.sub_self] at hc; rw [show k - (k - 1) = 1 by omega] at hd
      simpa using (h1θ.mul hc).add (hd.div_const (mesh.ratio k * (1 + mesh.ratio k)))
    · have hc0 : Tendsto (fun α ↦ kernelC mesh α n (n - k)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa [hk_eqn] using tendsto_kernelC_one_left mesh (n := n) hk1 hkn
      have hd1 := tendsto_kernelD_one_left mesh (n := n) (k := k - 1) (by omega) (by omega)
      have hd2 := tendsto_kernelD_one_left mesh (n := n) hk1 (by omega)
      rw [show n - (k - 1) = n - k + 1 by omega] at hd1
      simpa using (hc0.add (hd1.div_const (mesh.ratio k * (1 + mesh.ratio k)))).sub
        (hd2.div_const (1 + mesh.ratio (k + 1)))
  by_cases hkn_eq : k = n
  · subst hkn_eq; simp only [Nat.sub_self, auxKernelJ_zero]
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hct
  · simp_rw [auxKernelJ_of_pos mesh _ n (by omega : 0 < n - k)]; exact hct

/-- Exact fixed-mesh $\alpha \to 1^-$ limit of $\mathcal{E}^n$ for $n \ge 1$. -/
theorem tendsto_modifiedDiscreteEnergy_one_left {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    (κ ε h : ℝ) (u : ℕ → ZeroBoundaryGridVec M) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun α ↦ modifiedDiscreteEnergy mesh α κ ε h u n) (𝓝[<] (1 : ℝ))
      (𝓝 (discreteFreeEnergy ε h (u n) +
        (mesh.ratio (n + 1) ^ (3 / 2 : ℝ) /
          (2 * κ * (1 + mesh.ratio (n + 1)) * mesh.step n)) *
          (negHInvNorm h (backDiff u n)) ^ 2)) := by
  simp_rw [modifiedDiscreteEnergy_def, discreteGradFunctionalGH_def]
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun α : ℝ ↦ 2 - α / 2) (𝓝[<] (1 : ℝ)) (𝓝 (3 / 2 : ℝ)) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).sub (hid.div_const 2)).trans_eq (by norm_num)
  have hr_pow := tendsto_rpow_one_left (mesh.ratio_pos (by omega : 2 ≤ n + 1)) hp
  have hτ_pow : Tendsto (fun α : ℝ ↦ mesh.step n ^ α) (𝓝[<] (1 : ℝ)) (𝓝 (mesh.step n)) := by
    simpa [Real.rpow_one] using tendsto_rpow_one_left (mesh.step_pos hn) hid
  have hlead_num : Tendsto (fun α : ℝ ↦
      α * mesh.ratio (n + 1) ^ (2 - α / 2) * (negHInvNorm h (backDiff u n)) ^ 2)
      (𝓝[<] (1 : ℝ))
      (𝓝 (mesh.ratio (n + 1) ^ (3 / 2 : ℝ) * (negHInvNorm h (backDiff u n)) ^ 2)) := by
    simpa using (hid.mul hr_pow).mul tendsto_const_nhds
  have hlead_den : Tendsto (fun α : ℝ ↦
      2 * (1 + mesh.ratio (n + 1)) * mesh.step n ^ α * Real.Gamma (3 - α))
      (𝓝[<] (1 : ℝ)) (𝓝 (2 * (1 + mesh.ratio (n + 1)) * mesh.step n)) := by
    simpa using ((tendsto_const_nhds (x := 2 * (1 + mesh.ratio (n + 1)))).mul hτ_pow).mul
      tendsto_gamma_three_sub
  have hden_ne : 2 * (1 + mesh.ratio (n + 1)) * mesh.step n ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (mesh.one_add_ratio_pos (n + 1)).ne') (mesh.step_ne_zero hn)
  have hmid : Tendsto (fun α : ℝ ↦ (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n - 1),
      (auxKernelJ mesh α n (n - j - 1) - auxKernelJ mesh α n (n - j)) *
        (negHInvNorm h (u n - u j)) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hsum_zero : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j ∧ j ≤ n - 1) →
        Tendsto (fun α : ℝ ↦ ∑ j ∈ s,
          (auxKernelJ mesh α n (n - j - 1) - auxKernelJ mesh α n (n - j)) *
            (negHInvNorm h (u n - u j)) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      intro s; classical
      refine Finset.induction_on s (by simp) fun j s hjs ih hs ↦ ?_
      obtain ⟨hj1, hj_le⟩ := hs j (Finset.mem_insert_self j s)
      have hj_term : Tendsto (fun α : ℝ ↦
          (auxKernelJ mesh α n (n - j - 1) - auxKernelJ mesh α n (n - j)) *
            (negHInvNorm h (u n - u j)) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have ht1 := tendsto_auxKernelJ_one_left mesh hn (k := j + 1) (by omega) (by omega)
        have ht2 := tendsto_auxKernelJ_one_left mesh hn (k := j) hj1 (by omega)
        rw [show n - (j + 1) = n - j - 1 by omega] at ht1
        simpa using (ht1.sub ht2).mul tendsto_const_nhds
      have hadd := hj_term.add (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
      simpa [Finset.sum_insert hjs] using hadd
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (hsum_zero (Finset.Icc 1 (n - 1)) fun j hj ↦ Finset.mem_Icc.mp hj)
  have htail : Tendsto (fun α : ℝ ↦ (1 / 2 : ℝ) * auxKernelJ mesh α n (n - 1) *
      (negHInvNorm h (u n - u 0)) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_auxKernelJ_one_left mesh hn (k := 1) le_rfl hn)).mul tendsto_const_nhds
  exact tendsto_const_nhds.add (by
    simpa [add_zero, div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_const_nhds (x := 1 / κ)).mul
        (((hlead_num.div hlead_den hden_ne).add hmid).add htail))

/-- Characterization of the residual BDF2-type stabilization term: vanishing when
$\nabla_\tau u^n = 0$, strict positivity when $\nabla_\tau u^n \ne 0$, and $\mathcal{O}(\tau_n)$
decay under $\|\nabla_\tau u^n\|_{-\mathcal{H}} \le C \tau_n$. -/
theorem bdf2_energy_correction_le_of_lipschitz {N M : ℕ} {T : ℝ} (mesh : TemporalMesh N T)
    {κ ε h C : ℝ} (hκ : 0 < κ) (hh : 0 < h) (u : ℕ → ZeroBoundaryGridVec M) {n : ℕ}
    (hn : 1 ≤ n) :
    let corr : ℝ := (mesh.ratio (n + 1) ^ (3 / 2 : ℝ) /
      (2 * κ * (1 + mesh.ratio (n + 1)) * mesh.step n)) * (negHInvNorm h (backDiff u n)) ^ 2
    (backDiff u n = 0 →
      discreteFreeEnergy ε h (u n) + corr = discreteFreeEnergy ε h (u n)) ∧
    (backDiff u n ≠ 0 → 0 < corr) ∧
    (negHInvNorm h (backDiff u n) ≤ C * mesh.step n →
      corr ≤ (C ^ 2 * mesh.ratio (n + 1) ^ (3 / 2 : ℝ) /
        (2 * κ * (1 + mesh.ratio (n + 1)))) * mesh.step n) := by
  intro corr
  have hr_pos : 0 < mesh.ratio (n + 1) := mesh.ratio_pos (by omega)
  have h1r_pos : 0 < 1 + mesh.ratio (n + 1) := mesh.one_add_ratio_pos (n + 1)
  have hτ_pos : 0 < mesh.step n := mesh.step_pos hn
  have hcoef_pos : 0 < mesh.ratio (n + 1) ^ (3 / 2 : ℝ) /
      (2 * κ * (1 + mesh.ratio (n + 1)) * mesh.step n) := by positivity
  refine ⟨fun hz ↦ ?_, fun hne ↦ ?_, fun hlip ↦ ?_⟩
  · have hnorm0 : negHInvNorm h (backDiff u n) = 0 := by
      rw [hz, negHInvNorm_def, negHInvInner_def, gridInner_def]; simp
    change discreteFreeEnergy ε h (u n) + (_ * (negHInvNorm h (backDiff u n)) ^ 2) = _
    rw [hnorm0]; ring
  · have hpd := (Matrix.posDef_compactNegLaplacian1D_inv (M - 1) hh.ne').dotProduct_mulVec_pos
      (fun h0 ↦ hne ((interiorVecEquiv M).map_eq_zero_iff.mp h0))
    rw [star_trivial] at hpd
    have hnorm_pos : 0 < (negHInvNorm h (backDiff u n)) ^ 2 := by
      rw [negHInvNorm_sq hh, negHInvInner_def, gridInner_def,
        interiorVecEquiv_negCompactLaplacianInvOp]; exact mul_pos hh hpd
    exact mul_pos hcoef_pos hnorm_pos
  · have hnorm_nn : 0 ≤ negHInvNorm h (backDiff u n) := by
      rw [negHInvNorm_def]; exact Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnorm_nn hlip 2) hcoef_pos.le).trans_eq ?_
    field_simp [hκ.ne', h1r_pos.ne', hτ_pos.ne']
end RemarkTwo

/-! ### 5. Section 5 Examples 5.2--5.4 Joint Instantiation -/
section Examples52To54
private lemma example52Init_node_one_pos {M : ℕ} (hM : 2 ≤ M) :
    0 < example52Init (spatialNode 0 1 M ⟨1, by omega⟩) := by
  rw [example52Init_apply, spatialNode_def, spatialStep_def]
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hx_lt : 0 + ((1 : ℕ) : ℝ) * ((1 - 0) / (M : ℝ)) < 1 := by
    simp only [Nat.cast_one, one_mul, zero_add, sub_zero]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_pos (pow_pos (by positivity) 4) (pow_pos (sub_pos.mpr hx_lt) 4)

/-- Joint intended-domain non-vacuity instantiation on the cubic temporal mesh for every
$\alpha \in (0, 1)$ and $M \ge 2$ (including $M = 60$) with $\kappa = 1 / 100$,
$\varepsilon = 1 / 10$, $T = 1$, and $u_0(x) = x^4 (1 - x)^4$. -/
theorem example_5_2_3_4_joint_instantiation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {M : ℕ} (hM : 2 ≤ M) :
    let κ : ℝ := 1 / 100
    let ε : ℝ := 1 / 10
    let h : ℝ := spatialStep 0 1 M
    let uInit : ZeroBoundaryGridVec M := sampleZeroBoundaryGrid 0 1 M example52Init
    uInit ≠ 0 ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (hN : 0 < N),
      let mesh := cubicTemporalMesh hN zero_lt_one
      (∀ n, 1 ≤ n → n ≤ N → mesh.maxStep ≤
        (((2 - α + 2 * mesh.ratio n) * h ^ 2) /
          (12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α))) ^ (1 / α)) ∧
      (∀ k, 2 ≤ k → k ≤ N + 1 → 1 ≤ mesh.ratio k ∧ mesh.ratio k ≤ stepRatioStar α) ∧
      (∀ n, 2 ≤ n → n ≤ N → mesh.step n ≤
        ((4 * ε ^ 2 * stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α) /
          (κ * Real.Gamma (3 - α))) ^ (1 / α)) ∧
      mesh.step 1 ≤ ((8 * ε ^ 2) / (κ * Real.Gamma (2 - α))) ^ (1 / α) ∧
      (∃! uv : (ℕ → ZeroBoundaryGridVec M) × (ℕ → ZeroBoundaryGridVec M),
        IsTFCHSchemeSolution mesh α κ ε h uInit uv.1 uv.2 ∧ uv.2 0 = 0 ∧
          ∀ n, N < n → uv.1 n = 0 ∧ uv.2 n = 0) ∧
      ∀ u v : ℕ → ZeroBoundaryGridVec M, IsTFCHSchemeSolution mesh α κ ε h uInit u v →
        discreteFreeEnergy ε h (u 1) ≤ discreteFreeEnergy ε h (u 0) ∧
        (∀ n, 1 ≤ n → n ≤ N →
          discreteFreeEnergy ε h (u n) ≤ modifiedDiscreteEnergy mesh α κ ε h u n ∧
            0 ≤ modifiedDiscreteEnergy mesh α κ ε h u n) ∧
        (∀ n, 2 ≤ n → n ≤ N →
          modifiedDiscreteEnergy mesh α κ ε h u n ≤
            modifiedDiscreteEnergy mesh α κ ε h u (n - 1)) := by
  intro κ ε h uInit
  have hh_pos : 0 < h := spatialStep_pos zero_lt_one (by omega)
  have hκ_pos : 0 < κ := by norm_num [κ]
  have hε_pos : 0 < ε := by norm_num [ε]
  have hu_ne : uInit ≠ 0 := fun hz ↦ by
    have hk : interiorVecEquiv M uInit ⟨0, by omega⟩ = 0 := by simp [hz]
    rw [interiorVecEquiv_sampleZeroBoundaryGrid] at hk; linarith [example52Init_node_one_pos hM]
  have h2α_pos : 0 < 2 - α := by linarith
  have hΓ2_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3_pos : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  let r₀ : ℝ := (5 / 3 : ℝ) ^ 3
  have hr₀_ge : 1 ≤ r₀ := by norm_num [r₀]
  have hr₀_lt : r₀ < stepRatioStar α := by
    have hrb := cubicTemporalMesh_ratio_bounds (T := 1) Nat.one_pos zero_lt_one (k := 2) le_rfl
      hα0 hα1
    exact hrb.2.2.1.trans hrb.2.2.2
  have hq0_pos : 0 < stepRatioQ r₀ r₀ α :=
    stepRatioQ_pos_of_le hα0 hα1 hr₀_ge hr₀_lt.le hr₀_ge hr₀_lt.le
  let B_solv : ℝ := (((2 - α) * h ^ 2) / (12 * κ * (1 + r₀) * Real.Gamma (3 - α))) ^ (1 / α)
  let B_diss : ℝ := ((4 * ε ^ 2 * stepRatioQ r₀ r₀ α) / (κ * Real.Gamma (3 - α))) ^ (1 / α)
  let B_rem2 : ℝ := ((8 * ε ^ 2) / (κ * Real.Gamma (2 - α))) ^ (1 / α)
  let B_min : ℝ := min B_solv (min B_diss B_rem2)
  have hB_min_pos : 0 < B_min := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (max 1 (4 / B_min))
  have hN₀_pos : 0 < N₀ := by
    exact_mod_cast lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hN₀_gt
  refine ⟨hu_ne, N₀, hN₀_pos, fun N hNN₀ hN ↦ ?_⟩; intro mesh
  have hN_gt : 4 / B_min < (N : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₀_gt) (by exact_mod_cast hNN₀)
  have hmax_lt : mesh.maxStep < B_min := by
    refine (cubicTemporalMesh_maxStep_bounds hN zero_lt_one).2.trans ?_
    rw [div_lt_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)]
    linarith [(div_lt_iff₀ hB_min_pos).mp hN_gt]
  have hrat_mesh : ∀ k, 2 ≤ k → k ≤ N + 1 → 1 ≤ mesh.ratio k ∧ mesh.ratio k ≤ stepRatioStar α :=
    fun k hk _ ↦ by
      have hb := cubicTemporalMesh_ratio_bounds hN zero_lt_one hk hα0 hα1
      exact ⟨hb.1.le, hb.2.1.trans (hb.2.2.1.trans hb.2.2.2).le⟩
  have hrat_r₀ : ∀ k, 2 ≤ k → mesh.ratio k ≤ r₀ := fun k hk ↦
    (cubicTemporalMesh_ratio_bounds hN zero_lt_one hk hα0 hα1).2.1
  have hsolv_cond : ∀ n, 1 ≤ n → n ≤ N → mesh.maxStep ≤
      (((2 - α + 2 * mesh.ratio n) * h ^ 2) /
        (12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α))) ^ (1 / α) := fun n hn1 _ ↦ by
    have hrat_b : 0 ≤ mesh.ratio n ∧ mesh.ratio n ≤ r₀ := by
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · rw [mesh.ratio_one]; exact ⟨le_rfl, by dsimp [r₀]; norm_num⟩
      · exact ⟨(mesh.ratio_pos hn2).le, hrat_r₀ n hn2⟩
    refine hmax_lt.le.trans ((min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) ?_
      (one_div_pos.mpr hα0).le))
    have h1r : 0 < 1 + mesh.ratio n := mesh.one_add_ratio_pos n
    have hnum_nn : 0 ≤ (2 - α) * h ^ 2 := by positivity
    have hnum_le : (2 - α) * h ^ 2 ≤ (2 - α + 2 * mesh.ratio n) * h ^ 2 := by
      have hr0 : 0 ≤ mesh.ratio n := hrat_b.1; gcongr; linarith
    have hden_pos : 0 < 12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α) := by positivity
    have hden_le : 12 * κ * (1 + mesh.ratio n) * Real.Gamma (3 - α) ≤
        12 * κ * (1 + r₀) * Real.Gamma (3 - α) := by
      have hr_le : mesh.ratio n ≤ r₀ := hrat_b.2; gcongr
    exact div_le_div₀ (hnum_nn.trans hnum_le) hnum_le hden_pos hden_le
  have hdiss_cond : ∀ n, 2 ≤ n → n ≤ N → mesh.step n ≤
      ((4 * ε ^ 2 * stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α) /
        (κ * Real.Gamma (3 - α))) ^ (1 / α) := fun n hn2 hnN ↦ by
    have hq_le : stepRatioQ r₀ r₀ α ≤ stepRatioQ (mesh.ratio n) (mesh.ratio (n + 1)) α :=
      ((strictAntiOn_stepRatioQ_right hα0 hα1 r₀).antitoneOn (mesh.ratio_pos (by omega))
        (by dsimp [r₀]; norm_num) (hrat_r₀ (n + 1) (by omega))).trans
        ((strictAntiOn_stepRatioQ_left hα0 hα1 (mesh.ratio (n + 1))).antitoneOn
          (hrat_mesh n hn2 (by omega)).1 hr₀_ge (hrat_r₀ n hn2))
    exact (mesh.step_le_maxStep (by omega) hnN).trans (hmax_lt.le.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) (by gcongr)
        (one_div_pos.mpr hα0).le))))
  have hrem2_cond : mesh.step 1 ≤ ((8 * ε ^ 2) / (κ * Real.Gamma (2 - α))) ^ (1 / α) :=
    (mesh.step_le_maxStep le_rfl mesh.pos_N).trans
      (hmax_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcomb := tfch_unique_solvability_and_energy_dissipation mesh hα0 hα1 hκ_pos hε_pos hh_pos
    hsolv_cond hrat_mesh hdiss_cond uInit
  exact ⟨hsolv_cond, hrat_mesh, hdiss_cond, hrem2_cond, hcomb.1, fun u v hsol ↦
    ⟨first_step_free_energy_decay mesh hα0 hα1 hκ_pos hε_pos hh_pos hrem2_cond hsol,
      hcomb.2 u v hsol⟩⟩

/-- Homogeneous-Neumann composite trapezoidal mass positivity and conservation for
$u_0(x) = x^4 (1 - x)^4$ on $[0, 1]$ ($M \ge 2$). -/
theorem example_5_4_neumann_mass_positive_conserved {N M : ℕ} {T : ℝ} (hM : 2 ≤ M)
    (mesh : TemporalMesh N T) {α κ ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let h := spatialStep 0 1 M
    let uInitFull : GridVec M := fun i ↦ example52Init (spatialNode 0 1 M i)
    0 < trapezoidalMass h uInitFull ∧
      ∀ u v : ℕ → GridVec M, IsNeumannTFCHSchemeSolution mesh α κ ε h uInitFull u v →
        ∀ n, 1 ≤ n → n ≤ N →
          trapezoidalMass h (u n) = trapezoidalMass h (u (n - 1)) ∧
            trapezoidalMass h (u n) = trapezoidalMass h uInitFull := by
  intro h uInitFull
  have hh_pos : 0 < h := spatialStep_pos zero_lt_one (by omega)
  have hu_nn (i : Fin (M + 1)) : 0 ≤ uInitFull i := by
    dsimp [uInitFull]; rw [example52Init_apply]
    refine mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ?_) 4)
    rw [spatialNode_def, spatialStep_def, sub_zero, mul_one_div, zero_add]
    exact (div_le_one (by positivity : (0 : ℝ) < M)).mpr
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
  have hsum_pos : 0 < ∑ k : Fin (M - 1), uInitFull ⟨k.1 + 1, by omega⟩ :=
    Finset.sum_pos' (fun k _ ↦ hu_nn _)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, example52Init_node_one_pos hM⟩
  have htrap_pos : 0 < trapezoidalMass h uInitFull := by
    rw [trapezoidalMass_def]
    have hbd : 0 ≤ (1 / 2 : ℝ) * (uInitFull 0 + uInitFull (Fin.last M)) :=
      mul_nonneg (by norm_num) (add_nonneg (hu_nn 0) (hu_nn (Fin.last M)))
    exact mul_pos hh_pos (by linarith)
  exact ⟨htrap_pos, fun u v hsol n hn1 hnN ↦
    neumann_tfch_trapezoidal_mass_conservation (by omega) mesh hα0 hα1 hsol n hn1 hnN⟩
end Examples52To54
end Papers.arxiv_2508_17178
