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

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
public import Papers.arxiv_2508_17178.CaputoTruncation
public import Papers.arxiv_2508_17178.SolvabilityAndMass

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spatiotemporal Consistency, Discrete Grönwall, $\mathscr{A}^{-1}$ Norm, and Manufactured Test

Full spatiotemporal consistency equations and truncation bounds for the compact L2 time-fractional
Cahn--Hilliard scheme, discrete $L^2_h$ bounds from pointwise interior bounds, the modified
discrete Grönwall inequality, the exact operator norm $\|\mathscr{A}^{-1}\| = 3 / 2$ on
$\ell^2(\mathbb{Z})$ with finite-grid $L^2_h$ bounds on $\mathring{\mathcal{U}}_h$, and analytical
verification of the degree-22 manufactured solution (`arXiv:2508.17178v1`, Sections 3, 4.4, 5.2,
and 5.5), all under standard Lean axioms.

## Main declarations

* `sampleZeroBoundaryGrid`, `tfchTruncationResidual`, `tfchAuxTruncationResidual`,
  `tfchTruncationResidualVec`, `tfchAuxTruncationResidualVec`, `full_tfch_consistency_eq`:
  consistency system on $\mathring{\mathcal{U}}_h$.
* `spatiotemporalTruncationConst`, `abs_spatiotemporal_truncation_le`,
  `abs_spatiotemporal_truncation_maxStep_le`, `gridNorm_sq_of_pointwise_le`,
  `gridNorm_of_pointwise_le`, `spatiotemporal_truncation_gridNorm_sq_le`: pointwise and $L^2_h$
  spatiotemporal truncation estimates.
* `modified_discrete_gronwall_of_le`, `modified_discrete_gronwall`,
  `bilateral_compactAvg_inv_norm`, `compactAvgInvOp_gridNorm_sq_le`,
  `compactAvgInvOp_gridNorm_le`: modified discrete Grönwall and $\mathscr{A}^{-1}$ norm bounds.
* `example52Init`, `example55ExactU`, `example55SourceG`, `example55ExactU_boundary_initial`,
  `iteratedDeriv_two_pow_four_mul_one_sub_pow_four`,
  `iteratedDeriv_four_pow_four_mul_one_sub_pow_four`,
  `iteratedDeriv_two_pow_twelve_mul_one_sub_pow_twelve`,
  `example_5_5_exact_manufactured_solution`: benchmark profile and manufactured PDE verification.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`): `\label{eq.3.3}`,
  `\label{eq.3.4}` (L607--624), `\label{eq.4.11}` (L1092--1098), `\label{Le.4.6}` (L939--949),
  `\label{Le.4.7}` (L953--993), `\label{ex.5.2}` (L1186--1195), `\label{ex.5.5}` (L1307--1324).

## Formalization Notes

* In `\label{eq.3.2}`--`\label{eq.3.3}` vs `\label{eq.4.7}`, the exact nodal trace
  $v(x_i, t_n) = -\partial_x^2 u(x_i, t_n)$ satisfies $\mathscr{A} v^n = -\delta_x^2 u^n + r_v^n$
  with $r_v^n = \mathcal{O}(h^4)$; eliminating $v^n$ via $V_{\mathrm{disc}}^n = -\mathcal{H} U^n$
  adds $\kappa \varepsilon^2 \delta_x^2 \mathscr{A}^{-1} r_v^n$ to the consistency residual.
* In `\label{Le.4.6}`, $\sum_{j=0}^{n-1} y_k$ is formalized as $\sum_{k=0}^{n-1} y_k$, and
  $\widetilde{C} > 0$ is relaxed to $\widetilde{C} \ge 0$ ($n \ge 0$).
-/

public section

namespace Papers.arxiv_2508_17178

open MeasureTheory Polynomial Set
open scoped Matrix

/-! ### 1. Full Spatiotemporal Consistency and Truncation Error Bounds -/

/-- Nodal restriction of $g : \mathbb{R} \to \mathbb{R}$ to interior nodes in
$\mathring{\mathcal{U}}_h$. -/
noncomputable def sampleZeroBoundaryGrid (a b : ℝ) (M : ℕ) (g : ℝ → ℝ) : ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm (fun k ↦ g (spatialNode a b M ⟨k.1 + 1, by omega⟩))

/-- Definitional unfolding of `sampleZeroBoundaryGrid`. -/
theorem sampleZeroBoundaryGrid_def (a b : ℝ) (M : ℕ) (g : ℝ → ℝ) :
    sampleZeroBoundaryGrid a b M g =
      (interiorVecEquiv M).symm (fun k ↦ g (spatialNode a b M ⟨k.1 + 1, by omega⟩)) := by rfl

/-- Interior coordinate evaluation of `sampleZeroBoundaryGrid`. -/
@[simp, grind =] theorem interiorVecEquiv_sampleZeroBoundaryGrid (a b : ℝ) (M : ℕ) (g : ℝ → ℝ)
    (k : Fin (M - 1)) : interiorVecEquiv M (sampleZeroBoundaryGrid a b M g) k =
      g (spatialNode a b M ⟨k.1 + 1, by omega⟩) := by
  rw [sampleZeroBoundaryGrid_def, LinearEquiv.apply_symm_apply]

/-- Full-grid evaluation of `sampleZeroBoundaryGrid` when $M \ge 1$ and $g(a) = g(b) = 0$. -/
theorem sampleZeroBoundaryGrid_val_eq {a b : ℝ} {M : ℕ} (hM : 1 ≤ M) {g : ℝ → ℝ}
    (hga : g a = 0) (hgb : g b = 0) (i : Fin (M + 1)) :
    (sampleZeroBoundaryGrid a b M g).1 i = g (spatialNode a b M i) := by
  by_cases hi0 : i.1 = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    rw [ZeroBoundaryGridVec.apply_zero, spatialNode_def]; simp [hga]
  · by_cases hiM : i.1 = M
    · obtain rfl : i = Fin.last M := Fin.ext hiM
      have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ZeroBoundaryGridVec.apply_last, spatialNode_def, spatialStep_def, Fin.val_last,
        mul_div_cancel₀ _ hMr, show a + (b - a) = b by ring, hgb]
    · let k : Fin (M - 1) := ⟨i.1 - 1, by omega⟩
      have hk : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) = i := Fin.ext (by dsimp [k]; omega)
      rw [← hk, ← interiorVecEquiv_apply, interiorVecEquiv_sampleZeroBoundaryGrid]

/-- Spatiotemporal truncation residual $r_i^n$ of the primary compact L2 TFCH equation. -/
noncomputable def tfchTruncationResidual {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ)
    (mesh : TemporalMesh N T) (α κ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (n : ℕ)
    (i : Fin (M + 1)) : ℝ :=
  compactAvgStencil M (fun j ↦ discreteCaputoL2 mesh α
      (fun k ↦ u (spatialNode a b M j) (mesh.t k)) n) i -
    (κ * secondDiffStencil (spatialStep a b M) M
        (fun j ↦ f (u (spatialNode a b M j) (mesh.t n))) i +
      (κ * ε ^ 2) * secondDiffStencil (spatialStep a b M) M
        (fun j ↦ v (spatialNode a b M j) (mesh.t n)) i)

/-- Definitional unfolding of `tfchTruncationResidual`. -/
theorem tfchTruncationResidual_def {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ) (mesh : TemporalMesh N T)
    (α κ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (M + 1)) :
    tfchTruncationResidual a b M mesh α κ ε f u v n i =
      compactAvgStencil M (fun j ↦ discreteCaputoL2 mesh α
          (fun k ↦ u (spatialNode a b M j) (mesh.t k)) n) i -
        (κ * secondDiffStencil (spatialStep a b M) M
            (fun j ↦ f (u (spatialNode a b M j) (mesh.t n))) i +
          (κ * ε ^ 2) * secondDiffStencil (spatialStep a b M) M
            (fun j ↦ v (spatialNode a b M j) (mesh.t n)) i) := by rfl

/-- Spatial truncation residual $r_{v, i}^n = \mathscr{A} v(x_i, t_n) + \delta_x^2 u(x_i, t_n)$
of the auxiliary equation. -/
noncomputable def tfchAuxTruncationResidual {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ)
    (mesh : TemporalMesh N T) (u v : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (M + 1)) : ℝ :=
  compactAvgStencil M (fun j ↦ v (spatialNode a b M j) (mesh.t n)) i +
    secondDiffStencil (spatialStep a b M) M (fun j ↦ u (spatialNode a b M j) (mesh.t n)) i

/-- Definitional unfolding of `tfchAuxTruncationResidual`. -/
theorem tfchAuxTruncationResidual_def {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ) (mesh : TemporalMesh N T)
    (u v : ℝ → ℝ → ℝ) (n : ℕ) (i : Fin (M + 1)) :
    tfchAuxTruncationResidual a b M mesh u v n i =
      compactAvgStencil M (fun j ↦ v (spatialNode a b M j) (mesh.t n)) i +
        secondDiffStencil (spatialStep a b M) M (fun j ↦ u (spatialNode a b M j) (mesh.t n)) i :=
  by rfl

/-- Interior vector packaging of `tfchTruncationResidual` in $\mathring{\mathcal{U}}_h$. -/
noncomputable def tfchTruncationResidualVec {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ)
    (mesh : TemporalMesh N T) (α κ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (n : ℕ) :
    ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm
    (fun k ↦ tfchTruncationResidual a b M mesh α κ ε f u v n ⟨k.1 + 1, by omega⟩)

/-- Definitional unfolding of `tfchTruncationResidualVec`. -/
theorem tfchTruncationResidualVec_def {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ) (mesh : TemporalMesh N T)
    (α κ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (n : ℕ) :
    tfchTruncationResidualVec a b M mesh α κ ε f u v n =
      (interiorVecEquiv M).symm
        (fun k ↦ tfchTruncationResidual a b M mesh α κ ε f u v n ⟨k.1 + 1, by omega⟩) := by rfl

/-- Interior coordinate evaluation of `tfchTruncationResidualVec`. -/
@[simp, grind =] theorem interiorVecEquiv_tfchTruncationResidualVec {N : ℕ} {T : ℝ} (a b : ℝ)
    (M : ℕ) (mesh : TemporalMesh N T) (α κ ε : ℝ) (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (n : ℕ)
    (k : Fin (M - 1)) :
    interiorVecEquiv M (tfchTruncationResidualVec a b M mesh α κ ε f u v n) k =
      tfchTruncationResidual a b M mesh α κ ε f u v n ⟨k.1 + 1, by omega⟩ := by
  rw [tfchTruncationResidualVec_def, LinearEquiv.apply_symm_apply]

/-- Interior vector packaging of `tfchAuxTruncationResidual` in $\mathring{\mathcal{U}}_h$. -/
noncomputable def tfchAuxTruncationResidualVec {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ)
    (mesh : TemporalMesh N T) (u v : ℝ → ℝ → ℝ) (n : ℕ) : ZeroBoundaryGridVec M :=
  (interiorVecEquiv M).symm
    (fun k ↦ tfchAuxTruncationResidual a b M mesh u v n ⟨k.1 + 1, by omega⟩)

/-- Definitional unfolding of `tfchAuxTruncationResidualVec`. -/
theorem tfchAuxTruncationResidualVec_def {N : ℕ} {T : ℝ} (a b : ℝ) (M : ℕ)
    (mesh : TemporalMesh N T) (u v : ℝ → ℝ → ℝ) (n : ℕ) :
    tfchAuxTruncationResidualVec a b M mesh u v n =
      (interiorVecEquiv M).symm
        (fun k ↦ tfchAuxTruncationResidual a b M mesh u v n ⟨k.1 + 1, by omega⟩) := by rfl

/-- Interior coordinate evaluation of `tfchAuxTruncationResidualVec`. -/
@[simp, grind =] theorem interiorVecEquiv_tfchAuxTruncationResidualVec {N : ℕ} {T : ℝ} (a b : ℝ)
    (M : ℕ) (mesh : TemporalMesh N T) (u v : ℝ → ℝ → ℝ) (n : ℕ) (k : Fin (M - 1)) :
    interiorVecEquiv M (tfchAuxTruncationResidualVec a b M mesh u v n) k =
      tfchAuxTruncationResidual a b M mesh u v n ⟨k.1 + 1, by omega⟩ := by
  rw [tfchAuxTruncationResidualVec_def, LinearEquiv.apply_symm_apply]

/-- Exact vector consistency equations on $\mathring{\mathcal{U}}_h$ for homogeneous-boundary
trajectories: both the coupled $(U^n, V_{\mathrm{exact}}^n)$ form with residuals $(r_u^n, r_v^n)$
and the eliminated $(U^n, -\mathcal{H} U^n)$ form with $\mathscr{A} V^n = -\delta_x^2 U^n$. -/
theorem full_tfch_consistency_eq {N M : ℕ} {T a b α κ ε : ℝ} (hM : 1 ≤ M)
    (mesh : TemporalMesh N T) (f : ℝ → ℝ) {u v : ℝ → ℝ → ℝ} {n : ℕ}
    (hu_bd : ∀ k ≤ n, u a (mesh.t k) = 0 ∧ u b (mesh.t k) = 0)
    (hv_bd : v a (mesh.t n) = 0 ∧ v b (mesh.t n) = 0)
    (hfu_bd : f (u a (mesh.t n)) = 0 ∧ f (u b (mesh.t n)) = 0) :
    let h := spatialStep a b M
    let U : ℕ → ZeroBoundaryGridVec M := fun k ↦ sampleZeroBoundaryGrid a b M (u · (mesh.t k))
    let V_exact : ZeroBoundaryGridVec M := sampleZeroBoundaryGrid a b M (v · (mesh.t n))
    let V_disc : ZeroBoundaryGridVec M := -compactLaplacianOp M h (U n)
    let r_u : ZeroBoundaryGridVec M := tfchTruncationResidualVec a b M mesh α κ ε f u v n
    let r_v : ZeroBoundaryGridVec M := tfchAuxTruncationResidualVec a b M mesh u v n
    (compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) +
          (κ * ε ^ 2) • secondDiffOp M h V_exact + r_u ∧
      compactAvgOp M V_exact = -secondDiffOp M h (U n) + r_v) ∧
    (compactAvgOp M (discreteCaputoL2 mesh α U n) =
        κ • secondDiffOp M h (mapReactionGrid f (U n)) + (κ * ε ^ 2) • secondDiffOp M h V_disc +
          (r_u + (κ * ε ^ 2) • secondDiffOp M h (compactAvgInvOp M r_v)) ∧
      compactAvgOp M V_disc = -secondDiffOp M h (U n)) := by
  intro h U V_exact V_disc r_u r_v
  have hU_val : ∀ k ≤ n, (U k).1 = fun j ↦ u (spatialNode a b M j) (mesh.t k) := fun k hk ↦
    funext (sampleZeroBoundaryGrid_val_eq hM (hu_bd k hk).1 (hu_bd k hk).2)
  have hV_val : V_exact.1 = fun j ↦ v (spatialNode a b M j) (mesh.t n) :=
    funext (sampleZeroBoundaryGrid_val_eq hM hv_bd.1 hv_bd.2)
  have hfU_eq : mapReactionGrid f (U n) =
      sampleZeroBoundaryGrid a b M (fun x ↦ f (u x (mesh.t n))) :=
    (interiorVecEquiv M).injective (funext fun k ↦ by simp [U])
  have hfU_val : (mapReactionGrid f (U n)).1 = fun j ↦ f (u (spatialNode a b M j) (mesh.t n)) :=
    hfU_eq ▸ funext (sampleZeroBoundaryGrid_val_eq hM hfu_bd.1 hfu_bd.2)
  have hcap_val : (discreteCaputoL2 mesh α U n).1 =
      fun j ↦ discreteCaputoL2 mesh α (fun k ↦ u (spatialNode a b M j) (mesh.t k)) n := by
    ext j; rw [discreteCaputoL2_def, discreteCaputoL2_real_apply]
    have hval_sum (s : Finset ℕ) (g : ℕ → ZeroBoundaryGridVec M) :
        (∑ k ∈ s, g k).1 j = ∑ k ∈ s, (g k).1 j := by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert m s hms ih =>
        rw [Finset.sum_insert hms, Finset.sum_insert hms]; exact congrArg _ ih
    rw [hval_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rw [backDiff_apply, backDiff_apply, SetLike.val_smul, Submodule.coe_sub, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, hU_val k hkn, hU_val (k - 1) (by omega)]
  have heq1 : compactAvgOp M (discreteCaputoL2 mesh α U n) =
      κ • secondDiffOp M h (mapReactionGrid f (U n)) +
        (κ * ε ^ 2) • secondDiffOp M h V_exact + r_u := by
    apply (interiorVecEquiv M).injective; ext k; dsimp only [r_u]
    rw [map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, interiorVecEquiv_tfchTruncationResidualVec]
    simp only [interiorVecEquiv_apply, compactAvgOp_val_eq_stencil, secondDiffOp_val_eq_stencil,
      hcap_val, hfU_val, hV_val, tfchTruncationResidual_def]; ring
  have heq2 : compactAvgOp M V_exact = -secondDiffOp M h (U n) + r_v := by
    apply (interiorVecEquiv M).injective; ext k; dsimp only [r_v]
    rw [map_add, map_neg, Pi.add_apply, Pi.neg_apply,
      interiorVecEquiv_tfchAuxTruncationResidualVec]
    simp only [interiorVecEquiv_apply, compactAvgOp_val_eq_stencil, secondDiffOp_val_eq_stencil,
      hV_val, hU_val n le_rfl, tfchAuxTruncationResidual_def]; ring
  have hV_disc_eq : compactAvgOp M V_disc = -secondDiffOp M h (U n) := by
    dsimp [V_disc]
    rw [map_neg, compactLaplacianOp_eq_inv_secondDiffOp, compactAvgOp_compactAvgInvOp]
  have hV_rel : V_exact = V_disc + compactAvgInvOp M r_v := by
    rw [← compactAvgInvOp_compactAvgOp M V_exact, ← compactAvgInvOp_compactAvgOp M V_disc, heq2,
      hV_disc_eq, map_add]
  refine ⟨⟨heq1, heq2⟩, ⟨?_, hV_disc_eq⟩⟩
  rw [heq1, hV_rel, map_add, smul_add]; abel

private lemma spatialNode_sub_add_subset_Icc {a b : ℝ} {M : ℕ} (hab : a < b)
    {i : Fin (M + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) :
    Icc (spatialNode a b M i - spatialStep a b M)
      (spatialNode a b M i + spatialStep a b M) ⊆ Icc a b := by
  have hM : 0 < M := by omega
  have hi1_r : (1 : ℝ) ≤ i.1 := by exact_mod_cast hi1
  have hl : a ≤ spatialNode a b M i - spatialStep a b M := by
    rw [spatialNode_def]; nlinarith [spatialStep_pos hab hM, hi1_r]
  have hi_le := (div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hiM : (i.1 : ℝ) + 1 ≤ M)
  have hr : spatialNode a b M i + spatialStep a b M ≤ b := by
    rw [show spatialNode a b M i + spatialStep a b M =
      a + (((i.1 : ℝ) + 1) / (M : ℝ)) * (b - a) by rw [spatialNode_def, spatialStep_def]; ring]
    nlinarith [mul_le_mul_of_nonneg_right hi_le (sub_nonneg.mpr hab.le)]
  exact Icc_subset_Icc hl hr

private lemma abs_compactAvgStencil_le {M : ℕ} {g : GridVec M} {B : ℝ}
    (hg : ∀ j : Fin (M + 1), |g j| ≤ B) (i : Fin (M + 1)) : |compactAvgStencil M g i| ≤ B := by
  rw [compactAvgStencil_def]; split_ifs with hi
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
    have hmid := abs_add_le (g ⟨i.1 - 1, by omega⟩) (10 * g i)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hmid
    linarith [abs_add_le (g ⟨i.1 - 1, by omega⟩ + 10 * g i) (g ⟨i.1 + 1, by omega⟩),
      hg ⟨i.1 - 1, by omega⟩, hg i, hg ⟨i.1 + 1, by omega⟩]
  · exact hg i

private lemma csSup_iteratedDeriv_mesh_le {N : ℕ} {T K : ℝ} (mesh : TemporalMesh N T) {n m : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) {w : ℝ → ℝ} (hK : ∀ t ∈ Icc 0 T, |iteratedDeriv m w t| ≤ K) :
    sSup ((fun t ↦ |iteratedDeriv m w t|) '' Icc (mesh.t 0) (mesh.t n)) ≤ K := by
  have htn : mesh.t n ≤ T := by have h := mesh.strictMono_t.monotone hnN; rwa [mesh.t_end] at h
  refine csSup_le ⟨_, mesh.t 0, left_mem_Icc.mpr (mesh.strictMono_t (by omega)).le, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; exact hK t ⟨(mesh.t_nonneg 0).trans ht.1, ht.2.trans htn⟩

/-- Discretization-independent prefactor constant $C$ for the spatiotemporal truncation error. -/
noncomputable def spatiotemporalTruncationConst (α κ ε M_t2 M_t3 M_fu M_v : ℝ) : ℝ :=
  max (max ((α / (2 * Real.Gamma (3 - α))) * M_t2)
      (((3 * α + 1) / (12 * Real.Gamma (2 - α))) * M_t3))
    ((κ * M_fu + κ * ε ^ 2 * M_v) / 240)

/-- Definitional unfolding of `spatiotemporalTruncationConst`. -/
theorem spatiotemporalTruncationConst_def (α κ ε M_t2 M_t3 M_fu M_v : ℝ) :
    spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v =
      max (max ((α / (2 * Real.Gamma (3 - α))) * M_t2)
          (((3 * α + 1) / (12 * Real.Gamma (2 - α))) * M_t3))
        ((κ * M_fu + κ * ε ^ 2 * M_v) / 240) := by rfl

/-- Nonnegativity of `spatiotemporalTruncationConst` for $\kappa, M_{fu}, M_v \ge 0$. -/
theorem spatiotemporalTruncationConst_nonneg {α κ ε M_t2 M_t3 M_fu M_v : ℝ}
    (hκ : 0 ≤ κ) (hM_fu : 0 ≤ M_fu) (hM_v : 0 ≤ M_v) :
    0 ≤ spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v :=
  le_trans (by positivity : 0 ≤ (κ * M_fu + κ * ε ^ 2 * M_v) / 240) (le_max_right _ _)

/-- Pointwise spatiotemporal truncation bounds at interior spatial nodes $1 \le i \le M - 1$ and
time levels $1 \le n \le N$: order $\tau_1^{2-\alpha} + h^4$ at $n = 1$ and order
$\tau_{\max}^{3-\alpha} + h^4$ for $2 \le n \le N$, plus order $h^4$ for $r_{v, i}^n$. -/
theorem abs_spatiotemporal_truncation_le {N M : ℕ} {T a b α κ ε M_t2 M_t3 M_u M_fu M_v : ℝ}
    (hab : a < b) (hκ : 0 ≤ κ) (mesh : TemporalMesh N T) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hu_t : ∀ j, ContDiffOn ℝ 3 (fun s ↦ u (spatialNode a b M j) s) (Icc 0 T))
    (hu_x : ContDiff ℝ 6 (u · (mesh.t n))) (hfu_x : ContDiff ℝ 6 (fun x ↦ f (u x (mesh.t n))))
    (hv_x : ContDiff ℝ 6 (v · (mesh.t n)))
    (hpde1 : ∀ j, caputoDeriv α 0 (fun s ↦ u (spatialNode a b M j) s) (mesh.t n) =
      κ * iteratedDeriv 2 (fun x ↦ f (u x (mesh.t n))) (spatialNode a b M j) +
        (κ * ε ^ 2) * iteratedDeriv 2 (v · (mesh.t n)) (spatialNode a b M j))
    (hpde2 : ∀ j, v (spatialNode a b M j) (mesh.t n) =
      -iteratedDeriv 2 (u · (mesh.t n)) (spatialNode a b M j))
    (hM_t2 : ∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv 2 (fun s ↦ u (spatialNode a b M j) s) t| ≤ M_t2)
    (hM_t3 : ∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv 3 (fun s ↦ u (spatialNode a b M j) s) t| ≤ M_t3)
    (hM_u : ∀ y ∈ Icc a b, |iteratedDeriv 6 (u · (mesh.t n)) y| ≤ M_u)
    (hM_fu : ∀ y ∈ Icc a b, |iteratedDeriv 6 (fun x ↦ f (u x (mesh.t n))) y| ≤ M_fu)
    (hM_v : ∀ y ∈ Icc a b, |iteratedDeriv 6 (v · (mesh.t n)) y| ≤ M_v)
    {i : Fin (M + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) :
    |tfchTruncationResidual a b M mesh α κ ε f u v n i| ≤
        spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v *
          (if n = 1 then mesh.step 1 ^ (2 - α) + (spatialStep a b M) ^ 4
           else mesh.maxStep ^ (3 - α) + (spatialStep a b M) ^ 4) ∧
      |tfchAuxTruncationResidual a b M mesh u v n i| ≤ (M_u / 240) * (spatialStep a b M) ^ 4 := by
  have hsub := spatialNode_sub_add_subset_Icc hab hi1 hiM
  obtain ⟨hsp1, hsp2⟩ := semidiscrete_tfch_spatial_truncation hab hκ hu_x hfu_x hv_x hpde1 hpde2
    hi1 hiM (fun y hy ↦ hM_u y (hsub hy)) (fun y hy ↦ hM_fu y (hsub hy))
    (fun y hy ↦ hM_v y (hsub hy))
  have hcap_sub : (fun j ↦ discreteCaputoL2 mesh α
        (fun k ↦ u (spatialNode a b M j) (mesh.t k)) n) =
      fun j ↦ caputoDeriv α 0 (fun s ↦ u (spatialNode a b M j) s) (mesh.t n) -
        caputoTruncationError mesh α (fun s ↦ u (spatialNode a b M j) s) n :=
    funext fun j ↦ by rw [caputoTruncationError_def]; ring
  have hdecomp : tfchTruncationResidual a b M mesh α κ ε f u v n i =
      (compactAvgStencil M (fun j ↦ caputoDeriv α 0
          (fun s ↦ u (spatialNode a b M j) s) (mesh.t n)) i -
        (κ * secondDiffStencil (spatialStep a b M) M
            (fun j ↦ f (u (spatialNode a b M j) (mesh.t n))) i +
          (κ * ε ^ 2) * secondDiffStencil (spatialStep a b M) M
            (fun j ↦ v (spatialNode a b M j) (mesh.t n)) i)) -
      compactAvgStencil M
        (fun j ↦ caputoTruncationError mesh α (fun s ↦ u (spatialNode a b M j) s) n) i := by
    rw [tfchTruncationResidual_def, hcap_sub]
    simp only [compactAvgStencil_def]; split_ifs <;> ring
  let C := spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v
  have hC_sp : (κ * M_fu + κ * ε ^ 2 * M_v) / 240 ≤ C := le_max_right _ _
  have hC_t1 : (α / (2 * Real.Gamma (3 - α))) * M_t2 ≤ C :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC_t2 : ((3 * α + 1) / (12 * Real.Gamma (2 - α))) * M_t3 ≤ C :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ3 : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hh_nn : 0 ≤ (spatialStep a b M) ^ 4 := by positivity
  have habs_sub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le x 0 y
  refine ⟨?_, ?_⟩
  · rw [hdecomp]; refine (habs_sub _ _).trans ?_
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp only [↓reduceIte]
      have htemp := abs_compactAvgStencil_le (fun j ↦ by
        have hb := abs_caputoTruncationError_le mesh hα0 hα1 (hu_t j) le_rfl hnN
        simp only [↓reduceIte] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (csSup_iteratedDeriv_mesh_le mesh le_rfl hnN (hM_t2 j))
            (by positivity)) (Real.rpow_nonneg (mesh.step_pos le_rfl).le _))) i
      have hτ_nn : 0 ≤ mesh.step 1 ^ (2 - α) := Real.rpow_nonneg (mesh.step_pos le_rfl).le _
      nlinarith [mul_le_mul_of_nonneg_right hC_t1 hτ_nn, mul_le_mul_of_nonneg_right hC_sp hh_nn]
    · simp only [show n ≠ 1 by omega, ↓reduceIte]
      have htemp := abs_compactAvgStencil_le (fun j ↦ by
        have hb := abs_caputoTruncationError_le mesh hα0 hα1 (hu_t j) hn1 hnN
        simp only [show n ≠ 1 by omega, ↓reduceIte] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (csSup_iteratedDeriv_mesh_le mesh hn1 hnN (hM_t3 j))
            (by positivity)) (Real.rpow_nonneg mesh.maxStep_pos.le _))) i
      have hτ_nn : 0 ≤ mesh.maxStep ^ (3 - α) := Real.rpow_nonneg mesh.maxStep_pos.le _
      nlinarith [mul_le_mul_of_nonneg_right hC_t2 hτ_nn, mul_le_mul_of_nonneg_right hC_sp hh_nn]
  · rw [tfchAuxTruncationResidual_def, show ∀ x y : ℝ, x + y = x - (-y) from fun _ _ ↦ by ring]
    linarith

/-- Uniform-in-$\tau_{\max}$ spatiotemporal truncation corollary replacing $\tau_1^{2-\alpha}$
at $n = 1$ with $\tau_{\max}^{2-\alpha}$. -/
theorem abs_spatiotemporal_truncation_maxStep_le
    {N M : ℕ} {T a b α κ ε M_t2 M_t3 M_u M_fu M_v : ℝ}
    (hab : a < b) (hκ : 0 ≤ κ) (mesh : TemporalMesh N T) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hu_t : ∀ j, ContDiffOn ℝ 3 (fun s ↦ u (spatialNode a b M j) s) (Icc 0 T))
    (hu_x : ContDiff ℝ 6 (u · (mesh.t n))) (hfu_x : ContDiff ℝ 6 (fun x ↦ f (u x (mesh.t n))))
    (hv_x : ContDiff ℝ 6 (v · (mesh.t n)))
    (hpde1 : ∀ j, caputoDeriv α 0 (fun s ↦ u (spatialNode a b M j) s) (mesh.t n) =
      κ * iteratedDeriv 2 (fun x ↦ f (u x (mesh.t n))) (spatialNode a b M j) +
        (κ * ε ^ 2) * iteratedDeriv 2 (v · (mesh.t n)) (spatialNode a b M j))
    (hpde2 : ∀ j, v (spatialNode a b M j) (mesh.t n) =
      -iteratedDeriv 2 (u · (mesh.t n)) (spatialNode a b M j))
    (hM_t2 : ∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv 2 (fun s ↦ u (spatialNode a b M j) s) t| ≤ M_t2)
    (hM_t3 : ∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv 3 (fun s ↦ u (spatialNode a b M j) s) t| ≤ M_t3)
    (hM_u : ∀ y ∈ Icc a b, |iteratedDeriv 6 (u · (mesh.t n)) y| ≤ M_u)
    (hM_fu : ∀ y ∈ Icc a b, |iteratedDeriv 6 (fun x ↦ f (u x (mesh.t n))) y| ≤ M_fu)
    (hM_v : ∀ y ∈ Icc a b, |iteratedDeriv 6 (v · (mesh.t n)) y| ≤ M_v)
    {i : Fin (M + 1)} (hi1 : 1 ≤ i.1) (hiM : i.1 + 1 ≤ M) :
    |tfchTruncationResidual a b M mesh α κ ε f u v n i| ≤
      spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v *
        (if n = 1 then mesh.maxStep ^ (2 - α) + (spatialStep a b M) ^ 4
         else mesh.maxStep ^ (3 - α) + (spatialStep a b M) ^ 4) := by
  refine (abs_spatiotemporal_truncation_le hab hκ mesh hα0 hα1 hn1 hnN hu_t hu_x hfu_x hv_x
    hpde1 hpde2 hM_t2 hM_t3 hM_u hM_fu hM_v hi1 hiM).1.trans ?_
  have hC_nn := spatiotemporalTruncationConst_nonneg (α := α) (ε := ε) (M_t2 := M_t2)
    (M_t3 := M_t3) hκ ((abs_nonneg _).trans (hM_fu a ⟨le_rfl, hab.le⟩))
    ((abs_nonneg _).trans (hM_v a ⟨le_rfl, hab.le⟩))
  split_ifs with hn_eq
  · have hrp := Real.rpow_le_rpow (mesh.step_pos le_rfl).le
      (mesh.step_le_maxStep le_rfl mesh.pos_N) (by linarith : 0 ≤ 2 - α)
    exact mul_le_mul_of_nonneg_left (by linarith) hC_nn
  · exact le_rfl

/-- Squared discrete $L^2_h$ norm bound $\|r\|^2 \le (b - a) B^2$ from $|r_k| \le B$. -/
theorem gridNorm_sq_of_pointwise_le {M : ℕ} {a b B : ℝ} (hab : a < b)
    {r : ZeroBoundaryGridVec M} (hr : ∀ k : Fin (M - 1), |interiorVecEquiv M r k| ≤ B) :
    (gridNorm (spatialStep a b M) r) ^ 2 ≤ (b - a) * B ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [gridNorm_def, gridInner_def, spatialStep_def]
    simp only [Nat.cast_zero, div_zero, zero_mul, Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg B)
  · have hh : 0 ≤ spatialStep a b M := (spatialStep_pos hab hM).le
    rw [gridNorm_sq hh, gridInner_def, dotProduct]
    have hsum : ∑ k : Fin (M - 1), interiorVecEquiv M r k * interiorVecEquiv M r k ≤
        ((M - 1 : ℕ) : ℝ) * B ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ B ^ 2) fun k _ ↦ ?_).trans_eq
        (by simp [nsmul_eq_mul])
      have h1 := mul_self_le_mul_self (abs_nonneg _) (hr k)
      rw [abs_mul_abs_self] at h1; linarith
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hstep_mul : spatialStep a b M * ((M - 1 : ℕ) : ℝ) ≤ b - a :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le M 1)) hh).trans_eq
        (by rw [spatialStep_def, div_mul_cancel₀ _ hMr.ne'])
    exact (mul_le_mul_of_nonneg_left hsum hh).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hstep_mul (sq_nonneg B))

/-- Discrete $L^2_h$ norm bound $\|r\| \le \sqrt{b - a} \, B$ from $|r_k| \le B$ ($B \ge 0$). -/
theorem gridNorm_of_pointwise_le {M : ℕ} {a b B : ℝ} (hab : a < b) (hB : 0 ≤ B)
    {r : ZeroBoundaryGridVec M} (hr : ∀ k : Fin (M - 1), |interiorVecEquiv M r k| ≤ B) :
    gridNorm (spatialStep a b M) r ≤ Real.sqrt (b - a) * B := by
  have hsq : (gridNorm (spatialStep a b M) r) ^ 2 ≤ (Real.sqrt (b - a) * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab.le)]; exact gridNorm_sq_of_pointwise_le hab hr
  nlinarith [mul_nonneg (Real.sqrt_nonneg (b - a)) hB,
    Real.sqrt_nonneg (gridInner (spatialStep a b M) r r)]

/-- Squared discrete $L^2_h$ bound on the spatiotemporal truncation residual vector
$\|r^n\|^2 \le (b - a) C^2 (\tau_1^{2-\alpha} + h^4)^2$ ($n = 1$) and
$(b - a) C^2 (\tau_{\max}^{3-\alpha} + h^4)^2$ ($2 \le n \le N$). -/
theorem spatiotemporal_truncation_gridNorm_sq_le
    {N M : ℕ} {T a b α κ ε M_t2 M_t3 M_u M_fu M_v : ℝ}
    (hab : a < b) (hκ : 0 ≤ κ) (mesh : TemporalMesh N T) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hu_t : ∀ j, ContDiffOn ℝ 3 (fun s ↦ u (spatialNode a b M j) s) (Icc 0 T))
    (hu_x : ContDiff ℝ 6 (u · (mesh.t n))) (hfu_x : ContDiff ℝ 6 (fun x ↦ f (u x (mesh.t n))))
    (hv_x : ContDiff ℝ 6 (v · (mesh.t n)))
    (hpde1 : ∀ j, caputoDeriv α 0 (fun s ↦ u (spatialNode a b M j) s) (mesh.t n) =
      κ * iteratedDeriv 2 (fun x ↦ f (u x (mesh.t n))) (spatialNode a b M j) +
        (κ * ε ^ 2) * iteratedDeriv 2 (v · (mesh.t n)) (spatialNode a b M j))
    (hpde2 : ∀ j, v (spatialNode a b M j) (mesh.t n) =
      -iteratedDeriv 2 (u · (mesh.t n)) (spatialNode a b M j))
    (hM_t2 : ∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv 2 (fun s ↦ u (spatialNode a b M j) s) t| ≤ M_t2)
    (hM_t3 : ∀ j, ∀ t ∈ Icc 0 T, |iteratedDeriv 3 (fun s ↦ u (spatialNode a b M j) s) t| ≤ M_t3)
    (hM_u : ∀ y ∈ Icc a b, |iteratedDeriv 6 (u · (mesh.t n)) y| ≤ M_u)
    (hM_fu : ∀ y ∈ Icc a b, |iteratedDeriv 6 (fun x ↦ f (u x (mesh.t n))) y| ≤ M_fu)
    (hM_v : ∀ y ∈ Icc a b, |iteratedDeriv 6 (v · (mesh.t n)) y| ≤ M_v) :
    (gridNorm (spatialStep a b M) (tfchTruncationResidualVec a b M mesh α κ ε f u v n)) ^ 2 ≤
      (b - a) * (spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v) ^ 2 *
        (if n = 1 then (mesh.step 1 ^ (2 - α) + (spatialStep a b M) ^ 4) ^ 2
         else (mesh.maxStep ^ (3 - α) + (spatialStep a b M) ^ 4) ^ 2) := by
  let B := spatiotemporalTruncationConst α κ ε M_t2 M_t3 M_fu M_v *
    if n = 1 then mesh.step 1 ^ (2 - α) + (spatialStep a b M) ^ 4
    else mesh.maxStep ^ (3 - α) + (spatialStep a b M) ^ 4
  refine (gridNorm_sq_of_pointwise_le (B := B) hab fun k ↦ ?_).trans_eq
    (by dsimp only [B]; split_ifs <;> ring)
  rw [interiorVecEquiv_tfchTruncationResidualVec]; have hk := k.isLt
  exact (abs_spatiotemporal_truncation_le hab hκ mesh hα0 hα1 hn1 hnN hu_t hu_x hfu_x hv_x hpde1
    hpde2 hM_t2 hM_t3 hM_u hM_fu hM_v (i := ⟨k.1 + 1, by omega⟩) (Nat.le_add_left 1 k.1)
    (by dsimp; omega)).1

/-! ### 2. Modified Discrete Grönwall Inequality -/

/-- Finite-horizon modified discrete Grönwall inequality for $\widetilde{C} \ge 0$ and nonnegative
forcing $y_k$ and weights $g_k$ on $k < n$. -/
theorem modified_discrete_gronwall_of_le {C_tilde : ℝ} {y g φ : ℕ → ℝ} {n : ℕ}
    (hC : 0 ≤ C_tilde) (hy : ∀ k < n, 0 ≤ y k) (hg : ∀ k < n, 0 ≤ g k) (h0 : φ 0 ≤ C_tilde)
    (hstep : ∀ m, 1 ≤ m → m ≤ n →
      φ m ≤ C_tilde + (∑ k ∈ Finset.range m, y k) + ∑ k ∈ Finset.range m, g k * φ k) :
    φ n ≤ (C_tilde + ∑ k ∈ Finset.range n, y k) * Real.exp (∑ k ∈ Finset.range n, g k) := by
  have hA : 0 ≤ C_tilde + ∑ k ∈ Finset.range n, y k :=
    add_nonneg hC (Finset.sum_nonneg fun k hk ↦ hy k (Finset.mem_range.mp hk))
  refine discrete_gronwall_exp_sum hA hg fun m hmn ↦ ?_
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k hk _ ↦
    hy k (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hsub ⊢; linarith
  · linarith [hstep m hm1 hmn]

/-- Modified discrete Grönwall inequality: if $\widetilde{C} \ge 0$, $y_k \ge 0$, $g_k \ge 0$,
$\phi_0 \le \widetilde{C}$, and
$\phi_n \le \widetilde{C} + \sum_{k=0}^{n-1} y_k + \sum_{k=0}^{n-1} g_k \phi_k$ for all $n \ge 1$,
then $\phi_n \le \bigl(\widetilde{C} + \sum_{k=0}^{n-1} y_k\bigr)
\exp\bigl(\sum_{k=0}^{n-1} g_k\bigr)$ for all $n \in \mathbb{N}$. -/
theorem modified_discrete_gronwall {C_tilde : ℝ} {y g φ : ℕ → ℝ}
    (hC : 0 ≤ C_tilde) (hy : ∀ k, 0 ≤ y k) (hg : ∀ k, 0 ≤ g k) (h0 : φ 0 ≤ C_tilde)
    (hstep : ∀ n, 1 ≤ n →
      φ n ≤ C_tilde + (∑ k ∈ Finset.range n, y k) + ∑ k ∈ Finset.range n, g k * φ k) (n : ℕ) :
    φ n ≤ (C_tilde + ∑ k ∈ Finset.range n, y k) * Real.exp (∑ k ∈ Finset.range n, g k) :=
  modified_discrete_gronwall_of_le hC (fun k _ ↦ hy k) (fun k _ ↦ hg k) h0
    fun m hm1 _ ↦ hstep m hm1

/-! ### 3. Operator Norm of Bilateral and Finite-Grid $\mathscr{A}^{-1}$ -/

/-- Exact operator norm $\|\mathscr{A}^{-1}\| = \frac{3}{2}$ of the inverse compact averaging
convolution operator on $\ell^2(\mathbb{Z})$. -/
theorem bilateral_compactAvg_inv_norm :
    ‖(NumericalAnalysis.compactAvgBilateralEquiv.symm :
        lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2)‖ = 3 / 2 :=
  NumericalAnalysis.norm_compactAvgBilateralEquiv_symm

/-- Squared finite-grid $L^2_h$ bound $\|\mathscr{A}^{-1} r\|^2 \le \frac{9}{4} \|r\|^2$ on
$\mathring{\mathcal{U}}_h$ for $h \ge 0$. -/
theorem compactAvgInvOp_gridNorm_sq_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (r : ZeroBoundaryGridVec M) :
    (gridNorm h (compactAvgInvOp M r)) ^ 2 ≤ (9 / 4 : ℝ) * (gridNorm h r) ^ 2 := by
  rw [gridNorm_sq hh (compactAvgInvOp M r), gridNorm_sq hh r, gridInner_def, gridInner_def,
    interiorVecEquiv_compactAvgInvOp]
  linarith [mul_le_mul_of_nonneg_left
    (Matrix.dotProduct_compactAvgMatrix_inv_mulVec_le (M - 1) (interiorVecEquiv M r)) hh]

/-- Finite-grid $L^2_h$ operator norm bound $\|\mathscr{A}^{-1} r\| \le \frac{3}{2} \|r\|$ on
$\mathring{\mathcal{U}}_h$ for $h \ge 0$. -/
theorem compactAvgInvOp_gridNorm_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h) (r : ZeroBoundaryGridVec M) :
    gridNorm h (compactAvgInvOp M r) ≤ (3 / 2 : ℝ) * gridNorm h r := by
  have hsq : (gridNorm h (compactAvgInvOp M r)) ^ 2 ≤ ((3 / 2 : ℝ) * gridNorm h r) ^ 2 := by
    nlinarith [compactAvgInvOp_gridNorm_sq_le hh r]
  have hr_nn : 0 ≤ (3 / 2 : ℝ) * gridNorm h r := by rw [gridNorm_def]; positivity
  nlinarith [Real.sqrt_nonneg (gridInner h (compactAvgInvOp M r) (compactAvgInvOp M r))]

/-! ### 4. Smooth Initial Profile and Exact Manufactured Solution Verification -/

/-- Smooth benchmark initial profile $u_0(x) = x^4 (1 - x)^4$ on $[0, 1]$. -/
def example52Init (x : ℝ) : ℝ := x ^ 4 * (1 - x) ^ 4

/-- Definitional unfolding of `example52Init`. -/
theorem example52Init_def : example52Init = fun x : ℝ ↦ x ^ 4 * (1 - x) ^ 4 := by rfl

/-- Pointwise evaluation of `example52Init`. -/
@[simp, grind =]
theorem example52Init_apply (x : ℝ) : example52Init x = x ^ 4 * (1 - x) ^ 4 := by rfl

/-- Left boundary vanishing $u_0(0) = 0$ of `example52Init`. -/
theorem example52Init_zero : example52Init 0 = 0 := by norm_num [example52Init]

/-- Right boundary vanishing $u_0(1) = 0$ of `example52Init`. -/
theorem example52Init_one : example52Init 1 = 0 := by norm_num [example52Init]

/-- Strict interior positivity $u_0(1 / 2) > 0$ of `example52Init`. -/
theorem example52Init_half_pos : 0 < example52Init (1 / 2) := by norm_num [example52Init]

/-- Exact manufactured solution $u(x, t) = x^4 (1 - x)^4 t^{3 + \alpha}$. -/
noncomputable def example55ExactU (α x t : ℝ) : ℝ := x ^ 4 * (1 - x) ^ 4 * t ^ (3 + α)

/-- Definitional unfolding of `example55ExactU`. -/
theorem example55ExactU_def (α x t : ℝ) :
    example55ExactU α x t = x ^ 4 * (1 - x) ^ 4 * t ^ (3 + α) := by rfl

/-- Pointwise evaluation of `example55ExactU`. -/
@[simp, grind =] theorem example55ExactU_apply (α x t : ℝ) :
    example55ExactU α x t = x ^ 4 * (1 - x) ^ 4 * t ^ (3 + α) := by rfl

/-- Exact analytical source function $g(x, t)$ balancing the time-fractional Cahn--Hilliard
operator on $u(x, t) = x^4 (1 - x)^4 t^{3 + \alpha}$. -/
noncomputable def example55SourceG (α κ ε x t : ℝ) : ℝ :=
  (Real.Gamma (4 + α) / Real.Gamma 4) * x ^ 4 * (1 - x) ^ 4 * t ^ 3 -
    κ * (132 * x ^ 10 * (1 - x) ^ 12 - 288 * x ^ 11 * (1 - x) ^ 11 +
      132 * x ^ 12 * (1 - x) ^ 10) * t ^ (9 + 3 * α) +
    κ * ε ^ 2 * (24 * (1 - x) ^ 4 - 384 * x * (1 - x) ^ 3 +
      864 * x ^ 2 * (1 - x) ^ 2 - 384 * x ^ 3 * (1 - x) + 24 * x ^ 4) * t ^ (3 + α) +
    κ * (12 * x ^ 2 * (1 - x) ^ 4 - 32 * x ^ 3 * (1 - x) ^ 3 +
      12 * x ^ 4 * (1 - x) ^ 2) * t ^ (3 + α)

/-- Definitional unfolding of `example55SourceG`. -/
theorem example55SourceG_def (α κ ε x t : ℝ) :
    example55SourceG α κ ε x t =
      (Real.Gamma (4 + α) / Real.Gamma 4) * x ^ 4 * (1 - x) ^ 4 * t ^ 3 -
        κ * (132 * x ^ 10 * (1 - x) ^ 12 - 288 * x ^ 11 * (1 - x) ^ 11 +
          132 * x ^ 12 * (1 - x) ^ 10) * t ^ (9 + 3 * α) +
        κ * ε ^ 2 * (24 * (1 - x) ^ 4 - 384 * x * (1 - x) ^ 3 +
          864 * x ^ 2 * (1 - x) ^ 2 - 384 * x ^ 3 * (1 - x) + 24 * x ^ 4) * t ^ (3 + α) +
        κ * (12 * x ^ 2 * (1 - x) ^ 4 - 32 * x ^ 3 * (1 - x) ^ 3 +
          12 * x ^ 4 * (1 - x) ^ 2) * t ^ (3 + α) := by rfl

private lemma deriv_poly_eval (P : Polynomial ℝ) :
    deriv (fun y : ℝ ↦ P.eval y) = fun y : ℝ ↦ (derivative P).eval y :=
  funext fun y ↦ (P.hasDerivAt y).deriv

private lemma hasDerivAt_binom {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ a * (1 - y) ^ b)
      ((a : ℝ) * x ^ (a - 1) * (1 - x) ^ b - (b : ℝ) * x ^ a * (1 - x) ^ (b - 1)) x := by
  have ha' : x ^ a = x * x ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
  have hb' : (1 - x) ^ b = (1 - x) * (1 - x) ^ (b - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
  exact (((hasDerivAt_pow a x).mul (((hasDerivAt_id' x).const_sub (1 : ℝ)).pow b)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp; rw [ha', hb']; ring)

private lemma deriv_binom_pow {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    deriv (fun y : ℝ ↦ y ^ p * (1 - y) ^ p) x =
      (p : ℝ) * x ^ (p - 1) * (1 - x) ^ p - (p : ℝ) * x ^ p * (1 - x) ^ (p - 1) :=
  (hasDerivAt_binom hp hp x).deriv

private lemma iteratedDeriv_two_binom_pow {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ y ^ p * (1 - y) ^ p) x =
      (p : ℝ) * ((p : ℝ) - 1) * x ^ (p - 2) * (1 - x) ^ p -
        2 * (p : ℝ) ^ 2 * x ^ (p - 1) * (1 - x) ^ (p - 1) +
        (p : ℝ) * ((p : ℝ) - 1) * x ^ p * (1 - x) ^ (p - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_binom_pow (by omega : 1 ≤ p))]
  have hd : HasDerivAt
      (fun y : ℝ ↦ (p : ℝ) * y ^ (p - 1) * (1 - y) ^ p - (p : ℝ) * y ^ p * (1 - y) ^ (p - 1))
      ((p : ℝ) * (((p - 1 : ℕ) : ℝ) * x ^ (p - 1 - 1) * (1 - x) ^ p -
          (p : ℝ) * x ^ (p - 1) * (1 - x) ^ (p - 1)) -
        (p : ℝ) * ((p : ℝ) * x ^ (p - 1) * (1 - x) ^ (p - 1) -
          ((p - 1 : ℕ) : ℝ) * x ^ p * (1 - x) ^ (p - 1 - 1))) x :=
    (((hasDerivAt_binom (a := p - 1) (b := p) (by omega) (by omega) x).const_mul (p : ℝ)).sub
      ((hasDerivAt_binom (a := p) (b := p - 1) (by omega) (by omega) x).const_mul
        (p : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [hd.deriv, show p - 1 - 1 = p - 2 by omega, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  ring

/-- Exact second spatial derivative of $y \mapsto y^4 (1 - y)^4$. -/
theorem iteratedDeriv_two_pow_four_mul_one_sub_pow_four (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ y ^ 4 * (1 - y) ^ 4) x =
      12 * x ^ 2 * (1 - x) ^ 4 - 32 * x ^ 3 * (1 - x) ^ 3 + 12 * x ^ 4 * (1 - x) ^ 2 := by
  rw [iteratedDeriv_two_binom_pow (by decide : 2 ≤ 4) x]; norm_num

/-- Exact fourth spatial derivative of $y \mapsto y^4 (1 - y)^4$. -/
theorem iteratedDeriv_four_pow_four_mul_one_sub_pow_four (x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ ↦ y ^ 4 * (1 - y) ^ 4) x =
      24 * (1 - x) ^ 4 - 384 * x * (1 - x) ^ 3 + 864 * x ^ 2 * (1 - x) ^ 2 -
        384 * x ^ 3 * (1 - x) + 24 * x ^ 4 := by
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ y ^ 4 * (1 - y) ^ 4) =
      fun y : ℝ ↦ (12 * (X : Polynomial ℝ) ^ 2 * (1 - X) ^ 4 -
        32 * X ^ 3 * (1 - X) ^ 3 + 12 * X ^ 4 * (1 - X) ^ 2).eval y :=
    funext fun y ↦ by rw [iteratedDeriv_two_pow_four_mul_one_sub_pow_four]; simp
  change iteratedDeriv (2 + 1 + 1) (fun y : ℝ ↦ y ^ 4 * (1 - y) ^ 4) x = _
  rw [iteratedDeriv_succ, iteratedDeriv_succ, hd2, deriv_poly_eval, deriv_poly_eval]
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_pow, derivative_X,
    derivative_one, derivative_zero, derivative_ofNat, derivative_C, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_one, eval_zero, eval_ofNat, eval_C]; ring

/-- Exact second spatial derivative of $y \mapsto y^{12} (1 - y)^{12}$. -/
theorem iteratedDeriv_two_pow_twelve_mul_one_sub_pow_twelve (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ y ^ 12 * (1 - y) ^ 12) x =
      132 * x ^ 10 * (1 - x) ^ 12 - 288 * x ^ 11 * (1 - x) ^ 11 +
        132 * x ^ 12 * (1 - x) ^ 10 := by
  rw [iteratedDeriv_two_binom_pow (by decide : 2 ≤ 12) x]; norm_num

/-- Homogeneous initial condition at $t = 0$ and homogeneous Dirichlet, Neumann, and Navier
second-derivative boundary conditions at $x \in \{0, 1\}$ for `example55ExactU` ($\alpha > 0$). -/
theorem example55ExactU_boundary_initial {α : ℝ} (hα : 0 < α) (x t : ℝ) :
    example55ExactU α x 0 = 0 ∧ example55ExactU α 0 t = 0 ∧ example55ExactU α 1 t = 0 ∧
      deriv (example55ExactU α · t) 0 = 0 ∧ deriv (example55ExactU α · t) 1 = 0 ∧
      iteratedDeriv 2 (example55ExactU α · t) 0 = 0 ∧
      iteratedDeriv 2 (example55ExactU α · t) 1 = 0 := by
  have hfun : (example55ExactU α · t) = fun y : ℝ ↦ t ^ (3 + α) * (y ^ 4 * (1 - y) ^ 4) :=
    funext fun y ↦ by simp [example55ExactU_apply, mul_comm]
  refine ⟨by simp [example55ExactU_apply, Real.zero_rpow (by linarith : 3 + α ≠ 0)],
    by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [hfun, deriv_const_mul_field, deriv_binom_pow (by decide : 1 ≤ 4)]; norm_num)
    | (rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_two_pow_four_mul_one_sub_pow_four]
       norm_num)

private lemma caputoDeriv_const_mul (α a c : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    caputoDeriv α a (fun s ↦ c * w s) t = c * caputoDeriv α a w t := by
  have hd : deriv (fun s ↦ c * w s) = c • deriv w :=
    funext fun s ↦ by rw [deriv_const_mul_field, Pi.smul_apply, smul_eq_mul]
  rw [caputoDeriv_def, caputoDeriv_def, hd, riemannLiouvilleIntegral_const_smul, smul_eq_mul]

/-- Exact analytical verification that $u(x, t) = x^4 (1 - x)^4 t^{3 + \alpha}$ satisfies the
time-fractional Cahn--Hilliard equation
$\partial_t^\alpha u = \kappa \partial_x^2 f(u) - \kappa \varepsilon^2 \partial_x^4 u + g(x, t)$
for all $0 < \alpha < 1$, $\kappa, \varepsilon, x \in \mathbb{R}$, and $t > 0$. -/
theorem example_5_5_exact_manufactured_solution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (κ ε x : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun s ↦ example55ExactU α x s) t =
      κ * iteratedDeriv 2 (fun y ↦ cahnHilliardReaction (example55ExactU α y t)) x -
        κ * ε ^ 2 * iteratedDeriv 4 (fun y ↦ example55ExactU α y t) x +
        example55SourceG α κ ε x t := by
  have hcap : caputoDeriv α 0 (fun s ↦ example55ExactU α x s) t =
      (Real.Gamma (4 + α) / Real.Gamma 4) * x ^ 4 * (1 - x) ^ 4 * t ^ 3 := by
    rw [show (fun s ↦ example55ExactU α x s) = fun s ↦ (x ^ 4 * (1 - x) ^ 4) * example51Func α s
      from funext fun s ↦ by simp [example55ExactU_apply, example51Func_apply, mul_assoc],
      caputoDeriv_const_mul, caputoDeriv_example51Func hα0 hα1 ht]; ring
  have ht_cube : (t ^ (3 + α)) ^ 3 = t ^ (9 + 3 * α) := by
    rw [← Real.rpow_natCast (t ^ (3 + α)) 3, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  have hspace_fu : (fun y ↦ cahnHilliardReaction (example55ExactU α y t)) =
      fun y : ℝ ↦ t ^ (9 + 3 * α) * (y ^ 12 * (1 - y) ^ 12) -
        t ^ (3 + α) * (y ^ 4 * (1 - y) ^ 4) :=
    funext fun y ↦ by rw [cahnHilliardReaction_apply, example55ExactU_apply, ← ht_cube]; ring
  have hcd12 : ContDiff ℝ 2 (fun y : ℝ ↦ t ^ (9 + 3 * α) * (y ^ 12 * (1 - y) ^ 12)) :=
    contDiff_const.mul ((contDiff_id.pow 12).mul ((contDiff_const.sub contDiff_id).pow 12))
  have hcd4 : ContDiff ℝ 2 (fun y : ℝ ↦ t ^ (3 + α) * (y ^ 4 * (1 - y) ^ 4)) :=
    contDiff_const.mul ((contDiff_id.pow 4).mul ((contDiff_const.sub contDiff_id).pow 4))
  have hd2_fu : iteratedDeriv 2 (fun y ↦ cahnHilliardReaction (example55ExactU α y t)) x =
      t ^ (9 + 3 * α) * (132 * x ^ 10 * (1 - x) ^ 12 - 288 * x ^ 11 * (1 - x) ^ 11 +
        132 * x ^ 12 * (1 - x) ^ 10) -
      t ^ (3 + α) * (12 * x ^ 2 * (1 - x) ^ 4 - 32 * x ^ 3 * (1 - x) ^ 3 +
        12 * x ^ 4 * (1 - x) ^ 2) := by
    rw [hspace_fu, iteratedDeriv_fun_sub hcd12.contDiffAt hcd4.contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_two_pow_twelve_mul_one_sub_pow_twelve,
      iteratedDeriv_two_pow_four_mul_one_sub_pow_four]
  have hd4_u : iteratedDeriv 4 (fun y ↦ example55ExactU α y t) x =
      t ^ (3 + α) * (24 * (1 - x) ^ 4 - 384 * x * (1 - x) ^ 3 +
        864 * x ^ 2 * (1 - x) ^ 2 - 384 * x ^ 3 * (1 - x) + 24 * x ^ 4) := by
    rw [show (fun y ↦ example55ExactU α y t) = fun y : ℝ ↦ t ^ (3 + α) * (y ^ 4 * (1 - y) ^ 4)
      from funext fun y ↦ by simp [example55ExactU_apply, mul_comm],
      iteratedDeriv_const_mul_field, iteratedDeriv_four_pow_four_mul_one_sub_pow_four]
  rw [hcap, hd2_fu, hd4_u, example55SourceG_def]; ring

end Papers.arxiv_2508_17178
