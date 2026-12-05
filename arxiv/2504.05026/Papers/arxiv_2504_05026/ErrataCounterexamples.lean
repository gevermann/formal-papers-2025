module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05026.MultilevelUNet
public import Papers.arxiv_2504_05026.ProjectedRichardson
public import Papers.arxiv_2504_05026.SobolevDomain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Counterexamples for Discrepancies in arXiv:2504.05026v1

This module formalizes compiling Lean 4 counterexamples on genuine real symmetric positive definite
matrices, real vectors, conforming Sobolev spaces, and CNN / U-Net architectures satisfying all
standing assumptions of Eigel–Heiß–Schütte (`arXiv:2504.05026v1`) for the mathematical
discrepancies identified in `main.tex`:

1. **Energy-norm non-expansiveness of componentwise obstacle projection**
   (`counterexample_energyNorm_max_contraction`): for a general real SPD stiffness matrix `A`,
   the componentwise projection `x ↦ obstacleProj φ x` is `1`-Lipschitz in the Euclidean `ℓ²` norm,
   not in the `A`-energy norm `‖z‖_A = √(z ⬝ᵥ (A *ᵥ z))`.
2. **Missing minimal eigenvalue factor in Richardson contraction**
   (`counterexample_subspace_contraction_missing_sigma_min`): for `0 < ω ≤ σ_max(A)⁻¹`, the
   `A`-energy contraction rate is `1 - ω * σ_min(A)`, not `1 - ω`.
3. **Reverse Poincaré squared gradient norm vs gradient norm and squared damping bound**
   (`counterexample_damping_bound_missing_square`, `counterexample_reverse_poincare_grad_sq`):
   since `σ_max(A) ≤ C_ub * C_Vh ^ 2`, the step size `ω = (C_ub * C_Vh)⁻¹` can exceed `σ_max(A)⁻¹`
   and fail to contract; moreover, literal Eq. `(2.4)` (`‖⟪∇ v_h, ∇ v_h⟫‖_{L^2} ≤ C_{V_h}
   ‖v_h‖_{L^2}`) fails for every constant `C_{V_h}` even on a 1D P1 subspace of `H^1_0((0,1)²)`.
4. **Sign typo in the ReLU decomposition of the obstacle**
   (`counterexample_max_identity_plus_sign` and `max_zero_sub_max_neg_zero`):
   `max φ 0 + max (-φ) 0 = |φ|`, whereas `max φ 0 - max (-φ) 0 = φ`.
5. **Zero-iteration / zero-level CNN & U-Net parameter bounds**
   (`counterexample_cnn_paramCount_zero_iter`, `counterexample_unet_paramCount_zero_iter`,
   `counterexample_unet_paramCount_zero_level`): every `Conv2DNet 4 1` and every channel-reducing
   `MultilevelUNet 4 1 n n n n` has `1 ≤ Ψ.paramCount`, refuting `Ψ.paramCount ≤ C * 0` at
   `m = 0` or `ℓ = 0` under 0-based indexing.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_05026

open Matrix

private lemma posDef_twoByTwo_offDiag :
    (Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]]).PosDef := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]]
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun z hz ↦ ?_
  have hquad : dotProduct z (A *ᵥ z) =
      (3 / 2 : ℝ) * (z 0 + z 1) ^ 2 + (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2) := by
    simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hzero
    apply hz
    ext i
    fin_cases i
    · exact hzero.1
    · exact hzero.2
  have hsum_pos : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hsq_nonneg : 0 ≤ (3 / 2 : ℝ) * (z 0 + z 1) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [star_trivial, hquad]
  linarith

private lemma posDef_oneByOne {c : ℝ} (hc : 0 < c) :
    (Matrix.of ![![c]]).PosDef := by
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![c]]
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun z hz ↦ ?_
  have hquad : dotProduct z (A *ᵥ z) = c * z 0 ^ 2 := by
    simp only [A, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    ring
  have hz0 : z 0 ≠ 0 := by
    intro h0
    apply hz
    ext i
    fin_cases i
    exact h0
  rw [star_trivial, hquad]
  exact mul_pos hc (sq_pos_of_ne_zero hz0)

private lemma maxEigenvalue_oneByOne (c : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![c]]
    have hsym : A.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
    hsym.maxEigenvalue = c := by
  intro A hsym
  have hv_ne : (![1] : Fin 1 → ℝ) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 0
    simp at h1
  have heig : A *ᵥ (![1] : Fin 1 → ℝ) = c • (![1] : Fin 1 → ℝ) := by
    ext i
    fin_cases i
    simp [A, mulVec, dotProduct]
  have hge : c ≤ hsym.maxEigenvalue :=
    (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2
  have hle : hsym.maxEigenvalue ≤ c := by
    refine hsym.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    simp only [A, dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    linarith [le_refl (x 0 * (c * x 0))]
  exact le_antisymm hle hge

/-- **Counterexample 1**: Componentwise projection `x ↦ max x φ` is not `1`-Lipschitz in the
`A`-energy norm `‖·‖_A` for general real symmetric positive definite stiffness matrices `A`.

With `A = [[2, 3/2], [3/2, 2]]` (`A.PosDef`), `φ = ![0, 0]`, `x = ![1, -1]`, and `y = ![0, 0]`,
we have `‖x - y‖_A ^ 2 = 1 < 2 = ‖obstacleProj φ x - obstacleProj φ y‖_A ^ 2`. -/
theorem counterexample_energyNorm_max_contraction :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x y φ : Fin 2 → ℝ),
      A.PosDef ∧
      discreteEnergyNorm A (x - y) ^ 2 = 1 ∧
      discreteEnergyNorm A (obstacleProj φ x - obstacleProj φ y) ^ 2 = 2 ∧
      ¬ (discreteEnergyNorm A (obstacleProj φ x - obstacleProj φ y) ≤
          discreteEnergyNorm A (x - y)) := by
  refine ⟨Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]], ![1, -1], ![0, 0], ![0, 0],
    posDef_twoByTwo_offDiag, ?_, ?_, ?_⟩
  · have hq : dotProduct ((![1, -1] : Fin 2 → ℝ) - ![0, 0])
        (Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]] *ᵥ
          ((![1, -1] : Fin 2 → ℝ) - ![0, 0])) = 1 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [discreteEnergyNorm_def, hq, Real.sq_sqrt (by norm_num)]
  · have hq : dotProduct
        (obstacleProj ![0, 0] (![1, -1] : Fin 2 → ℝ) - obstacleProj ![0, 0] ![0, 0])
        (Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]] *ᵥ
          (obstacleProj ![0, 0] (![1, -1] : Fin 2 → ℝ) - obstacleProj ![0, 0] ![0, 0])) = 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [discreteEnergyNorm_def, hq, Real.sq_sqrt (by norm_num)]
  · have hq1 : dotProduct ((![1, -1] : Fin 2 → ℝ) - ![0, 0])
        (Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]] *ᵥ
          ((![1, -1] : Fin 2 → ℝ) - ![0, 0])) = 1 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    have hq2 : dotProduct
        (obstacleProj ![0, 0] (![1, -1] : Fin 2 → ℝ) - obstacleProj ![0, 0] ![0, 0])
        (Matrix.of ![![(2 : ℝ), 3 / 2], ![3 / 2, 2]] *ᵥ
          (obstacleProj ![0, 0] (![1, -1] : Fin 2 → ℝ) - obstacleProj ![0, 0] ![0, 0])) = 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [discreteEnergyNorm_def, discreteEnergyNorm_def, hq1, hq2, Real.sqrt_one]
    intro hle
    have hsq : Real.sqrt 2 ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith

/-- **Counterexample 2**: For `0 < ω ≤ σ_max(A)⁻¹`, the `A`-energy contraction factor of
`I - ω • A` is `1 - ω * σ_min(A)`, not `1 - ω`.

With `A = ![![1 / 2]]` (`A.PosDef`, `σ_max(A) = 1 / 2`), `ω = 1 ≤ 2 = σ_max(A)⁻¹`, and `w = ![1]`,
we have `‖(1 - ω • A) *ᵥ w‖_A = (1 / 2) * ‖w‖_A > 0 = (1 - ω) * ‖w‖_A`. -/
theorem counterexample_subspace_contraction_missing_sigma_min :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef) (ω : ℝ) (w : Fin 1 → ℝ),
      w ≠ 0 ∧
      0 < ω ∧
      ω ≤ hA.isHermitian.isSymm.maxEigenvalue⁻¹ ∧
      discreteEnergyNorm A ((1 - ω • A) *ᵥ w) = (1 / 2) * discreteEnergyNorm A w ∧
      (1 - ω) * discreteEnergyNorm A w = 0 ∧
      ¬ (discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ≤ (1 - ω) * discreteEnergyNorm A w) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
  have hA : A.PosDef := posDef_oneByOne (by norm_num)
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 1 / 2 := maxEigenvalue_oneByOne (1 / 2)
  have hw_ne : (![1] : Fin 1 → ℝ) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 0
    simp at h1
  have hw_norm : discreteEnergyNorm A (![1] : Fin 1 → ℝ) = Real.sqrt (1 / 2) := by
    rw [discreteEnergyNorm_def]
    congr 1
    simp [A, dotProduct, mulVec]
  have hstep_norm : discreteEnergyNorm A ((1 - (1 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ)) =
      (1 / 2) * discreteEnergyNorm A (![1] : Fin 1 → ℝ) := by
    rw [hw_norm, discreteEnergyNorm_def]
    have hq : dotProduct ((1 - (1 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ))
        (A *ᵥ ((1 - (1 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ))) = (1 / 2) ^ 2 * (1 / 2) := by
      simp [A, dotProduct, mulVec]
      norm_num
    rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  refine ⟨A, hA, 1, ![1], hw_ne, by norm_num, ?_, hstep_norm, by ring, ?_⟩
  · rw [hmax]
    norm_num
  · rw [hstep_norm, hw_norm]
    have hpos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- **Counterexample 3**: Because `σ_max(A) ≤ C_ub * C_Vh ^ 2` scales quadratically in the
inverse Poincaré constant `C_Vh`, the damping parameter `ω = (C_ub * C_Vh)⁻¹` need not satisfy
`ω ≤ σ_max(A)⁻¹` and can fail to contract.

With `A = ![![9]]` (`A.PosDef`, `σ_max(A) = 9`), `C_ub = 1`, `C_Vh = 3`, `ω = (1 * 3)⁻¹ = 1 / 3`,
and `w = ![1]`, we have `¬ (ω ≤ σ_max(A)⁻¹)` and `‖(1 - ω • A) *ᵥ w‖_A = 2 * ‖w‖_A`. -/
theorem counterexample_damping_bound_missing_square :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef) (C_ub C_Vh ω : ℝ) (w : Fin 1 → ℝ),
      0 < C_ub ∧
      0 < C_Vh ∧
      hA.isHermitian.isSymm.maxEigenvalue ≤ C_ub * C_Vh ^ 2 ∧
      ω = (C_ub * C_Vh)⁻¹ ∧
      w ≠ 0 ∧
      ¬ (ω ≤ hA.isHermitian.isSymm.maxEigenvalue⁻¹) ∧
      discreteEnergyNorm A ((1 - ω • A) *ᵥ w) = 2 * discreteEnergyNorm A w ∧
      (1 - ω) * discreteEnergyNorm A w = (2 / 3) * discreteEnergyNorm A w ∧
      ¬ (discreteEnergyNorm A ((1 - ω • A) *ᵥ w) ≤ (1 - ω) * discreteEnergyNorm A w) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(9 : ℝ)]]
  have hA : A.PosDef := posDef_oneByOne (by norm_num)
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 9 := maxEigenvalue_oneByOne 9
  have hw_ne : (![1] : Fin 1 → ℝ) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 0
    simp at h1
  have hw_norm : discreteEnergyNorm A (![1] : Fin 1 → ℝ) = 3 := by
    rw [discreteEnergyNorm_def]
    have hq : dotProduct (![1] : Fin 1 → ℝ) (A *ᵥ (![1] : Fin 1 → ℝ)) = 3 ^ 2 := by
      simp [A, dotProduct, mulVec]
      norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]
  have hstep_norm : discreteEnergyNorm A ((1 - (1 / 3 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ)) =
      2 * discreteEnergyNorm A (![1] : Fin 1 → ℝ) := by
    rw [hw_norm, discreteEnergyNorm_def]
    have hq : dotProduct ((1 - (1 / 3 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ))
        (A *ᵥ ((1 - (1 / 3 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ))) = 6 ^ 2 := by
      simp [A, dotProduct, mulVec]
      norm_num
    rw [hq, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨A, hA, 1, 3, 1 / 3, ![1], by norm_num, by norm_num, ?_, by norm_num, hw_ne, ?_,
    ?_, ?_, ?_⟩
  · rw [hmax]
    norm_num
  · rw [hmax]
    norm_num
  · simpa [one_div] using hstep_norm
  · rw [hw_norm]
    norm_num
  · have hstep' : discreteEnergyNorm A ((1 - (3⁻¹ : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ)) = 6 := by
      have htmp : discreteEnergyNorm A ((1 - (1 / 3 : ℝ) • A) *ᵥ (![1] : Fin 1 → ℝ)) = 6 := by
        rw [hstep_norm, hw_norm]
        norm_num
      simpa [one_div] using htmp
    simp only [one_div, hstep', hw_norm]
    norm_num

/-- **Counterexample 4**: `max φ 0 + max (-φ) 0` equals `|φ|`, not `φ`; at `φ = -1` it evaluates
to `1 ≠ -1`. -/
theorem counterexample_max_identity_plus_sign :
    max (-1 : ℝ) 0 + max (-(-1 : ℝ)) 0 = 1 ∧
      max (-1 : ℝ) 0 + max (-(-1 : ℝ)) 0 ≠ (-1 : ℝ) := by
  norm_num

/-- The exact ReLU decomposition of a real scalar: `max φ 0 - max (-φ) 0 = φ`. -/
theorem max_zero_sub_max_neg_zero (φ : ℝ) :
    max φ 0 - max (-φ) 0 = φ := by
  rcases le_total 0 φ with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

section ReversePoincareAndParamCountCounterexamples

open MeasureTheory
open FiniteElement.TaylorHood (Vec2)

/-- **Counterexample 3b**: Literal Eq. `(2.4)` (`main.tex:117`),
`‖⟪∇ v_h, ∇ v_h⟫‖_{L^2(D)} ≤ C_{V_h} ‖v_h‖_{L^2(D)}`, fails for every constant `C_{V_h} : ℝ`
even on the 1-dimensional conforming P1 Dirichlet finite-element subspace
`V_h = span {courantHatW1p0}` on `D = (0, 1)²` (`unitSquareOpens2`), because the left-hand side
scales quadratically as `c ^ 2` while the right-hand side scales linearly as `c` under
`v_h = c • courantHatW1p0`. -/
theorem counterexample_reverse_poincare_grad_sq (C_Vh : ℝ) :
    ∃ (v : TauCeti.W1p0 volume unitSquareOpens2 2)
      (gradSq_v : Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2))),
      v ∈ Submodule.span ℝ {(courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2)} ∧
      ((gradSq_v : Vec2 → ℝ) =ᵐ[volume.restrict (unitSquareOpens2 : Set Vec2)]
        fun x ↦ inner ℝ
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x)) ∧
      ¬ (‖gradSq_v‖ ≤
          C_Vh * ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens2 2)‖) := by
  let val₀ : ℝ := ‖TauCeti.W1p.value (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2)‖
  let g₀ : ℝ := ‖gradSqNormLp_courantHatW1p0‖
  have hval₀_pos : 0 < val₀ := norm_value_courantHatW1p0_pos
  have hg₀_pos : 0 < g₀ := norm_gradSqNormLp_courantHatW1p0_pos
  let c : ℝ := (max C_Vh 0 * val₀ + 1) / g₀
  have hc_pos : 0 < c := by
    have hnum : 0 < max C_Vh 0 * val₀ + 1 := by positivity
    exact div_pos hnum hg₀_pos
  refine ⟨c • courantHatW1p0, c ^ 2 • gradSqNormLp_courantHatW1p0, ?_, ?_, ?_⟩
  · exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_singleton (courantHatW1p0 :
        TauCeti.W1p0 volume unitSquareOpens2 2)))
  · exact gradSqNormLp_smul_courantHatW1p0_ae c
  · have hval_smul : TauCeti.W1p.value
        ((c • courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2) :
          TauCeti.W1p volume unitSquareOpens2 2) =
        c • TauCeti.W1p.value (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) := by
      rw [Submodule.coe_smul, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    have hval_norm : ‖TauCeti.W1p.value
        ((c • courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2) :
          TauCeti.W1p volume unitSquareOpens2 2)‖ = c * val₀ := by
      rw [hval_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hgrad_norm : ‖(c ^ 2 • gradSqNormLp_courantHatW1p0 :
        Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2)))‖ = c ^ 2 * g₀ := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg c)]
    have hcg : c * g₀ = max C_Vh 0 * val₀ + 1 := div_mul_cancel₀ _ hg₀_pos.ne'
    have hbound : C_Vh * val₀ < c * g₀ := by
      have h1 : C_Vh * val₀ ≤ max C_Vh 0 * val₀ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hval₀_pos.le
      linarith
    have hstrict : C_Vh * (c * val₀) < c ^ 2 * g₀ := by
      have hmul := mul_lt_mul_of_pos_left hbound hc_pos
      calc
        C_Vh * (c * val₀) = c * (C_Vh * val₀) := by ring
        _ < c * (c * g₀) := hmul
        _ = c ^ 2 * g₀ := by ring
    rw [hval_norm, hgrad_norm]
    exact not_le_of_gt hstrict

/-- Every `Conv2DNet cIn cOut` with nonzero output channel count (`cOut ≠ 0`) has at least `1`
trainable parameter. -/
theorem one_le_conv2DNet_paramCount {cIn cOut : ℕ} (hcOut : cOut ≠ 0)
    (Ψ : Conv2DNet cIn cOut) : 1 ≤ Ψ.paramCount := by
  induction Ψ with
  | linear L =>
    rw [Conv2DNet.paramCount_linear, Conv2DLayer.paramCount_eq]
    omega
  | cons L rest ih =>
    rw [Conv2DNet.paramCount_cons]
    exact (ih hcOut).trans (Nat.le_add_left _ _)

/-- **Counterexample 5a (`m = 0` CNN parameter bound)**: Every `Conv2DNet 4 1` has at least `1`
trainable parameter (`one_le_conv2DNet_paramCount`), so no `Conv2DNet 4 1` satisfies
`Ψ.paramCount ≤ C * 0` for any `C : ℕ` (`Theorem \ref{theorem: CNN for richardson}` at
`m = 0`). -/
theorem counterexample_cnn_paramCount_zero_iter (C : ℕ) :
    ¬ ∃ Ψ : Conv2DNet 4 1, Ψ.paramCount ≤ C * 0 := by
  rintro ⟨Ψ, hΨ⟩
  have h1 : 1 ≤ Ψ.paramCount := one_le_conv2DNet_paramCount (by decide) Ψ
  omega

private lemma paramCount_eq_zero_imp_of_multilevelUNet :
    ∀ {cIn cOut hIn wIn hOut wOut : ℕ} (Ψ : MultilevelUNet cIn cOut hIn wIn hOut wOut),
      Ψ.paramCount = 0 → cOut = 0 ∨ (1 ≤ cIn ∧ cIn ≤ cOut)
  | _, _, _, _, _, _, .conv1 net, h0 => by
    by_contra! hne
    have h1 := one_le_conv2DNet_paramCount hne.1 net
    rw [MultilevelUNet.paramCount_conv1] at h0
    omega
  | _, _, _, _, _, _, .down3x3s2 layer, h0 => by
    rw [MultilevelUNet.paramCount_down3x3s2, Conv2DLayer.paramCount_eq] at h0
    omega
  | _, _, _, _, _, _, .up3x3s2 layer, h0 => by
    rw [MultilevelUNet.paramCount_up3x3s2, TransConv2DLayer.paramCount_eq] at h0
    omega
  | _, _, _, _, _, _, .comp g f, h0 => by
    rw [MultilevelUNet.paramCount_comp] at h0
    have hg0 : g.paramCount = 0 := by omega
    have hf0 : f.paramCount = 0 := by omega
    rcases paramCount_eq_zero_imp_of_multilevelUNet g hg0 with rfl | ⟨hm1, hmg⟩
    · exact Or.inl rfl
    · rcases paramCount_eq_zero_imp_of_multilevelUNet f hf0 with hmid0 | ⟨hi1, hif⟩
      · omega
      · exact Or.inr ⟨hi1, hif.trans hmg⟩
  | cIn, _, _, _, _, _, .skipConcat (cBranch := cBranch) branch, h0 => by
    rw [MultilevelUNet.paramCount_skipConcat] at h0
    rcases paramCount_eq_zero_imp_of_multilevelUNet branch h0 with hbr0 | ⟨hi1, _⟩
    · by_cases hcIn : cIn = 0
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, Nat.le_add_right cIn cBranch⟩
    · exact Or.inr ⟨hi1, Nat.le_add_right cIn cBranch⟩

/-- Every `MultilevelUNet` strictly reducing a positive output channel count (`cOut ≠ 0`,
`cOut < cIn`, such as `MultilevelUNet 4 1 n n n n`) has at least `1` trainable parameter. -/
theorem one_le_multilevelUNet_paramCount {cIn cOut hIn wIn hOut wOut : ℕ}
    (hcOut : cOut ≠ 0) (hlt : cOut < cIn)
    (Ψ : MultilevelUNet cIn cOut hIn wIn hOut wOut) : 1 ≤ Ψ.paramCount := by
  by_contra! h0
  have hzero : Ψ.paramCount = 0 := by omega
  rcases paramCount_eq_zero_imp_of_multilevelUNet Ψ hzero with rfl | ⟨_, hle⟩
  · exact hcOut rfl
  · omega

/-- **Counterexample 5b (`m = 0` U-Net parameter bound)**: Every `MultilevelUNet 4 1 n n n n`
has at least `1` trainable parameter (`one_le_multilevelUNet_paramCount`), so no
`MultilevelUNet 4 1 n n n n` satisfies `Ψ.paramCount ≤ C * 0 * ℓ_factor` for any
`C, n, ℓ_factor : ℕ` (`Remark \ref{theorem: CNN for V-Cycle}` at `m = 0`). -/
theorem counterexample_unet_paramCount_zero_iter (C n ℓ_factor : ℕ) :
    ¬ ∃ Ψ : MultilevelUNet 4 1 n n n n, Ψ.paramCount ≤ C * 0 * ℓ_factor := by
  rintro ⟨Ψ, hΨ⟩
  have h1 : 1 ≤ Ψ.paramCount := one_le_multilevelUNet_paramCount (by decide) (by decide) Ψ
  omega

/-- **Counterexample 5c (`ℓ = 0` U-Net parameter bound)**: With 0-based level index `ℓ = 0`
(instead of `ℓ + 1`), `C * m * 0 = 0` cannot bound `Ψ.paramCount` for any
`Ψ : MultilevelUNet 4 1 n n n n`, since `1 ≤ Ψ.paramCount`. -/
theorem counterexample_unet_paramCount_zero_level (C m n : ℕ) :
    ¬ ∃ Ψ : MultilevelUNet 4 1 n n n n, Ψ.paramCount ≤ C * m * 0 := by
  rintro ⟨Ψ, hΨ⟩
  have h1 : 1 ≤ Ψ.paramCount := one_le_multilevelUNet_paramCount (by decide) (by decide) Ψ
  omega

end ReversePoincareAndParamCountCounterexamples

end Papers.arxiv_2504_05026
