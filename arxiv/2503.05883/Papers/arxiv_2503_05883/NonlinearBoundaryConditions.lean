module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Open Boundary Conditions
   for Nonlinear Initial Boundary Value Problems", arXiv:2503.05883v1,
   https://arxiv.org/abs/2503.05883v1, DOI: https://doi.org/10.1016/j.jcp.2025.113909. Original
   paper copyright (c) 2025 Jan Nordström (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2503_05883.CharacteristicSplitting
public import Papers.arxiv_2503_05883.EnergyRate

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Simplified Nonlinear Open Boundary Conditions, Schur Stability, and IBVP Energy Bounds

This module formalizes the simplified nonlinear characteristic boundary condition procedure,
contraction and Schur-complement stability conditions, pointwise quadratic boundary estimates, and
continuous inviscid initial-boundary value problem (IBVP) energy-rate bounds of Jan Nordström,
*Open Boundary Conditions for Nonlinear Initial Boundary Value Problems* (`arXiv:2503.05883`),
under standard Lean axioms:

1. **Previous vs. simplified characteristic boundary operators and lifting penalties**:
   defines the polymorphic characteristic boundary residual $(A^- - R A^+) u - S g$
   (`Matrix.charBoundaryResidual`) and scaled boundary operator $B = S^{-1}(A^- - R A^+)$
   (`Matrix.scaledCharBoundaryMatrix`), proves their equivalence when $S$ is invertible, identifies
   them with the previous characteristic-variable formulation in reduced (`Matrix.PosIndex` /
   `Matrix.NegIndex`) and full coordinates, and proves that the three-parameter lifting penalty
   $\tilde{\Sigma} = 2 (I^- T^{-1})^{\mathrm{T}} \Sigma S$ (`Matrix.prevPenaltyMatrix`) collapses
   at $\Sigma = \sqrt{|\Lambda^-|}$ to $\tilde{\Sigma} = 2 (A^-)^{\mathrm{T}} S$
   (`Matrix.charPenaltyMatrix`, `Matrix.charPenaltyVector`).
2. **Contraction condition, Neumann series, and inhomogeneous Schur complement**:
   proves symmetry of $I - R^{\mathrm{T}} R$, positive semidefiniteness of $R^{\mathrm{T}} R$,
   summability of $\sum_{k=0}^\infty (R^{\mathrm{T}} R)^k$, and the Neumann-series identity
   $(I - R^{\mathrm{T}} R)^{-1} = \sum_{k=0}^\infty (R^{\mathrm{T}} R)^k$ when
   $I - R^{\mathrm{T}} R$ is positive definite, and characterizes positive semidefiniteness of the
   inhomogeneous boundary block matrix (`Matrix.inhomogBoundaryBlock`) via its Schur complement
   (`Matrix.inhomogSchurComplement`).
3. **Pointwise quadratic boundary identities and estimates**:
   proves exact completions of squares and lower bounds for all four boundary regimes—strong
   homogeneous, strong inhomogeneous, weak homogeneous, and weak inhomogeneous—both for general
   difference-of-squares splittings $v^{\mathrm{T}} \tilde{A} v = \|A^+ v\|^2 - \|A^- v\|^2$ and
   specialized to invertible congruence diagonalizations $T^{\mathrm{T}} \tilde{A} T =
   \mathrm{diag}(d)$ in reduced and full characteristic factors.
4. **Continuous nonlinear IBVP energy-rate estimates on bounded Lipschitz domains**:
   establishes reusable boundary-lower-bound-to-energy-rate theorems for strong and weakly lifted
   viscous/inviscid IBVPs on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^k$, and derives
   all four continuous inviscid ($\varepsilon = 0$) nonlinear IBVP energy-rate bounds on the
   reduced boundary with respect to $\mu_{\mathrm{HE}}^{k-1}$.
5. **Non-vacuity and hypothesis-sharpness witnesses**:
   constructs explicit `Fin 2` witnesses confirming joint satisfiability of the strict contraction
   and Schur-complement conditions with nonzero $R$ and invertible $S$, alongside counterexamples
   demonstrating sharpness of both conditions.

## Main declarations

* **Characteristic boundary operators and penalties**:
  `Matrix.charBoundaryResidual`, `Matrix.charBoundaryResidual_def`,
  `Matrix.charBoundaryResidual_apply`, `Matrix.charBoundaryResidual_zero_right`,
  `Matrix.charBoundaryResidual_zero_left`, `Matrix.charBoundaryResidual_eq_sub`,
  `Matrix.charBoundaryResidual_eq_zero_iff`, `Matrix.scaledCharBoundaryMatrix`,
  `Matrix.scaledCharBoundaryMatrix_def`, `Matrix.scaledCharBoundaryMatrix_apply`,
  `Matrix.scaledCharBoundaryMatrix_one`, `Matrix.mul_scaledCharBoundaryMatrix`,
  `Matrix.mulVec_scaledCharBoundaryMatrix_sub_eq`,
  `Matrix.scaledCharBoundaryMatrix_mulVec_sub_eq_zero_iff`,
  `Matrix.prevReducedCharBoundaryResidual_eq_charBoundaryResidual`,
  `Matrix.prevCharBoundaryResidual_eq_charBoundaryResidual`,
  `Matrix.prevPenaltyMatrix`, `Matrix.prevPenaltyMatrix_def`, `Matrix.prevPenaltyMatrix_apply`,
  `Matrix.prevPenaltyMatrix_mulVec_scaledCharBoundaryMatrix_sub`,
  `Matrix.charPenaltyMatrix`, `Matrix.charPenaltyMatrix_def`, `Matrix.charPenaltyMatrix_apply`,
  `Matrix.charPenaltyMatrix_zero_left`, `Matrix.charPenaltyMatrix_zero_right`,
  `Matrix.charPenaltyMatrix_one`, `Matrix.charPenaltyVector`, `Matrix.charPenaltyVector_def`,
  `Matrix.charPenaltyVector_apply`, `Matrix.charPenaltyVector_zero_right`,
  `Matrix.charPenaltyVector_of_charBoundaryResidual_eq_zero`,
  `Matrix.prevPenaltyMatrix_sqrtAbsReducedNegDiag_eq_charPenaltyMatrix`,
  `Matrix.two_smul_transpose_inv_mul_sqrtAbsNegDiag_mul_eq_charPenaltyMatrix`,
  `Matrix.charPenaltyMatrix_mulVec_scaledCharBoundaryMatrix_sub`.
* **Contraction, Neumann series, and Schur complement**:
  `Matrix.isSymm_one_sub_transpose_mul_self`, `Matrix.posSemidef_transpose_mul_self`,
  `Matrix.isUnit_one_sub_transpose_mul_self_of_posDef`, `Matrix.summable_pow_transpose_mul_self`,
  `Matrix.inv_one_sub_transpose_mul_self`, `Matrix.inhomogBoundaryBlock`,
  `Matrix.inhomogBoundaryBlock_def`, `Matrix.isSymm_inhomogBoundaryBlock`,
  `Matrix.inhomogSchurComplement`, `Matrix.inhomogSchurComplement_def`,
  `Matrix.inhomogSchurComplement_zero_right`, `Matrix.isSymm_inhomogSchurComplement`,
  `Matrix.inhomogSchurComplement_eq_tsum`, `Matrix.posSemidef_inhomogBoundaryBlock_iff`,
  `Matrix.dotProduct_inhomogBoundaryBlock_mulVec`.
* **Pointwise boundary quadratic identities and estimates**:
  `Matrix.strong_homog_boundary_eq_of_sub_mulVec_eq_zero`,
  `Matrix.strong_homog_boundary_eq`, `Matrix.strong_homog_boundary_nonneg`,
  `Matrix.strong_inhomog_boundary_eq`, `Matrix.strong_inhomog_boundary_ge_neg`,
  `Matrix.weak_homog_boundary_eq`, `Matrix.weak_homog_boundary_nonneg`,
  `Matrix.weak_inhomog_boundary_eq`, `Matrix.weak_inhomog_boundary_ge_neg`,
  `Matrix.strong_homog_reducedCongrDiag_nonneg`, `Matrix.strong_inhomog_reducedCongrDiag_ge_neg`,
  `Matrix.weak_homog_reducedCongrDiag_nonneg`, `Matrix.weak_inhomog_reducedCongrDiag_ge_neg`,
  `Matrix.strong_homog_congrDiag_nonneg`, `Matrix.strong_inhomog_congrDiag_ge_neg`,
  `Matrix.weak_homog_congrDiag_nonneg`, `Matrix.weak_inhomog_congrDiag_ge_neg`.
* **Continuous IBVP energy-rate bounds**:
  `PDE.half_deriv_energyNormSq_nonpos_of_boundary_nonneg`,
  `PDE.half_deriv_energyNormSq_le_boundary_data_of_ge_neg`,
  `PDE.lifted_half_deriv_energyNormSq_le_neg_boundary`,
  `PDE.lifted_half_deriv_energyNormSq_nonpos_of_boundary_nonneg`,
  `PDE.lifted_half_deriv_energyNormSq_le_boundary_data_of_ge_neg`,
  `PDE.inviscid_strong_homog_energy_rate_nonpos`,
  `PDE.inviscid_strong_inhomog_energy_rate_le_data`,
  `PDE.inviscid_weak_homog_energy_rate_nonpos`,
  `PDE.inviscid_weak_inhomog_energy_rate_le_data`.
* **Non-vacuity and sharpness witnesses**:
  `Matrix.exists_nonzero_posDef_and_inhomogSchurComplement_posSemidef_fin_two`,
  `Matrix.exists_strong_homog_neg_of_not_posSemidef_fin_two`,
  `Matrix.exists_strong_inhomog_lt_neg_of_not_posSemidef_schur_fin_two`.

## Source correspondence

Corresponds to `Note_BC_CFD_V6.tex`, Section 3
(`\label{nonlinear_BC_char}`, lines 225–366):
* Equations (3.1), (3.3), (3.5), (3.6) (`\label{Gen_BC_form}`, `\label{Pen_term_Gen_BC_form}`,
  `\label{Gen_BC_form_simp}`, `\label{Pen_term_Gen_BC_form_simp}`, lines 234–296) and Remark 3.1
  (`\label{simplified}`, lines 298–300):
  `Matrix.charBoundaryResidual`, `Matrix.scaledCharBoundaryMatrix`,
  `Matrix.scaledCharBoundaryMatrix_mulVec_sub_eq_zero_iff`,
  `Matrix.prevReducedCharBoundaryResidual_eq_charBoundaryResidual`,
  `Matrix.prevCharBoundaryResidual_eq_charBoundaryResidual`, `Matrix.prevPenaltyMatrix`,
  `Matrix.prevPenaltyMatrix_mulVec_scaledCharBoundaryMatrix_sub`, `Matrix.charPenaltyMatrix`,
  `Matrix.charPenaltyVector`, `Matrix.prevPenaltyMatrix_sqrtAbsReducedNegDiag_eq_charPenaltyMatrix`,
  `Matrix.two_smul_transpose_inv_mul_sqrtAbsNegDiag_mul_eq_charPenaltyMatrix`,
  `Matrix.charPenaltyMatrix_mulVec_scaledCharBoundaryMatrix_sub`.
* Lemma 3.2 (`\label{lemma:GenBC}`, lines 307–351), Equations (3.7)–(3.8)
  (`\label{R_condition}`, `\label{S_condition}`, lines 316–326), and Remark 3.3
  (`\label{explain_notation_nonstadard}`, lines 335–339):
  `Matrix.isSymm_one_sub_transpose_mul_self`, `Matrix.posSemidef_transpose_mul_self`,
  `Matrix.summable_pow_transpose_mul_self`, `Matrix.inv_one_sub_transpose_mul_self`,
  `Matrix.inhomogBoundaryBlock`, `Matrix.inhomogSchurComplement`,
  `Matrix.inhomogSchurComplement_eq_tsum`, `Matrix.posSemidef_inhomogBoundaryBlock_iff`,
  `Matrix.strong_homog_boundary_eq`, `Matrix.strong_homog_boundary_nonneg`,
  `Matrix.strong_inhomog_boundary_eq`, `Matrix.strong_inhomog_boundary_ge_neg`,
  `Matrix.weak_homog_boundary_eq`, `Matrix.weak_homog_boundary_nonneg`,
  `Matrix.weak_inhomog_boundary_eq`, `Matrix.weak_inhomog_boundary_ge_neg`,
  `Matrix.strong_homog_reducedCongrDiag_nonneg`, `Matrix.strong_inhomog_reducedCongrDiag_ge_neg`,
  `Matrix.weak_homog_reducedCongrDiag_nonneg`, `Matrix.weak_inhomog_reducedCongrDiag_ge_neg`,
  `Matrix.strong_homog_congrDiag_nonneg`, `Matrix.strong_inhomog_congrDiag_ge_neg`,
  `Matrix.weak_homog_congrDiag_nonneg`, `Matrix.weak_inhomog_congrDiag_ge_neg`,
  `PDE.inviscid_strong_homog_energy_rate_nonpos`,
  `PDE.inviscid_strong_inhomog_energy_rate_le_data`,
  `PDE.inviscid_weak_homog_energy_rate_nonpos`,
  `PDE.inviscid_weak_inhomog_energy_rate_le_data`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ComplexOrder ContDiff ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2503_05883

section

open Matrix

/-! ### 1. Previous vs. Simplified Characteristic Boundary Operators and Penalties -/

section BoundaryOperators

variable {α ν μ κ : Type*}

/-- Unscaled characteristic boundary residual $(A^- - R A^+) u - S g$, polymorphic over state index
$\alpha$, outgoing characteristic index $\nu$, ingoing characteristic index $\mu$, and external data
index $\kappa$. -/
def charBoundaryResidual [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) : μ → ℝ :=
  (A_neg - R * A_pos) *ᵥ u - S *ᵥ g

/-- Definitional unfolding of `Matrix.charBoundaryResidual`. -/
theorem charBoundaryResidual_def [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) :
    charBoundaryResidual A_pos A_neg R S u g = (A_neg - R * A_pos) *ᵥ u - S *ᵥ g := by rfl

@[simp, grind =]
theorem charBoundaryResidual_apply [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) (i : μ) :
    charBoundaryResidual A_pos A_neg R S u g i =
      ((A_neg - R * A_pos) *ᵥ u) i - (S *ᵥ g) i := by rfl

@[simp, grind =]
theorem charBoundaryResidual_zero_right [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) :
    charBoundaryResidual A_pos A_neg R S u 0 = (A_neg - R * A_pos) *ᵥ u := by
  simp [charBoundaryResidual_def]

@[simp, grind =]
theorem charBoundaryResidual_zero_left [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (g : κ → ℝ) :
    charBoundaryResidual A_pos A_neg R S 0 g = -(S *ᵥ g) := by
  simp [charBoundaryResidual_def]

/-- Expansion of `Matrix.charBoundaryResidual` in terms of $A^- u$, $R (A^+ u)$, and $S g$. -/
theorem charBoundaryResidual_eq_sub [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) :
    charBoundaryResidual A_pos A_neg R S u g =
      A_neg *ᵥ u - R *ᵥ (A_pos *ᵥ u) - S *ᵥ g := by
  rw [charBoundaryResidual_def, sub_mulVec, mulVec_mulVec]

/-- Vanishing of `Matrix.charBoundaryResidual` is equivalent to $(A^- - R A^+) u = S g$. -/
theorem charBoundaryResidual_eq_zero_iff [Fintype α] [Fintype ν] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) :
    charBoundaryResidual A_pos A_neg R S u g = 0 ↔ (A_neg - R * A_pos) *ᵥ u = S *ᵥ g :=
  sub_eq_zero

/-- Scaled characteristic boundary operator $B = S^{-1}(A^- - R A^+)$ acting directly on the state
vector $u$. -/
def scaledCharBoundaryMatrix [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ μ ℝ) : Matrix μ α ℝ :=
  S⁻¹ * (A_neg - R * A_pos)

/-- Definitional unfolding of `Matrix.scaledCharBoundaryMatrix`. -/
theorem scaledCharBoundaryMatrix_def [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ μ ℝ) :
    scaledCharBoundaryMatrix A_pos A_neg R S = S⁻¹ * (A_neg - R * A_pos) := by rfl

@[simp, grind =]
theorem scaledCharBoundaryMatrix_apply [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ μ ℝ) (i : μ) (j : α) :
    scaledCharBoundaryMatrix A_pos A_neg R S i j = (S⁻¹ * (A_neg - R * A_pos)) i j := by rfl

@[simp]
theorem scaledCharBoundaryMatrix_one [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ) (R : Matrix μ ν ℝ) :
    scaledCharBoundaryMatrix A_pos A_neg R 1 = A_neg - R * A_pos := by
  simp [scaledCharBoundaryMatrix_def]

/-- Left-multiplying `Matrix.scaledCharBoundaryMatrix` by an invertible scaling matrix $S$ recovers
$A^- - R A^+$. -/
theorem mul_scaledCharBoundaryMatrix [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) {S : Matrix μ μ ℝ} (hS : IsUnit S) :
    S * scaledCharBoundaryMatrix A_pos A_neg R S = A_neg - R * A_pos := by
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  rw [scaledCharBoundaryMatrix_def, ← Matrix.mul_assoc, mul_nonsing_inv S hdet, Matrix.one_mul]

/-- Left-multiplying the scaled boundary residual $B u - g$ by an invertible scaling matrix $S$
recovers `Matrix.charBoundaryResidual`. -/
theorem mulVec_scaledCharBoundaryMatrix_sub_eq [Fintype α] [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) {S : Matrix μ μ ℝ} (hS : IsUnit S) (u : α → ℝ) (g : μ → ℝ) :
    S *ᵥ (scaledCharBoundaryMatrix A_pos A_neg R S *ᵥ u - g) =
      charBoundaryResidual A_pos A_neg R S u g := by
  rw [mulVec_sub, mulVec_mulVec, mul_scaledCharBoundaryMatrix A_pos A_neg R hS,
    charBoundaryResidual_def]

/-- When the scaling matrix $S$ is invertible, the scaled boundary condition
$S^{-1}(A^- - R A^+) u - g = 0$ is equivalent to $(A^- - R A^+) u - S g = 0$. -/
theorem scaledCharBoundaryMatrix_mulVec_sub_eq_zero_iff
    [Fintype α] [Fintype ν] [Fintype μ] [DecidableEq μ]
    {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ μ ℝ} (hS : IsUnit S) (u : α → ℝ) (g : μ → ℝ) :
    scaledCharBoundaryMatrix A_pos A_neg R S *ᵥ u - g = 0 ↔
      charBoundaryResidual A_pos A_neg R S u g = 0 := by
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mulVec_scaledCharBoundaryMatrix_sub_eq A_pos A_neg R hS u g, h, mulVec_zero]
  · have hinv := congrArg (S⁻¹ *ᵥ ·)
      ((mulVec_scaledCharBoundaryMatrix_sub_eq A_pos A_neg R hS u g).trans h)
    simpa only [mulVec_mulVec, nonsing_inv_mul S hdet, one_mulVec, mulVec_zero] using hinv

/-- Identity of the reduced characteristic-variable residual
$\sqrt{|\Lambda_{\mathrm{red}}^-|} W^- - R \sqrt{\Lambda_{\mathrm{red}}^+} W^+ - S g$
(with $W^+ = I^+ T^{-1} u$, $W^- = I^- T^{-1} u$) and the simplified residual in terms of
`Matrix.reducedPosCharFactor` and `Matrix.reducedNegCharFactor`. -/
theorem prevReducedCharBoundaryResidual_eq_charBoundaryResidual
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (R : Matrix (NegIndex d) (PosIndex d) ℝ) (S : Matrix (NegIndex d) κ ℝ)
    (u : ι → ℝ) (g : κ → ℝ) :
    sqrtAbsReducedNegDiag d *ᵥ (negProj d *ᵥ (T⁻¹ *ᵥ u)) -
        R *ᵥ (sqrtReducedPosDiag d *ᵥ (posProj d *ᵥ (T⁻¹ *ᵥ u))) - S *ᵥ g =
      charBoundaryResidual (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S u g := by
  rw [← reducedNegCharFactor_mulVec, ← reducedPosCharFactor_mulVec, charBoundaryResidual_eq_sub]

/-- Identity of the full characteristic-variable residual
$\sqrt{|\Lambda^-|} W - R_{\mathrm{full}} \sqrt{\Lambda^+} W - S_{\mathrm{full}} g$
(with $W = T^{-1} u$) and the simplified residual in terms of `Matrix.posCharFactor` and
`Matrix.negCharFactor`. -/
theorem prevCharBoundaryResidual_eq_charBoundaryResidual
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (R_full : Matrix ι ι ℝ) (S_full : Matrix ι κ ℝ) (u : ι → ℝ) (g : κ → ℝ) :
    sqrtAbsNegDiag d *ᵥ (T⁻¹ *ᵥ u) -
        R_full *ᵥ (sqrtPosDiag d *ᵥ (T⁻¹ *ᵥ u)) - S_full *ᵥ g =
      charBoundaryResidual (posCharFactor d T) (negCharFactor d T) R_full S_full u g := by
  rw [← negCharFactor_mulVec, ← posCharFactor_mulVec, charBoundaryResidual_eq_sub]

/-- Previous three-parameter lifting penalty matrix
$\tilde{\Sigma} = 2 (I^- T^{-1})^{\mathrm{T}} \Sigma S$ parametrized by $(R, S, \Sigma)$ in
reduced characteristic coordinates. -/
def prevPenaltyMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (SigmaMat S : Matrix (NegIndex d) (NegIndex d) ℝ) : Matrix ι (NegIndex d) ℝ :=
  (2 : ℝ) • ((negProj d * T⁻¹)ᵀ * SigmaMat * S)

/-- Definitional unfolding of `Matrix.prevPenaltyMatrix`. -/
theorem prevPenaltyMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (SigmaMat S : Matrix (NegIndex d) (NegIndex d) ℝ) :
    prevPenaltyMatrix d T SigmaMat S = (2 : ℝ) • ((negProj d * T⁻¹)ᵀ * SigmaMat * S) := by rfl

@[simp, grind =]
theorem prevPenaltyMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T : Matrix ι ι ℝ)
    (SigmaMat S : Matrix (NegIndex d) (NegIndex d) ℝ) (i : ι) (j : NegIndex d) :
    prevPenaltyMatrix d T SigmaMat S i j = 2 * (((negProj d * T⁻¹)ᵀ * SigmaMat * S) i j) := by
  simp [prevPenaltyMatrix_def]

/-- When $S$ is invertible, applying `Matrix.prevPenaltyMatrix` to the scaled boundary residual
$B u - g$ cancels $S$ against $S^{-1}$, yielding
$2 (I^- T^{-1})^{\mathrm{T}} \Sigma ((A_{\mathrm{red}}^- - R A_{\mathrm{red}}^+) u - S g)$. -/
theorem prevPenaltyMatrix_mulVec_scaledCharBoundaryMatrix_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T : Matrix ι ι ℝ) (R : Matrix (NegIndex d) (PosIndex d) ℝ)
    (SigmaMat : Matrix (NegIndex d) (NegIndex d) ℝ)
    {S : Matrix (NegIndex d) (NegIndex d) ℝ} (hS : IsUnit S)
    (u : ι → ℝ) (g : NegIndex d → ℝ) :
    prevPenaltyMatrix d T SigmaMat S *ᵥ
        (scaledCharBoundaryMatrix
          (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S *ᵥ u - g) =
      (2 : ℝ) • (((negProj d * T⁻¹)ᵀ * SigmaMat) *ᵥ
        charBoundaryResidual (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S u g) := by
  rw [prevPenaltyMatrix_def, smul_mulVec, ← mulVec_mulVec,
    mulVec_scaledCharBoundaryMatrix_sub_eq _ _ R hS]

/-- Simplified lifting penalty matrix $\tilde{\Sigma} = 2 (A^-)^{\mathrm{T}} S$ eliminating the
separate $\Sigma$ matrix parameter. -/
def charPenaltyMatrix [Fintype μ]
    (A_neg : Matrix μ α ℝ) (S : Matrix μ μ ℝ) : Matrix α μ ℝ :=
  (2 : ℝ) • (A_negᵀ * S)

/-- Definitional unfolding of `Matrix.charPenaltyMatrix`. -/
theorem charPenaltyMatrix_def [Fintype μ]
    (A_neg : Matrix μ α ℝ) (S : Matrix μ μ ℝ) :
    charPenaltyMatrix A_neg S = (2 : ℝ) • (A_negᵀ * S) := by rfl

@[simp, grind =]
theorem charPenaltyMatrix_apply [Fintype μ]
    (A_neg : Matrix μ α ℝ) (S : Matrix μ μ ℝ) (i : α) (j : μ) :
    charPenaltyMatrix A_neg S i j = 2 * (A_negᵀ * S) i j := by
  simp [charPenaltyMatrix_def]

@[simp, grind =]
theorem charPenaltyMatrix_zero_left [Fintype μ] (S : Matrix μ μ ℝ) :
    charPenaltyMatrix (0 : Matrix μ α ℝ) S = 0 := by simp [charPenaltyMatrix_def]

@[simp, grind =]
theorem charPenaltyMatrix_zero_right [Fintype μ] (A_neg : Matrix μ α ℝ) :
    charPenaltyMatrix A_neg (0 : Matrix μ μ ℝ) = 0 := by simp [charPenaltyMatrix_def]

@[simp]
theorem charPenaltyMatrix_one [Fintype μ] [DecidableEq μ] (A_neg : Matrix μ α ℝ) :
    charPenaltyMatrix A_neg 1 = (2 : ℝ) • A_negᵀ := by simp [charPenaltyMatrix_def]

/-- Simplified boundary penalty vector $2 (A^-)^{\mathrm{T}} ((A^- - R A^+) u - S g)$ entering the
surface lifting operator. -/
def charPenaltyVector [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) : α → ℝ :=
  (2 : ℝ) • (A_negᵀ *ᵥ charBoundaryResidual A_pos A_neg R S u g)

/-- Definitional unfolding of `Matrix.charPenaltyVector`. -/
theorem charPenaltyVector_def [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) :
    charPenaltyVector A_pos A_neg R S u g =
      (2 : ℝ) • (A_negᵀ *ᵥ charBoundaryResidual A_pos A_neg R S u g) := by rfl

@[simp, grind =]
theorem charPenaltyVector_apply [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) (i : α) :
    charPenaltyVector A_pos A_neg R S u g i =
      2 * (A_negᵀ *ᵥ charBoundaryResidual A_pos A_neg R S u g) i := by
  simp [charPenaltyVector_def]

@[simp, grind =]
theorem charPenaltyVector_zero_right [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) :
    charPenaltyVector A_pos A_neg R S u 0 =
      (2 : ℝ) • (A_negᵀ *ᵥ ((A_neg - R * A_pos) *ᵥ u)) := by
  simp [charPenaltyVector_def]

/-- When `Matrix.charBoundaryResidual` vanishes, `Matrix.charPenaltyVector` vanishes identically. -/
theorem charPenaltyVector_of_charBoundaryResidual_eq_zero
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ]
    {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ} {u : α → ℝ} {g : κ → ℝ}
    (h : charBoundaryResidual A_pos A_neg R S u g = 0) :
    charPenaltyVector A_pos A_neg R S u g = 0 := by
  rw [charPenaltyVector_def, h, mulVec_zero, smul_zero]

/-- Specializing the previous penalty parameter $\Sigma$ to $\sqrt{|\Lambda_{\mathrm{red}}^-|}$
collapses `Matrix.prevPenaltyMatrix` identically to `Matrix.charPenaltyMatrix` for
`Matrix.reducedNegCharFactor`. -/
theorem prevPenaltyMatrix_sqrtAbsReducedNegDiag_eq_charPenaltyMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (T : Matrix ι ι ℝ) (S : Matrix (NegIndex d) (NegIndex d) ℝ) :
    prevPenaltyMatrix d T (sqrtAbsReducedNegDiag d) S =
      charPenaltyMatrix (reducedNegCharFactor d T) S := by
  rw [prevPenaltyMatrix_def, charPenaltyMatrix_def,
    transpose_negProj_mul_inv_mul_sqrtAbsReducedNegDiag]

/-- Full-coordinate penalty-matrix simplification
$2 (T^{-1})^{\mathrm{T}} \sqrt{|\Lambda^-|} S = 2 (A^-)^{\mathrm{T}} S$. -/
theorem two_smul_transpose_inv_mul_sqrtAbsNegDiag_mul_eq_charPenaltyMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (T S : Matrix ι ι ℝ) :
    (2 : ℝ) • ((T⁻¹)ᵀ * sqrtAbsNegDiag d * S) =
      charPenaltyMatrix (negCharFactor d T) S := by
  rw [charPenaltyMatrix_def, transpose_inv_mul_sqrtAbsNegDiag]

/-- When $S$ is invertible, applying `Matrix.charPenaltyMatrix` to the scaled boundary residual
$B u - g$ yields `Matrix.charPenaltyVector` directly without forming $S^{-1}$. -/
theorem charPenaltyMatrix_mulVec_scaledCharBoundaryMatrix_sub
    [Fintype α] [Fintype ν] [Fintype μ] [DecidableEq μ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) {S : Matrix μ μ ℝ} (hS : IsUnit S) (u : α → ℝ) (g : μ → ℝ) :
    charPenaltyMatrix A_neg S *ᵥ (scaledCharBoundaryMatrix A_pos A_neg R S *ᵥ u - g) =
      charPenaltyVector A_pos A_neg R S u g := by
  rw [charPenaltyMatrix_def, smul_mulVec, ← mulVec_mulVec,
    mulVec_scaledCharBoundaryMatrix_sub_eq A_pos A_neg R hS, ← charPenaltyVector_def]

end BoundaryOperators

/-! ### 2. Strict Contraction, Neumann Series, and Inhomogeneous Schur Complement -/

section ContractionAndSchur

/-- For any rectangular real matrix $R$, $I - R^{\mathrm{T}} R$ is symmetric. -/
theorem isSymm_one_sub_transpose_mul_self {μ ν : Type*} [Fintype μ] [DecidableEq ν]
    (R : Matrix μ ν ℝ) : (1 - Rᵀ * R).IsSymm :=
  isSymm_one.sub (by rw [Matrix.IsSymm, transpose_mul, transpose_transpose])

/-- For any rectangular real matrix $R$, the Gram matrix $R^{\mathrm{T}} R$ is positive
semidefinite. -/
theorem posSemidef_transpose_mul_self {μ ν : Type*} [Fintype μ] [Finite ν]
    (R : Matrix μ ν ℝ) : (Rᵀ * R).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self R

/-- Positive definiteness of $I - R^{\mathrm{T}} R$ implies invertibility of
$I - R^{\mathrm{T}} R$. -/
theorem isUnit_one_sub_transpose_mul_self_of_posDef {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    {R : Matrix μ ν ℝ} (hR : (1 - Rᵀ * R).PosDef) : IsUnit (1 - Rᵀ * R) :=
  hR.isUnit

section L2NeumannHelper

open scoped Matrix.Norms.L2Operator

private lemma dotProduct_transpose_mulVec_comm {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma l2OpNorm_one_le_one {ν : Type*} [Fintype ν] [DecidableEq ν] :
    ‖(1 : Matrix ν ν ℝ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

private lemma l2OpNorm_le_one_of_transpose_mul_self_eq_one {ν : Type*}
    [Fintype ν] [DecidableEq ν] {V : Matrix ν ν ℝ} (hV : Vᵀ * V = 1) : ‖V‖ ≤ 1 := by
  have hsq : ‖V‖ * ‖V‖ ≤ 1 := by
    have hnorm : ‖Vᴴ * V‖ = ‖V‖ * ‖V‖ := l2_opNorm_conjTranspose_mul_self V
    rw [conjTranspose_eq_transpose_of_trivial, hV] at hnorm
    exact hnorm ▸ l2OpNorm_one_le_one
  by_contra! hgt
  nlinarith [norm_nonneg V]

private lemma l2OpNorm_transpose_mul_self_lt_one {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν]
    {R : Matrix μ ν ℝ} (hR : (1 - Rᵀ * R).PosDef) : ‖Rᵀ * R‖ < 1 := by
  by_cases hν : Nonempty ν
  · let M : Matrix ν ν ℝ := Rᵀ * R
    have hM_symm : M.IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
    have hM_psd : M.PosSemidef := posSemidef_transpose_mul_self R
    let U : Matrix ν ν ℝ := IsSymm.eigenvectorUnitary hM_symm
    have hUTU : Uᵀ * U = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using Unitary.coe_star_mul_self (IsSymm.eigenvectorUnitary hM_symm)
    have hUUT : U * Uᵀ = 1 := by
      simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using Unitary.coe_mul_star_self (IsSymm.eigenvectorUnitary hM_symm)
    have hdiag : Uᵀ * M * U = diagonal (IsSymm.eigenvalues hM_symm) :=
      IsSymm.transpose_eigenvectorUnitary_mul_self_mul hM_symm
    have hM_eq : M = U * diagonal (IsSymm.eigenvalues hM_symm) * Uᵀ := by
      calc M = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
        _ = U * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * diagonal (IsSymm.eigenvalues hM_symm) * Uᵀ := by rw [hdiag]
    have hU_le : ‖U‖ ≤ 1 := l2OpNorm_le_one_of_transpose_mul_self_eq_one hUTU
    have hUT_le : ‖Uᵀ‖ ≤ 1 :=
      l2OpNorm_le_one_of_transpose_mul_self_eq_one (by rw [transpose_transpose, hUUT])
    have heig_lt : ‖diagonal (IsSymm.eigenvalues hM_symm)‖ < 1 := by
      rw [l2_opNorm_diagonal]
      refine (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ ?_
      let e : ν → ℝ := Pi.single i 1
      let v : ν → ℝ := U *ᵥ e
      have hv_norm : v ⬝ᵥ v = 1 := by
        calc (U *ᵥ e) ⬝ᵥ (U *ᵥ e) = e ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ e)) :=
              (dotProduct_transpose_mulVec_comm U e (U *ᵥ e)).symm
          _ = e ⬝ᵥ ((Uᵀ * U) *ᵥ e) := by rw [mulVec_mulVec]
          _ = e ⬝ᵥ e := by rw [hUTU, one_mulVec]
          _ = 1 := by simp [e]
      have hv_ne : v ≠ 0 := fun hv0 ↦ zero_ne_one (hv_norm.symm.trans (by simp [hv0])).symm
      have hv_rayleigh : v ⬝ᵥ (M *ᵥ v) = IsSymm.eigenvalues hM_symm i := by
        calc (U *ᵥ e) ⬝ᵥ (M *ᵥ v) = (M *ᵥ v) ⬝ᵥ (U *ᵥ e) := dotProduct_comm _ _
          _ = e ⬝ᵥ (Uᵀ *ᵥ (M *ᵥ (U *ᵥ e))) := (dotProduct_transpose_mulVec_comm U e (M *ᵥ v)).symm
          _ = e ⬝ᵥ ((Uᵀ * M * U) *ᵥ e) := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
          _ = e ⬝ᵥ (diagonal (IsSymm.eigenvalues hM_symm) *ᵥ e) := by rw [hdiag]
          _ = IsSymm.eigenvalues hM_symm i := by simp [e]
      have h_nonneg : 0 ≤ IsSymm.eigenvalues hM_symm i := by
        rw [← hv_rayleigh]; simpa using hM_psd.dotProduct_mulVec_nonneg v
      have h_lt_one : IsSymm.eigenvalues hM_symm i < 1 := by
        have hpos : 0 < v ⬝ᵥ ((1 - M) *ᵥ v) := by simpa using hR.dotProduct_mulVec_pos hv_ne
        rw [sub_mulVec, dotProduct_sub, one_mulVec, hv_norm, hv_rayleigh] at hpos; linarith
      rwa [Real.norm_of_nonneg h_nonneg]
    calc ‖M‖ = ‖U * diagonal (IsSymm.eigenvalues hM_symm) * Uᵀ‖ := by rw [← hM_eq]
      _ ≤ ‖U * diagonal (IsSymm.eigenvalues hM_symm)‖ * ‖Uᵀ‖ := norm_mul_le _ _
      _ ≤ ‖U‖ * ‖diagonal (IsSymm.eigenvalues hM_symm)‖ * ‖Uᵀ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * ‖diagonal (IsSymm.eigenvalues hM_symm)‖ * 1 := by
        have h1 := mul_le_mul_of_nonneg_right hU_le
          (norm_nonneg (diagonal (IsSymm.eigenvalues hM_symm)))
        exact mul_le_mul h1 hUT_le (norm_nonneg _) (by positivity)
      _ = ‖diagonal (IsSymm.eigenvalues hM_symm)‖ := by ring
      _ < 1 := heig_lt
  · have : IsEmpty ν := not_nonempty_iff.mp hν
    rw [Subsingleton.elim (Rᵀ * R) 0, norm_zero]
    exact zero_lt_one

end L2NeumannHelper

/-- Under $(I - R^{\mathrm{T}} R).PosDef$, the Neumann series
$\sum_{k=0}^\infty (R^{\mathrm{T}} R)^k$ is summable in `Matrix ν ν ℝ`. -/
theorem summable_pow_transpose_mul_self {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {R : Matrix μ ν ℝ} (hR : (1 - Rᵀ * R).PosDef) : Summable (fun k : ℕ ↦ (Rᵀ * R) ^ k) := by
  let _ : NormedRing (Matrix ν ν ℝ) := Matrix.instL2OpNormedRing
  exact summable_geometric_of_norm_lt_one (l2OpNorm_transpose_mul_self_lt_one hR)

/-- **Neumann series identity for $(I - R^{\mathrm{T}} R)^{-1}$.**
Whenever $I - R^{\mathrm{T}} R$ is positive definite, its matrix inverse equals the convergent
power series $\sum_{k=0}^\infty (R^{\mathrm{T}} R)^k$. -/
theorem inv_one_sub_transpose_mul_self {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]
    {R : Matrix μ ν ℝ} (hR : (1 - Rᵀ * R).PosDef) :
    (1 - Rᵀ * R)⁻¹ = ∑' k : ℕ, (Rᵀ * R) ^ k := by
  let _ : NormedRing (Matrix ν ν ℝ) := Matrix.instL2OpNormedRing
  exact inv_eq_left_inv (geom_series_mul_neg (Rᵀ * R) (l2OpNorm_transpose_mul_self_lt_one hR))

/-- Symmetric $(\nu \oplus \kappa) \times (\nu \oplus \kappa)$ inhomogeneous boundary block matrix
with diagonal blocks $I - R^{\mathrm{T}} R$, $I - S^{\mathrm{T}} S$ and off-diagonal blocks
$-R^{\mathrm{T}} S$, $-S^{\mathrm{T}} R$. -/
def inhomogBoundaryBlock {μ ν κ : Type*} [Fintype μ] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) : Matrix (ν ⊕ κ) (ν ⊕ κ) ℝ :=
  Matrix.fromBlocks (1 - Rᵀ * R) (-Rᵀ * S) (-Sᵀ * R) (1 - Sᵀ * S)

/-- Definitional unfolding of `Matrix.inhomogBoundaryBlock`. -/
theorem inhomogBoundaryBlock_def {μ ν κ : Type*} [Fintype μ] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) :
    inhomogBoundaryBlock R S =
      Matrix.fromBlocks (1 - Rᵀ * R) (-Rᵀ * S) (-Sᵀ * R) (1 - Sᵀ * S) := by rfl

/-- `inhomogBoundaryBlock R S` is symmetric for all $R$ and $S$. -/
theorem isSymm_inhomogBoundaryBlock {μ ν κ : Type*} [Fintype μ] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) : (inhomogBoundaryBlock R S).IsSymm := by
  rw [inhomogBoundaryBlock_def, Matrix.IsSymm, fromBlocks_transpose]
  congr 1
  · exact isSymm_one_sub_transpose_mul_self R
  · simp [transpose_mul]
  · simp [transpose_mul]
  · exact isSymm_one_sub_transpose_mul_self S

/-- Schur complement
$I - S^{\mathrm{T}} S - (R^{\mathrm{T}} S)^{\mathrm{T}} (I - R^{\mathrm{T}} R)^{-1}
(R^{\mathrm{T}} S)$ governing inhomogeneous nonlinear boundary data stability. -/
def inhomogSchurComplement {μ ν κ : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) : Matrix κ κ ℝ :=
  1 - Sᵀ * S - (Rᵀ * S)ᵀ * (1 - Rᵀ * R)⁻¹ * (Rᵀ * S)

/-- Definitional unfolding of `Matrix.inhomogSchurComplement`. -/
theorem inhomogSchurComplement_def {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) :
    inhomogSchurComplement R S =
      1 - Sᵀ * S - (Rᵀ * S)ᵀ * (1 - Rᵀ * R)⁻¹ * (Rᵀ * S) := by rfl

@[simp]
theorem inhomogSchurComplement_zero_right {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν] [DecidableEq κ] (R : Matrix μ ν ℝ) :
    inhomogSchurComplement R (0 : Matrix μ κ ℝ) = 1 := by simp [inhomogSchurComplement_def]

/-- `inhomogSchurComplement R S` is symmetric for all $R$ and $S$. -/
theorem isSymm_inhomogSchurComplement {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) : (inhomogSchurComplement R S).IsSymm := by
  refine (isSymm_one_sub_transpose_mul_self S).sub ?_
  simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    (isSymm_one_sub_transpose_mul_self R).eq, Matrix.mul_assoc]

/-- Under $(I - R^{\mathrm{T}} R).PosDef$, `Matrix.inhomogSchurComplement` expands via the
Neumann series $\sum_{k=0}^\infty (R^{\mathrm{T}} R)^k$. -/
theorem inhomogSchurComplement_eq_tsum {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν] [DecidableEq κ]
    {R : Matrix μ ν ℝ} (S : Matrix μ κ ℝ) (hR : (1 - Rᵀ * R).PosDef) :
    inhomogSchurComplement R S =
      1 - Sᵀ * S - (Rᵀ * S)ᵀ * (∑' k : ℕ, (Rᵀ * R) ^ k) * (Rᵀ * S) := by
  rw [inhomogSchurComplement_def, inv_one_sub_transpose_mul_self hR]

/-- **Schur-complement characterization of `Matrix.inhomogBoundaryBlock`.**
When $I - R^{\mathrm{T}} R$ is positive definite, `Matrix.inhomogBoundaryBlock R S` is positive
semidefinite if and only if `Matrix.inhomogSchurComplement R S` is positive semidefinite. -/
theorem posSemidef_inhomogBoundaryBlock_iff {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [Finite κ] [DecidableEq ν] [DecidableEq κ]
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ} (hR : (1 - Rᵀ * R).PosDef) :
    (inhomogBoundaryBlock R S).PosSemidef ↔ (inhomogSchurComplement R S).PosSemidef := by
  let _ : Invertible (1 - Rᵀ * R) := hR.isUnit.invertible
  have hB : (-Rᵀ * S)ᴴ = -Sᵀ * R := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_neg,
      transpose_transpose, Matrix.neg_mul]
  have hschur : 1 - Sᵀ * S - (-Rᵀ * S)ᴴ * (1 - Rᵀ * R)⁻¹ * (-Rᵀ * S) =
      inhomogSchurComplement R S := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_neg,
      transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, inhomogSchurComplement_def,
      Matrix.mul_assoc]
  rw [inhomogBoundaryBlock_def, ← hB, ← hschur]
  exact hR.fromBlocks₁₁ (-Rᵀ * S) (1 - Sᵀ * S)

private lemma sum_elim_dotProduct_sum_elim_real {ν κ : Type*} [Fintype ν] [Fintype κ]
    (a c : ν → ℝ) (b d : κ → ℝ) : (a ⊕ᵥ b) ⬝ᵥ (c ⊕ᵥ d) = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Quadratic-form expansion of `Matrix.inhomogBoundaryBlock` on $(w^+ \oplus g)$:
$(w^+ \oplus g)^{\mathrm{T}} \mathrm{inhomogBoundaryBlock}(R, S) (w^+ \oplus g) =
\|w^+\|^2 + \|g\|^2 - \|R w^+ + S g\|^2$. -/
theorem dotProduct_inhomogBoundaryBlock_mulVec {μ ν κ : Type*}
    [Fintype μ] [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (w_pos : ν → ℝ) (g : κ → ℝ) :
    (w_pos ⊕ᵥ g) ⬝ᵥ (inhomogBoundaryBlock R S *ᵥ (w_pos ⊕ᵥ g)) =
      w_pos ⬝ᵥ w_pos + g ⬝ᵥ g - (R *ᵥ w_pos + S *ᵥ g) ⬝ᵥ (R *ᵥ w_pos + S *ᵥ g) := by
  rw [inhomogBoundaryBlock_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct_sum_elim_real]
  simp only [sub_mulVec, one_mulVec, Matrix.neg_mul, neg_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_neg, add_dotProduct,
    dotProduct_transpose_mulVec_comm R, dotProduct_transpose_mulVec_comm S]
  rw [dotProduct_comm (S *ᵥ g) (R *ᵥ w_pos)]
  ring

end ContractionAndSchur

/-! ### 3. Pointwise Boundary Quadratic Identities and Estimates (Lemma 3.2) -/

section PointwiseBoundaryEstimates

private lemma dotProduct_nonneg_self {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_one_sub_transpose_mul_self_mulVec {μ ν : Type*}
    [Fintype μ] [Fintype ν] [DecidableEq ν] (R : Matrix μ ν ℝ) (w : ν → ℝ) :
    w ⬝ᵥ ((1 - Rᵀ * R) *ᵥ w) = w ⬝ᵥ w - (R *ᵥ w) ⬝ᵥ (R *ᵥ w) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma neg_dotProduct_add_two_mul_dotProduct_sub {μ : Type*} [Fintype μ] (w q : μ → ℝ) :
    -(w ⬝ᵥ w) + 2 * (w ⬝ᵥ (w - q)) = (w - q) ⬝ᵥ (w - q) - q ⬝ᵥ q := by
  simp only [dotProduct_sub, sub_dotProduct]
  rw [dotProduct_comm q w]
  ring

private lemma dotProduct_charPenaltyVector_eq {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ]
    (A_pos : Matrix ν α ℝ) (A_neg : Matrix μ α ℝ)
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ) (u : α → ℝ) (g : κ → ℝ) :
    u ⬝ᵥ charPenaltyVector A_pos A_neg R S u g =
      2 * ((A_neg *ᵥ u) ⬝ᵥ ((A_neg *ᵥ u) - (R *ᵥ (A_pos *ᵥ u) + S *ᵥ g))) := by
  rw [charPenaltyVector_def, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose,
    charBoundaryResidual_eq_sub, sub_sub]

/-- **Strong homogeneous boundary quadratic identity (`S`-free form).**
If $v^{\mathrm{T}} \tilde{A} v = \|A^+ v\|^2 - \|A^- v\|^2$ and $(A^- - R A^+) u = 0$, then
$u^{\mathrm{T}} \tilde{A} u = (A^+ u)^{\mathrm{T}} (I - R^{\mathrm{T}} R) (A^+ u)$. -/
theorem strong_homog_boundary_eq_of_sub_mulVec_eq_zero {α ν μ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [DecidableEq ν]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {u : α → ℝ}
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hbc : (A_neg - R * A_pos) *ᵥ u = 0) :
    u ⬝ᵥ A_tilde *ᵥ u = (A_pos *ᵥ u) ⬝ᵥ ((1 - Rᵀ * R) *ᵥ (A_pos *ᵥ u)) := by
  have hw : A_neg *ᵥ u = R *ᵥ (A_pos *ᵥ u) := by
    rw [sub_mulVec, ← mulVec_mulVec, sub_eq_zero] at hbc
    exact hbc
  rw [hsplit u, hw, dotProduct_one_sub_transpose_mul_self_mulVec]

/-- **Strong homogeneous boundary quadratic identity.**
If $v^{\mathrm{T}} \tilde{A} v = \|A^+ v\|^2 - \|A^- v\|^2$ and
`Matrix.charBoundaryResidual A_pos A_neg R S u 0 = 0`, then
$u^{\mathrm{T}} \tilde{A} u = (A^+ u)^{\mathrm{T}} (I - R^{\mathrm{T}} R) (A^+ u)$. -/
theorem strong_homog_boundary_eq {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ} {u : α → ℝ}
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hbc : charBoundaryResidual A_pos A_neg R S u 0 = 0) :
    u ⬝ᵥ A_tilde *ᵥ u = (A_pos *ᵥ u) ⬝ᵥ ((1 - Rᵀ * R) *ᵥ (A_pos *ᵥ u)) := by
  rw [charBoundaryResidual_zero_right] at hbc
  exact strong_homog_boundary_eq_of_sub_mulVec_eq_zero hsplit hbc

/-- **Strong homogeneous boundary estimate.**
Under $(I - R^{\mathrm{T}} R).PosSemidef$ and
`Matrix.charBoundaryResidual A_pos A_neg R S u 0 = 0`, $0 \le u^{\mathrm{T}} \tilde{A} u$. -/
theorem strong_homog_boundary_nonneg {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ} {u : α → ℝ}
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hR : (1 - Rᵀ * R).PosSemidef)
    (hbc : charBoundaryResidual A_pos A_neg R S u 0 = 0) :
    0 ≤ u ⬝ᵥ A_tilde *ᵥ u := by
  rw [strong_homog_boundary_eq hsplit hbc]
  simpa using hR.dotProduct_mulVec_nonneg (A_pos *ᵥ u)

/-- **Weak inhomogeneous boundary quadratic identity.**
Augmenting $u^{\mathrm{T}} \tilde{A} u$ by the weak lifting pairing
$u^{\mathrm{T}} \mathrm{charPenaltyVector}$ yields the sum of the squared boundary residual, the
inhomogeneous block quadratic form on $(A^+ u \oplus g)$, and $-g^{\mathrm{T}} g$. -/
theorem weak_inhomog_boundary_eq {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ)
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (u : α → ℝ) (g : κ → ℝ) :
    u ⬝ᵥ A_tilde *ᵥ u + u ⬝ᵥ charPenaltyVector A_pos A_neg R S u g =
      charBoundaryResidual A_pos A_neg R S u g ⬝ᵥ charBoundaryResidual A_pos A_neg R S u g +
        ((A_pos *ᵥ u) ⊕ᵥ g) ⬝ᵥ (inhomogBoundaryBlock R S *ᵥ ((A_pos *ᵥ u) ⊕ᵥ g)) -
        g ⬝ᵥ g := by
  have hpen := dotProduct_charPenaltyVector_eq A_pos A_neg R S u g
  have hcomp := neg_dotProduct_add_two_mul_dotProduct_sub (A_neg *ᵥ u) (R *ᵥ (A_pos *ᵥ u) + S *ᵥ g)
  have hres : (A_neg *ᵥ u) - (R *ᵥ (A_pos *ᵥ u) + S *ᵥ g) =
      charBoundaryResidual A_pos A_neg R S u g := by rw [charBoundaryResidual_eq_sub, sub_sub]
  rw [hsplit u, hpen, dotProduct_inhomogBoundaryBlock_mulVec, ← hres]
  linarith

/-- **Strong inhomogeneous boundary quadratic identity.**
When `Matrix.charBoundaryResidual A_pos A_neg R S u g = 0`,
$u^{\mathrm{T}} \tilde{A} u = (A^+ u \oplus g)^{\mathrm{T}} \mathrm{inhomogBoundaryBlock}(R, S)
(A^+ u \oplus g) - g^{\mathrm{T}} g$. -/
theorem strong_inhomog_boundary_eq {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ} {u : α → ℝ} {g : κ → ℝ}
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hbc : charBoundaryResidual A_pos A_neg R S u g = 0) :
    u ⬝ᵥ A_tilde *ᵥ u =
      ((A_pos *ᵥ u) ⊕ᵥ g) ⬝ᵥ (inhomogBoundaryBlock R S *ᵥ ((A_pos *ᵥ u) ⊕ᵥ g)) - g ⬝ᵥ g := by
  have hweak := weak_inhomog_boundary_eq R S hsplit u g
  rw [charPenaltyVector_of_charBoundaryResidual_eq_zero hbc, hbc] at hweak
  simpa only [dotProduct_zero, add_zero, zero_add] using hweak

/-- **Strong inhomogeneous boundary estimate.**
Under $(I - R^{\mathrm{T}} R).PosDef$, `(inhomogSchurComplement R S).PosSemidef`, and
`Matrix.charBoundaryResidual A_pos A_neg R S u g = 0`, $-g^{\mathrm{T}} g \le u^{\mathrm{T}}
\tilde{A} u$. -/
theorem strong_inhomog_boundary_ge_neg {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ} {u : α → ℝ} {g : κ → ℝ}
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hR : (1 - Rᵀ * R).PosDef)
    (hS : (inhomogSchurComplement R S).PosSemidef)
    (hbc : charBoundaryResidual A_pos A_neg R S u g = 0) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ A_tilde *ᵥ u := by
  have hblk := (posSemidef_inhomogBoundaryBlock_iff hR).mpr hS
  have hnn : 0 ≤ ((A_pos *ᵥ u) ⊕ᵥ g) ⬝ᵥ (inhomogBoundaryBlock R S *ᵥ ((A_pos *ᵥ u) ⊕ᵥ g)) := by
    simpa using hblk.dotProduct_mulVec_nonneg ((A_pos *ᵥ u) ⊕ᵥ g)
  rw [strong_inhomog_boundary_eq hsplit hbc]
  linarith

/-- **Weak homogeneous boundary quadratic identity.**
For homogeneous data $g = 0$, the penalized boundary quadratic form decomposes into the sum of
$(A^+ u)^{\mathrm{T}} (I - R^{\mathrm{T}} R) (A^+ u)$ and $\|(A^- - R A^+) u\|^2$. -/
theorem weak_homog_boundary_eq {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    (R : Matrix μ ν ℝ) (S : Matrix μ κ ℝ)
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (u : α → ℝ) :
    u ⬝ᵥ A_tilde *ᵥ u + u ⬝ᵥ charPenaltyVector A_pos A_neg R S u 0 =
      (A_pos *ᵥ u) ⬝ᵥ ((1 - Rᵀ * R) *ᵥ (A_pos *ᵥ u)) +
        ((A_neg - R * A_pos) *ᵥ u) ⬝ᵥ ((A_neg - R * A_pos) *ᵥ u) := by
  have hpen := dotProduct_charPenaltyVector_eq A_pos A_neg R S u 0
  rw [mulVec_zero, add_zero] at hpen
  have hcomp := neg_dotProduct_add_two_mul_dotProduct_sub (A_neg *ᵥ u) (R *ᵥ (A_pos *ᵥ u))
  have hres : (A_neg *ᵥ u) - (R *ᵥ (A_pos *ᵥ u)) = (A_neg - R * A_pos) *ᵥ u := by
    rw [sub_mulVec, mulVec_mulVec]
  rw [hsplit u, hpen, dotProduct_one_sub_transpose_mul_self_mulVec, ← hres]
  linarith

/-- **Weak homogeneous boundary estimate.**
Under $(I - R^{\mathrm{T}} R).PosSemidef$, the weakly penalized homogeneous boundary quadratic form
$u^{\mathrm{T}} \tilde{A} u + u^{\mathrm{T}} \mathrm{charPenaltyVector}(u, 0)$ is nonnegative. -/
theorem weak_homog_boundary_nonneg {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} (S : Matrix μ κ ℝ)
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hR : (1 - Rᵀ * R).PosSemidef) (u : α → ℝ) :
    0 ≤ u ⬝ᵥ A_tilde *ᵥ u + u ⬝ᵥ charPenaltyVector A_pos A_neg R S u 0 := by
  rw [weak_homog_boundary_eq R S hsplit u]
  exact add_nonneg (by simpa using hR.dotProduct_mulVec_nonneg (A_pos *ᵥ u))
    (dotProduct_nonneg_self _)

/-- **Weak inhomogeneous boundary estimate.**
Under $(I - R^{\mathrm{T}} R).PosDef$ and `(inhomogSchurComplement R S).PosSemidef`,
$-g^{\mathrm{T}} g \le u^{\mathrm{T}} \tilde{A} u + u^{\mathrm{T}} \mathrm{charPenaltyVector}(u, g)$
for every state $u$ and boundary data $g$. -/
theorem weak_inhomog_boundary_ge_neg {α ν μ κ : Type*}
    [Fintype α] [Fintype ν] [Fintype μ] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {A_tilde : Matrix α α ℝ} {A_pos : Matrix ν α ℝ} {A_neg : Matrix μ α ℝ}
    {R : Matrix μ ν ℝ} {S : Matrix μ κ ℝ}
    (hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v))
    (hR : (1 - Rᵀ * R).PosDef)
    (hS : (inhomogSchurComplement R S).PosSemidef)
    (u : α → ℝ) (g : κ → ℝ) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ A_tilde *ᵥ u + u ⬝ᵥ charPenaltyVector A_pos A_neg R S u g := by
  have hblk := (posSemidef_inhomogBoundaryBlock_iff hR).mpr hS
  have hnn_blk : 0 ≤ ((A_pos *ᵥ u) ⊕ᵥ g) ⬝ᵥ (inhomogBoundaryBlock R S *ᵥ ((A_pos *ᵥ u) ⊕ᵥ g)) := by
    simpa using hblk.dotProduct_mulVec_nonneg ((A_pos *ᵥ u) ⊕ᵥ g)
  have hnn_res := dotProduct_nonneg_self (charBoundaryResidual A_pos A_neg R S u g)
  rw [weak_inhomog_boundary_eq R S hsplit u g]
  linarith

/-! #### Congruence-Diagonalization Specializations -/

/-- Strong homogeneous boundary nonnegativity for reduced characteristic factors under an
invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem strong_homog_reducedCongrDiag_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    {R : Matrix (NegIndex d) (PosIndex d) ℝ} {S : Matrix (NegIndex d) κ ℝ} {u : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (hR : (1 - Rᵀ * R).PosSemidef)
    (hbc : charBoundaryResidual (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S u 0 = 0) :
    0 ≤ u ⬝ᵥ A_tilde *ᵥ u :=
  strong_homog_boundary_nonneg (dotProduct_congrDiag_eq_reducedCharFactor_sub hT hdiag) hR hbc

/-- Strong inhomogeneous boundary lower bound for reduced characteristic factors under an
invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem strong_inhomog_reducedCongrDiag_ge_neg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    {R : Matrix (NegIndex d) (PosIndex d) ℝ} {S : Matrix (NegIndex d) κ ℝ} {u : ι → ℝ} {g : κ → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosDef) (hS : (inhomogSchurComplement R S).PosSemidef)
    (hbc : charBoundaryResidual (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S u g = 0) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ A_tilde *ᵥ u :=
  strong_inhomog_boundary_ge_neg (dotProduct_congrDiag_eq_reducedCharFactor_sub hT hdiag) hR hS hbc

/-- Weak homogeneous boundary nonnegativity for reduced characteristic factors under an invertible
congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem weak_homog_reducedCongrDiag_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    {R : Matrix (NegIndex d) (PosIndex d) ℝ} (S : Matrix (NegIndex d) κ ℝ)
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosSemidef) (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ A_tilde *ᵥ u +
      u ⬝ᵥ charPenaltyVector (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S u 0 :=
  weak_homog_boundary_nonneg S (dotProduct_congrDiag_eq_reducedCharFactor_sub hT hdiag) hR u

/-- Weak inhomogeneous boundary lower bound for reduced characteristic factors under an invertible
congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem weak_inhomog_reducedCongrDiag_ge_neg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    {R : Matrix (NegIndex d) (PosIndex d) ℝ} {S : Matrix (NegIndex d) κ ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosDef) (hS : (inhomogSchurComplement R S).PosSemidef)
    (u : ι → ℝ) (g : κ → ℝ) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ A_tilde *ᵥ u +
      u ⬝ᵥ charPenaltyVector (reducedPosCharFactor d T) (reducedNegCharFactor d T) R S u g :=
  weak_inhomog_boundary_ge_neg (dotProduct_congrDiag_eq_reducedCharFactor_sub hT hdiag) hR hS u g

/-- Strong homogeneous boundary nonnegativity for full $\iota \times \iota$ characteristic factors
under an invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem strong_homog_congrDiag_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ} {R : Matrix ι ι ℝ} {S : Matrix ι κ ℝ} {u : ι → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d) (hR : (1 - Rᵀ * R).PosSemidef)
    (hbc : charBoundaryResidual (posCharFactor d T) (negCharFactor d T) R S u 0 = 0) :
    0 ≤ u ⬝ᵥ A_tilde *ᵥ u :=
  strong_homog_boundary_nonneg (dotProduct_congrDiag_eq_charFactor_sub hT hdiag) hR hbc

/-- Strong inhomogeneous boundary lower bound for full $\iota \times \iota$ characteristic factors
under an invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem strong_inhomog_congrDiag_ge_neg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ}
    {R : Matrix ι ι ℝ} {S : Matrix ι κ ℝ} {u : ι → ℝ} {g : κ → ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosDef) (hS : (inhomogSchurComplement R S).PosSemidef)
    (hbc : charBoundaryResidual (posCharFactor d T) (negCharFactor d T) R S u g = 0) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ A_tilde *ᵥ u :=
  strong_inhomog_boundary_ge_neg (dotProduct_congrDiag_eq_charFactor_sub hT hdiag) hR hS hbc

/-- Weak homogeneous boundary nonnegativity for full $\iota \times \iota$ characteristic factors
under an invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem weak_homog_congrDiag_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ} {R : Matrix ι ι ℝ} (S : Matrix ι κ ℝ)
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosSemidef) (u : ι → ℝ) :
    0 ≤ u ⬝ᵥ A_tilde *ᵥ u +
      u ⬝ᵥ charPenaltyVector (posCharFactor d T) (negCharFactor d T) R S u 0 :=
  weak_homog_boundary_nonneg S (dotProduct_congrDiag_eq_charFactor_sub hT hdiag) hR u

/-- Weak inhomogeneous boundary lower bound for full $\iota \times \iota$ characteristic factors
under an invertible congruence diagonalization $T^{\mathrm{T}} \tilde{A} T = \mathrm{diag}(d)$. -/
theorem weak_inhomog_congrDiag_ge_neg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A_tilde T : Matrix ι ι ℝ} {d : ι → ℝ} {R : Matrix ι ι ℝ} {S : Matrix ι κ ℝ}
    (hT : IsUnit T) (hdiag : Tᵀ * A_tilde * T = diagonal d)
    (hR : (1 - Rᵀ * R).PosDef) (hS : (inhomogSchurComplement R S).PosSemidef)
    (u : ι → ℝ) (g : κ → ℝ) :
    -(g ⬝ᵥ g) ≤ u ⬝ᵥ A_tilde *ᵥ u +
      u ⬝ᵥ charPenaltyVector (posCharFactor d T) (negCharFactor d T) R S u g :=
  weak_inhomog_boundary_ge_neg (dotProduct_congrDiag_eq_charFactor_sub hT hdiag) hR hS u g

end PointwiseBoundaryEstimates

end

/-! ### 4. Continuous Nonlinear IBVP Energy-Rate Estimates on Bounded Lipschitz Domains -/

namespace PDE

open scoped Matrix.Norms.Elementwise

section ContinuousEnergyEstimates

private abbrev rbSet {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω

private abbrev outNorm {k : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
  TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω

private lemma integrableOn_rb_of_continuous {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f) :
    IntegrableOn f (rbSet Ω) μHE[k - 1] := by
  have hper := hΩ.hasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
  rw [finrank_euclideanSpace_fin] at hper
  have hfin : μHE[k - 1] (rbSet Ω) < ⊤ := hper ▸ hΩ.perimeter_lt_top
  have hb : Bornology.IsBounded Ω := (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hKc : IsCompact (closure Ω) := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hf.continuousOn
  refine Measure.integrableOn_of_bounded hfin.ne hf.aestronglyMeasurable (M := M) ?_
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with y hy
  exact hM y (frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy))

private lemma integrableOn_rb_outerNormal_mul {k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (i : Fin k) {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y ↦ outNorm Ω y i * f y) (rbSet Ω) μHE[k - 1] := by
  let E := EuclideanSpace ℝ (Fin k)
  have hcongr : EqOn (fun y ↦ outNorm Ω y i * f y)
      (fun y ↦ TauCeti.outerNormalBorel volume (⊤ : Opens E) Ω y i * f y) (rbSet Ω) :=
    fun y hy ↦ by dsimp only [outNorm]; rw [TauCeti.outerNormalBorel_of_mem hy]
  rw [integrableOn_congr_fun hcongr TauCeti.measurableSet_reducedBoundary_measurability]
  have hmeas : Measurable (fun y : E ↦
      TauCeti.outerNormalBorel volume (⊤ : Opens E) Ω y i * f y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      TauCeti.measurable_outerNormalBorel).mul hf.measurable
  refine (integrableOn_rb_of_continuous hΩ hf.norm).mono'
    (hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability] with y hy
  rw [TauCeti.outerNormalBorel_of_mem hy, norm_mul]
  have hcoord := PiLp.norm_apply_le (outNorm Ω y) i
  rw [TauCeti.norm_outerNormal hy] at hcoord
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoord (norm_nonneg (f y))

private lemma integrableOn_rb_boundary_flux {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} (hA : ∀ i, ContDiff ℝ 1 (A i))
    (ε : ℝ) {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hD : ∀ i, ContDiff ℝ 1 (D i))
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} (hU : ContDiff ℝ 1 U) (t : ℝ) :
    IntegrableOn
      (fun y ↦ U (y, t) ⬝ᵥ (normalFluxMatrix (outNorm Ω y) (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
        ε * (U (y, t) ⬝ᵥ normalViscousFlux (outNorm Ω y) (fun i ↦ D i (y, t))))
      (rbSet Ω) μHE[k - 1] := by
  let E := EuclideanSpace ℝ (Fin k)
  have hslice : Continuous (fun y : E ↦ (y, t)) := continuous_id.prodMk continuous_const
  have hV_cont : Continuous (fun y : E ↦ U (y, t)) := hU.continuous.comp hslice
  have hφA_cont : ∀ i, Continuous (fun y : E ↦ U (y, t) ⬝ᵥ (A i (U (y, t)) *ᵥ U (y, t))) :=
    fun i ↦ continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp hV_cont).mul
      (continuous_finsetSum _ fun b _ ↦
        (((continuous_apply b).comp ((continuous_apply a).comp
          ((hA i).continuous.comp hV_cont)))).mul ((continuous_apply b).comp hV_cont))
  have hφD_cont : ∀ i, Continuous (fun y : E ↦ U (y, t) ⬝ᵥ D i (y, t)) := fun i ↦
    continuous_finsetSum _ fun a _ ↦ ((continuous_apply a).comp hV_cont).mul
      ((continuous_apply a).comp ((hD i).continuous.comp hslice))
  have hintA : IntegrableOn
      (fun y : E ↦
        U (y, t) ⬝ᵥ (normalFluxMatrix (outNorm Ω y) (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)))
      (rbSet Ω) μHE[k - 1] := by
    have heq : (fun y : E ↦
          U (y, t) ⬝ᵥ (normalFluxMatrix (outNorm Ω y) (fun i ↦ A i (U (y, t))) *ᵥ U (y, t))) =
        fun y ↦ ∑ i : Fin k, outNorm Ω y i * (U (y, t) ⬝ᵥ (A i (U (y, t)) *ᵥ U (y, t))) := by
      ext y; rw [normalFluxMatrix_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrableOn_rb_outerNormal_mul hΩ i (hφA_cont i)
  have hintD : IntegrableOn
      (fun y : E ↦ U (y, t) ⬝ᵥ normalViscousFlux (outNorm Ω y) (fun i ↦ D i (y, t)))
      (rbSet Ω) μHE[k - 1] := by
    have heq : (fun y : E ↦ U (y, t) ⬝ᵥ normalViscousFlux (outNorm Ω y) (fun i ↦ D i (y, t))) =
        fun y ↦ ∑ i : Fin k, outNorm Ω y i * (U (y, t) ⬝ᵥ D i (y, t)) := by
      ext y; rw [normalViscousFlux_def, dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrableOn_rb_outerNormal_mul hΩ i (hφD_cont i)
  exact hintA.sub (hintD.const_mul ε)

private lemma neg_setIntegral_le_of_ge_neg {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (hs : MeasurableSet s) {f q : E → ℝ}
    (hf : IntegrableOn f s μ) (hq : IntegrableOn q s μ) (hle : ∀ y ∈ s, -q y ≤ f y) :
    -∫ y in s, f y ∂μ ≤ ∫ y in s, q y ∂μ := by
  have hmono : ∫ y in s, -q y ∂μ ≤ ∫ y in s, f y ∂μ := setIntegral_mono_on hq.neg hf hs hle
  rw [integral_neg] at hmono; linarith

/-- **Strong IBVP energy decay from pointwise nonnegative boundary flux.**
On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$, if $\varepsilon \ge 0$, the viscous
dissipation is nonnegative on $\Omega$, $C + C^{\mathrm{T}} = 0$ on $\Omega$, and the boundary flux
integrand is pointwise nonnegative on the reduced boundary, then
$\frac{1}{2}\frac{d}{dt}\|U(\cdot, t)\|_P^2 \le 0$. -/
theorem half_deriv_energyNormSq_nonpos_of_boundary_nonneg {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hbdy : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      0 ≤ U (y, t) ⬝ᵥ
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
        ε * (U (y, t) ⬝ᵥ normalViscousFlux
          (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ D i (y, t)))) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 := by
  have hrate := half_deriv_energyNormSq_le_neg_boundary hΩ hP hA hC hD hU hpde hC_skew hε hD_diss
  have hint_nn := setIntegral_nonneg (μ := μHE[k - 1])
    TauCeti.measurableSet_reducedBoundary_measurability hbdy
  linarith

/-- **Strong IBVP energy-rate bound against integrable boundary data.**
On a bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^k$, if the boundary flux integrand is
bounded below pointwise on the reduced boundary by $-q(y)$ for an integrable function $q$, then
$\frac{1}{2}\frac{d}{dt}\|U(\cdot, t)\|_P^2 \le
\int_{\partial^*\Omega} q \, d\mu_{\mathrm{HE}}^{k-1}$. -/
theorem half_deriv_energyNormSq_le_boundary_data_of_ge_neg {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {q : EuclideanSpace ℝ (Fin k) → ℝ} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hq_int : IntegrableOn q
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω) μHE[k - 1])
    (hbdy : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      -q y ≤ U (y, t) ⬝ᵥ
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
        ε * (U (y, t) ⬝ᵥ normalViscousFlux
          (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ D i (y, t)))) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        q y ∂μHE[k - 1] :=
  (half_deriv_energyNormSq_le_neg_boundary hΩ hP hA hC hD hU hpde hC_skew hε hD_diss).trans
    (neg_setIntegral_le_of_ge_neg TauCeti.measurableSet_reducedBoundary_measurability
      (integrableOn_rb_boundary_flux hΩ hA ε hD hU t) hq_int hbdy)

/-- **Dissipative energy-rate upper bound for weakly lifted IBVPs.** -/
theorem lifted_half_deriv_energyNormSq_le_neg_boundary {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {L ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (hψ : Continuous ψ)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)))
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t)) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      -∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        (U (y, t) ⬝ᵥ
          (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
            (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
          ε * (U (y, t) ⬝ᵥ normalViscousFlux
            (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
            (fun i ↦ D i (y, t))) + U (y, t) ⬝ᵥ ψ y) ∂μHE[k - 1] := by
  have hbal := lifted_energy_rate_of_add_transpose_eq_zero hΩ hP hA hC hD hU hψ hpde hL hC_skew
  have hdiss := mul_nonneg hε (setIntegral_nonneg (μ := volume) hΩ.isOpen.measurableSet hD_diss)
  linarith

/-- **Weakly lifted IBVP energy decay from pointwise nonnegative penalized boundary integrand.** -/
theorem lifted_half_deriv_energyNormSq_nonpos_of_boundary_nonneg {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {L ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (hψ : Continuous ψ)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)))
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hbdy : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      0 ≤ U (y, t) ⬝ᵥ
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
        ε * (U (y, t) ⬝ᵥ normalViscousFlux
          (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ D i (y, t))) + U (y, t) ⬝ᵥ ψ y) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 := by
  have hrate := lifted_half_deriv_energyNormSq_le_neg_boundary
    hΩ hP hA hC hD hU hψ hpde hL hC_skew hε hD_diss
  have hint_nn := setIntegral_nonneg (μ := μHE[k - 1])
    TauCeti.measurableSet_reducedBoundary_measurability hbdy
  linarith

/-- **Weakly lifted IBVP energy-rate bound against integrable boundary data.** -/
theorem lifted_half_deriv_energyNormSq_le_boundary_data_of_ge_neg {k : ℕ} {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ} {ε : ℝ}
    {D : Fin k → EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {L ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)}
    {q : EuclideanSpace ℝ (Fin k) → ℝ} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C)
    (hD : ∀ i, ContDiff ℝ 1 (D i)) (hU : ContDiff ℝ 1 U) (hψ : Continuous ψ)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C ε D U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)))
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0) (hε : 0 ≤ ε)
    (hD_diss : ∀ x ∈ Ω, 0 ≤ ∑ i : Fin k, partialSpace (fun y ↦ U (y, t)) i x ⬝ᵥ D i (x, t))
    (hq_int : IntegrableOn q
      (TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω) μHE[k - 1])
    (hbdy : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      -q y ≤ U (y, t) ⬝ᵥ
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t))) *ᵥ U (y, t)) -
        ε * (U (y, t) ⬝ᵥ normalViscousFlux
          (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ D i (y, t))) + U (y, t) ⬝ᵥ ψ y) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        q y ∂μHE[k - 1] := by
  have hV_cont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ U (y, t)) :=
    hU.continuous.comp (continuous_id.prodMk continuous_const)
  have hint_lift : IntegrableOn (fun y ↦ U (y, t) ⬝ᵥ ψ y) (rbSet Ω) μHE[k - 1] :=
    integrableOn_rb_of_continuous hΩ
      (continuous_finsetSum _ fun a _ ↦
        ((continuous_apply a).comp hV_cont).mul ((continuous_apply a).comp hψ))
  have hint_total := (integrableOn_rb_boundary_flux hΩ hA ε hD hU t).add hint_lift
  exact (lifted_half_deriv_energyNormSq_le_neg_boundary
      hΩ hP hA hC hD hU hψ hpde hL hC_skew hε hD_diss).trans
    (neg_setIntegral_le_of_ge_neg
      TauCeti.measurableSet_reducedBoundary_measurability hint_total hq_int hbdy)

/-! #### Inviscid ($\varepsilon = 0$) Nonlinear IBVP Energy-Rate Bounds -/

private lemma integrableOn_rb_data_sq {k : ℕ} {κ : Type*} [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)} (hG : Continuous G) (t : ℝ) :
    IntegrableOn (fun y ↦ G (y, t) ⬝ᵥ G (y, t)) (rbSet Ω) μHE[k - 1] := by
  have hGt : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ G (y, t)) :=
    hG.comp (continuous_id.prodMk continuous_const)
  exact integrableOn_rb_of_continuous hΩ
    (continuous_finsetSum _ fun b _ ↦
      ((continuous_apply b).comp hGt).mul ((continuous_apply b).comp hGt))

/-- **1. Continuous inviscid strong homogeneous nonlinear IBVP energy decay.** -/
theorem inviscid_strong_homog_energy_rate_nonpos {k : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)}
    {d : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {T : EuclideanSpace ℝ (Fin k) → Matrix ι ι ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C) (hU : ContDiff ℝ 1 U)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C 0 0 U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0)
    (hT : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      IsUnit (T y))
    (hdiag : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (T y)ᵀ * symmetrize
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t)))) * T y = Matrix.diagonal (d y))
    (hR : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (1 - (R y)ᵀ * R y).PosSemidef)
    (hbc : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      charBoundaryResidual (reducedPosCharFactor (d y) (T y))
        (reducedNegCharFactor (d y) (T y)) (R y) (S y) (U (y, t)) 0 = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 := by
  refine half_deriv_energyNormSq_nonpos_of_boundary_nonneg
    hΩ hP hA hC (fun _ ↦ contDiff_const) hU hpde hC_skew le_rfl (fun _ _ ↦ by simp) fun y hy ↦ ?_
  rw [zero_mul, sub_zero, ← dotProduct_symmetrize_mulVec]
  exact strong_homog_reducedCongrDiag_nonneg (hT y hy) (hdiag y hy) (hR y hy) (hbc y hy)

/-- **2. Continuous inviscid strong inhomogeneous nonlinear IBVP energy-rate bound.** -/
theorem inviscid_strong_inhomog_energy_rate_le_data {k : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)}
    {d : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {T : EuclideanSpace ℝ (Fin k) → Matrix ι ι ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C) (hU : ContDiff ℝ 1 U) (hG : Continuous G)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C 0 0 U x t = 0)
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0)
    (hT : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      IsUnit (T y))
    (hdiag : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (T y)ᵀ * symmetrize
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t)))) * T y = Matrix.diagonal (d y))
    (hR : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (1 - (R y)ᵀ * R y).PosDef)
    (hS : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (inhomogSchurComplement (R y) (S y)).PosSemidef)
    (hbc : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      charBoundaryResidual (reducedPosCharFactor (d y) (T y))
        (reducedNegCharFactor (d y) (T y)) (R y) (S y) (U (y, t)) (G (y, t)) = 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1] := by
  refine half_deriv_energyNormSq_le_boundary_data_of_ge_neg
    hΩ hP hA hC (fun _ ↦ contDiff_const) hU hpde hC_skew le_rfl (fun _ _ ↦ by simp)
    (integrableOn_rb_data_sq hΩ hG t) fun y hy ↦ ?_
  rw [zero_mul, sub_zero, ← dotProduct_symmetrize_mulVec]
  exact strong_inhomog_reducedCongrDiag_ge_neg
    (hT y hy) (hdiag y hy) (hR y hy) (hS y hy) (hbc y hy)

/-- **3. Continuous inviscid weak homogeneous nonlinear IBVP energy decay.** -/
theorem inviscid_weak_homog_energy_rate_nonpos {k : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {L ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)}
    {d : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {T : EuclideanSpace ℝ (Fin k) → Matrix ι ι ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C) (hU : ContDiff ℝ 1 U) (hψ : Continuous ψ)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C 0 0 U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)))
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0)
    (hT : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      IsUnit (T y))
    (hdiag : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (T y)ᵀ * symmetrize
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t)))) * T y = Matrix.diagonal (d y))
    (hR : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (1 - (R y)ᵀ * R y).PosSemidef)
    (hψ_eq : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      ψ y = charPenaltyVector (reducedPosCharFactor (d y) (T y))
        (reducedNegCharFactor (d y) (T y)) (R y) (S y) (U (y, t)) 0) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤ 0 := by
  refine lifted_half_deriv_energyNormSq_nonpos_of_boundary_nonneg
    hΩ hP hA hC (fun _ ↦ contDiff_const) hU hψ hpde hL hC_skew le_rfl (fun _ _ ↦ by simp)
    fun y hy ↦ ?_
  rw [zero_mul, sub_zero, ← dotProduct_symmetrize_mulVec, hψ_eq y hy]
  exact weak_homog_reducedCongrDiag_nonneg (S y) (hT y hy) (hdiag y hy) (hR y hy) (U (y, t))

/-- **4. Continuous inviscid weak inhomogeneous nonlinear IBVP energy-rate bound.** -/
theorem inviscid_weak_inhomog_energy_rate_le_data {k : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : Set (EuclideanSpace ℝ (Fin k))} {P : Matrix ι ι ℝ}
    {A : Fin k → (ι → ℝ) → Matrix ι ι ℝ} {C : (ι → ℝ) → Matrix ι ι ℝ}
    {U : EuclideanSpace ℝ (Fin k) × ℝ → (ι → ℝ)} {G : EuclideanSpace ℝ (Fin k) × ℝ → (κ → ℝ)}
    {L ψ : EuclideanSpace ℝ (Fin k) → (ι → ℝ)}
    {d : EuclideanSpace ℝ (Fin k) → (ι → ℝ)} {T : EuclideanSpace ℝ (Fin k) → Matrix ι ι ℝ}
    {R : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) (PosIndex (d y)) ℝ}
    {S : (y : EuclideanSpace ℝ (Fin k)) → Matrix (NegIndex (d y)) κ ℝ} {t : ℝ}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hP : P.IsSymm)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hC : Continuous C) (hU : ContDiff ℝ 1 U)
    (hG : Continuous G) (hψ : Continuous ψ)
    (hpde : ∀ x ∈ Ω, ibvpResidual P A C 0 0 U x t + L x = 0)
    (hL : ∫ x in Ω, U (x, t) ⬝ᵥ L x = boundaryLiftFunctional Ω ψ (fun x ↦ U (x, t)))
    (hC_skew : ∀ x ∈ Ω, C (U (x, t)) + (C (U (x, t)))ᵀ = 0)
    (hT : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      IsUnit (T y))
    (hdiag : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (T y)ᵀ * symmetrize
        (normalFluxMatrix (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω y)
          (fun i ↦ A i (U (y, t)))) * T y = Matrix.diagonal (d y))
    (hR : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (1 - (R y)ᵀ * R y).PosDef)
    (hS : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      (inhomogSchurComplement (R y) (S y)).PosSemidef)
    (hψ_eq : ∀ y ∈ TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
      ψ y = charPenaltyVector (reducedPosCharFactor (d y) (T y))
        (reducedNegCharFactor (d y) (T y)) (R y) (S y) (U (y, t)) (G (y, t))) :
    (1 / 2 : ℝ) * deriv (fun s ↦ energyNormSq P Ω (fun x ↦ U (x, s))) t ≤
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens (EuclideanSpace ℝ (Fin k))) Ω,
        G (y, t) ⬝ᵥ G (y, t) ∂μHE[k - 1] := by
  refine lifted_half_deriv_energyNormSq_le_boundary_data_of_ge_neg
    hΩ hP hA hC (fun _ ↦ contDiff_const) hU hψ hpde hL hC_skew le_rfl (fun _ _ ↦ by simp)
    (integrableOn_rb_data_sq hΩ hG t) fun y hy ↦ ?_
  rw [zero_mul, sub_zero, ← dotProduct_symmetrize_mulVec, hψ_eq y hy]
  exact weak_inhomog_reducedCongrDiag_ge_neg
    (hT y hy) (hdiag y hy) (hR y hy) (hS y hy) (U (y, t)) (G (y, t))

end ContinuousEnergyEstimates

end PDE

/-! ### 5. Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section

open Matrix

/-- Non-vacuity witness on `Fin 2`: there exist nonzero $2 \times 2$ matrices $R$ and $S$, with
$S$ invertible, jointly satisfying $(I - R^{\mathrm{T}} R).PosDef$ and
`(inhomogSchurComplement R S).PosSemidef`. -/
theorem exists_nonzero_posDef_and_inhomogSchurComplement_posSemidef_fin_two :
    ∃ R S : Matrix (Fin 2) (Fin 2) ℝ,
      R ≠ 0 ∧ S ≠ 0 ∧ IsUnit S ∧
        (1 - Rᵀ * R).PosDef ∧ (inhomogSchurComplement R S).PosSemidef := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 2 : ℝ), 1 / 3]
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 / 2 : ℝ), 1 / 2]
  have hR_ne : R ≠ 0 := fun h ↦ by simpa [R] using congrFun (congrFun h 0) 0
  have hS_ne : S ≠ 0 := fun h ↦ by simpa [S] using congrFun (congrFun h 0) 0
  have hS_unit : IsUnit S := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num [S]
  have h1R : 1 - Rᵀ * R = diagonal ![(3 / 4 : ℝ), 8 / 9] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, diagonal_mul_diagonal] <;> norm_num
  have hR_pd : (1 - Rᵀ * R).PosDef := by
    rw [h1R]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have h1R_inv : (1 - Rᵀ * R)⁻¹ = diagonal ![(4 / 3 : ℝ), 9 / 8] := by
    rw [h1R]; refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hschur : inhomogSchurComplement R S = diagonal ![(2 / 3 : ℝ), 23 / 32] := by
    rw [inhomogSchurComplement_def, h1R_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, S, diagonal_mul_diagonal] <;> norm_num
  have hS_psd : (inhomogSchurComplement R S).PosSemidef := by
    rw [hschur]; refine PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  exact ⟨R, S, hR_ne, hS_ne, hS_unit, hR_pd, hS_psd⟩

/-- Sharpness counterexample for the homogeneous contraction condition on `Fin 2`: when
$(1 - R^{\mathrm{T}} R).PosSemidef$ fails, there exist a characteristic splitting of $\tilde{A}$
and a boundary state $u$ satisfying $(A^- - R A^+) u = 0$ for which
$u^{\mathrm{T}} \tilde{A} u < 0$. -/
theorem exists_strong_homog_neg_of_not_posSemidef_fin_two :
    ∃ (A_tilde A_pos A_neg R : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ),
      (∀ v, v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v)) ∧
        ¬ (1 - Rᵀ * R).PosSemidef ∧ (A_neg - R * A_pos) *ᵥ u = 0 ∧ u ⬝ᵥ A_tilde *ᵥ u < 0 := by
  let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), -1]
  let A_pos : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
  let A_neg : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(0 : ℝ), 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2, 0]]
  let u : Fin 2 → ℝ := ![1, 2]
  have hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v) := fun v ↦ by
    simp only [A_tilde, A_pos, A_neg, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnot_psd : ¬ (1 - Rᵀ * R).PosSemidef := fun hpsd ↦ by
    have hnn : 0 ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ((1 - Rᵀ * R) *ᵥ ![1, 0]) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
    have hval : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ((1 - Rᵀ * R) *ᵥ ![1, 0]) = -3 := by
      simp [R, dotProduct, mulVec, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
    linarith
  have hbc : (A_neg - R * A_pos) *ᵥ u = 0 := by
    have hAp : A_pos *ᵥ u = ![1, 0] := by ext i; fin_cases i <;> simp [A_pos, u, mulVec_diagonal]
    have hAn : A_neg *ᵥ u = ![0, 2] := by ext i; fin_cases i <;> simp [A_neg, u, mulVec_diagonal]
    rw [sub_mulVec, ← mulVec_mulVec, hAp, hAn]
    ext i; fin_cases i <;> simp [R]
  have hquad : u ⬝ᵥ A_tilde *ᵥ u < 0 := by
    simp [A_tilde, u, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; norm_num
  exact ⟨A_tilde, A_pos, A_neg, R, u, hsplit, hnot_psd, hbc, hquad⟩

/-- Sharpness counterexample for the inhomogeneous Schur-complement condition on `Fin 2`: even when
$(I - R^{\mathrm{T}} R).PosDef$ holds and $S$ is invertible, if
`(inhomogSchurComplement R S).PosSemidef` fails, there exist a characteristic splitting of
$\tilde{A}$, state $u$, and data $g$ with `charBoundaryResidual A_pos A_neg R S u g = 0`
such that $u^{\mathrm{T}} \tilde{A} u < -g^{\mathrm{T}} g$. -/
theorem exists_strong_inhomog_lt_neg_of_not_posSemidef_schur_fin_two :
    ∃ (A_tilde A_pos A_neg R S : Matrix (Fin 2) (Fin 2) ℝ) (u g : Fin 2 → ℝ),
      (∀ v, v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v)) ∧
        R ≠ 0 ∧ IsUnit S ∧ (1 - Rᵀ * R).PosDef ∧ ¬ (inhomogSchurComplement R S).PosSemidef ∧
        charBoundaryResidual A_pos A_neg R S u g = 0 ∧ u ⬝ᵥ A_tilde *ᵥ u < -(g ⬝ᵥ g) := by
  let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), -1]
  let A_pos : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(1 : ℝ), 0]
  let A_neg : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(0 : ℝ), 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![(1 / 2 : ℝ), 0]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 2]
  let u : Fin 2 → ℝ := ![2, 3]
  let g : Fin 2 → ℝ := ![0, 1]
  have hsplit : ∀ v,
      v ⬝ᵥ A_tilde *ᵥ v = (A_pos *ᵥ v) ⬝ᵥ (A_pos *ᵥ v) - (A_neg *ᵥ v) ⬝ᵥ (A_neg *ᵥ v) := fun v ↦ by
    simp only [A_tilde, A_pos, A_neg, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hR_ne : R ≠ 0 := fun h ↦ by simpa [R] using congrFun (congrFun h 1) 0
  have hS_unit : IsUnit S := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num [S]
  have h1R : 1 - Rᵀ * R = diagonal ![(3 / 4 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hR_pd : (1 - Rᵀ * R).PosDef := by
    rw [h1R]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have h1R_inv : (1 - Rᵀ * R)⁻¹ = diagonal ![(4 / 3 : ℝ), 1] := by
    rw [h1R]; refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnot_schur : ¬ (inhomogSchurComplement R S).PosSemidef := fun hpsd ↦ by
    have hnn : 0 ≤ (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (inhomogSchurComplement R S *ᵥ ![0, 1]) := by
      simpa using hpsd.dotProduct_mulVec_nonneg (![0, 1] : Fin 2 → ℝ)
    have hval : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (inhomogSchurComplement R S *ᵥ ![0, 1]) =
        -(13 / 3 : ℝ) := by
      rw [inhomogSchurComplement_def, h1R_inv]
      simp [R, S, dotProduct, mulVec, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
    linarith
  have hbc : charBoundaryResidual A_pos A_neg R S u g = 0 := by
    have hAp : A_pos *ᵥ u = ![2, 0] := by ext i; fin_cases i <;> simp [A_pos, u, mulVec_diagonal]
    have hAn : A_neg *ᵥ u = ![0, 3] := by ext i; fin_cases i <;> simp [A_neg, u, mulVec_diagonal]
    have hSg : S *ᵥ g = ![0, 2] := by ext i; fin_cases i <;> simp [S, g, mulVec_diagonal]
    have hRAp : R *ᵥ ![2, 0] = ![0, 1] := by
      ext i; fin_cases i <;> simp [R, Matrix.vecHead]
    rw [charBoundaryResidual_eq_sub, hAp, hAn, hSg, hRAp]
    ext i; fin_cases i <;> simp; norm_num
  have hlt : u ⬝ᵥ A_tilde *ᵥ u < -(g ⬝ᵥ g) := by
    simp [A_tilde, u, g, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; norm_num
  exact ⟨A_tilde, A_pos, A_neg, R, S, u, g, hsplit, hR_ne, hS_unit, hR_pd, hnot_schur, hbc, hlt⟩

end

end Papers.arxiv_2503_05883

end
