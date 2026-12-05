module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, "A
   second-order numerical scheme for optimal control of non-linear Fokker-Planck equations and
   applications in social dynamics", arXiv:2503.09848, https://arxiv.org/abs/2503.09848.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ChangCooper.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# Two-Dimensional IMEX-RK2 Structure-Preserving Chang–Cooper Scheme

Formalization of Section 3.2 and the two-dimensional CFL positivity
condition of Albi and Calzola (`arXiv:2503.09848v2`), proved under standard Lean axioms:

1. **Two-stage second-order IMEX Runge–Kutta Butcher tableau**: `imexRK2Tableau`, proving
   shared stage nodes, node consistency, DIRK–explicit triangular structure, implicit stiff
   accuracy, failure of explicit stiff accuracy, and first- and second-order IMEX accuracy.
2. **Two-dimensional zero-flux Chang–Cooper spatial discretization**: interior interface fluxes
   `cc2DHorizFlux` and `cc2DVertFlux`, conservative flux-difference operator `cc2DOperator`,
   block matrix `cc2DMatrix`, Kronecker-sum identity in the separable case, discrete mass
   conservation, Metzler property, unconditional backward-Euler resolvent invertibility and
   entrywise nonnegativity, and exact capture of separable Maxwell–Boltzmann–Gibbs equilibria
   `cc2DSeparableGibbs`.
3. **Two-dimensional IMEX-RK2 time step and positivity CFL condition**: `imexChangCooper2DPredictor`
   and `imexChangCooper2DStep`, equivalence with the two-stage partitioned IMEX-RK2 recurrence,
   unconditional discrete mass conservation, exact steady-state preservation, and nonnegativity
   preservation under the diagonal bound and the 2D CFL step restriction
   `dt ≤ dv₁ * dv₂ / (κ * (dv₁ + dv₂))`.
-/

public section

open NumericalAnalysis
open scoped Kronecker Matrix

namespace Papers.arxiv_2503_09848

/-! ### 1. Two-Stage Second-Order IMEX Runge–Kutta Butcher Tableau -/

section IMEXRK2Tableau

/-- The 2-stage second-order IMEX Runge–Kutta Butcher tableau from Section 3.2:
implicit trapezoidal/Crank–Nicolson table `a = [[0, 0], [1/2, 1/2]]`, `b = [1/2, 1/2]`,
`c = [0, 1]`, paired with explicit Heun table `â = [[0, 0], [1, 0]]`, `b̂ = [1/2, 1/2]`,
`ĉ = [0, 1]`. -/
@[expose] noncomputable def imexRK2Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1 / 2
        | 1, 1 => 1 / 2
        | _, _ => 0
      weights := fun _ ↦ 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1
        | _, _ => 0
      weights := fun _ ↦ 1 / 2
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }

/-- Definitional expansion of `imexRK2Tableau`. -/
theorem imexRK2Tableau_def :
    imexRK2Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 1 / 2
          | 1, 1 => 1 / 2
          | _, _ => 0,
        fun _ ↦ 1 / 2, fun i ↦ match i.1 with | 0 => 0 | _ => 1⟩,
       ⟨Matrix.of fun i j ↦ match i.1, j.1 with
          | 1, 0 => 1
          | _, _ => 0,
        fun _ ↦ 1 / 2, fun i ↦ match i.1 with | 0 => 0 | _ => 1⟩⟩ := rfl

@[simp] theorem imexRK2Tableau_implicit_matrix_zero_zero :
    imexRK2Tableau.implicit.matrix 0 0 = 0 := rfl
@[simp] theorem imexRK2Tableau_implicit_matrix_zero_one :
    imexRK2Tableau.implicit.matrix 0 1 = 0 := rfl
@[simp] theorem imexRK2Tableau_implicit_matrix_one_zero :
    imexRK2Tableau.implicit.matrix 1 0 = 1 / 2 := rfl
@[simp] theorem imexRK2Tableau_implicit_matrix_one_one :
    imexRK2Tableau.implicit.matrix 1 1 = 1 / 2 := rfl
@[simp] theorem imexRK2Tableau_implicit_weights_apply (i : Fin 2) :
    imexRK2Tableau.implicit.weights i = 1 / 2 := rfl
@[simp] theorem imexRK2Tableau_implicit_nodes_zero :
    imexRK2Tableau.implicit.nodes 0 = 0 := rfl
@[simp] theorem imexRK2Tableau_implicit_nodes_one :
    imexRK2Tableau.implicit.nodes 1 = 1 := rfl
@[simp] theorem imexRK2Tableau_explicit_matrix_zero_zero :
    imexRK2Tableau.explicit.matrix 0 0 = 0 := rfl
@[simp] theorem imexRK2Tableau_explicit_matrix_zero_one :
    imexRK2Tableau.explicit.matrix 0 1 = 0 := rfl
@[simp] theorem imexRK2Tableau_explicit_matrix_one_zero :
    imexRK2Tableau.explicit.matrix 1 0 = 1 := rfl
@[simp] theorem imexRK2Tableau_explicit_matrix_one_one :
    imexRK2Tableau.explicit.matrix 1 1 = 0 := rfl
@[simp] theorem imexRK2Tableau_explicit_weights_apply (i : Fin 2) :
    imexRK2Tableau.explicit.weights i = 1 / 2 := rfl
@[simp] theorem imexRK2Tableau_explicit_nodes_zero :
    imexRK2Tableau.explicit.nodes 0 = 0 := rfl
@[simp] theorem imexRK2Tableau_explicit_nodes_one :
    imexRK2Tableau.explicit.nodes 1 = 1 := rfl

/-- `imexRK2Tableau` has shared stage nodes `c = ĉ = ![0, 1]`. -/
theorem imexRK2Tableau_hasSharedNodes : imexRK2Tableau.HasSharedNodes := rfl

/-- `imexRK2Tableau` is node-consistent (`∑_j a_{ij} = c_i`, `∑_j â_{ij} = ĉ_i`, `c = ĉ`). -/
theorem imexRK2Tableau_isNodeConsistent : imexRK2Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, imexRK2Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `imexRK2Tableau` is DIRK–explicit (diagonally implicit `A` and strictly lower-triangular
`Â`). -/
theorem imexRK2Tableau_isDIRKExplicit : imexRK2Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp_all

/-- The implicit tableau of `imexRK2Tableau` is stiffly accurate (`a_{2,j} = b_j = 1/2`), so the
final implicit stage `F²` coincides with the step update `f^{n+1}`. -/
theorem imexRK2Tableau_implicit_isStifflyAccurate :
    imexRK2Tableau.implicit.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> rfl

/-- The composite tableau `imexRK2Tableau` is not jointly stiffly accurate because its explicit
second stage (`â_{2,1} = 1, â_{2,2} = 0`) differs from the readout weights (`b̂ = [1/2, 1/2]`). -/
theorem not_imexRK2Tableau_isStifflyAccurate : ¬ imexRK2Tableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff]
  intro h
  have h0 := h.2 0
  simp at h0

/-- `imexRK2Tableau` satisfies the classical first-order IMEX conditions. -/
theorem imexRK2Tableau_isIMEXOrderOne : imexRK2Tableau.IsIMEXOrderOne := by
  rw [IMEXButcherTableau.isIMEXOrderOne_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderOne_iff]
  simp

/-- `imexRK2Tableau` satisfies all classical and coupled second-order IMEX Butcher conditions. -/
theorem imexRK2Tableau_isIMEXOrderTwo : imexRK2Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff_of_hasSharedNodes imexRK2Tableau_hasSharedNodes,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderTwo_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Fin.sum_univ_two]

end IMEXRK2Tableau

/-! ### 2. Two-Dimensional Zero-Flux Chang–Cooper Spatial Operator -/

section ChangCooper2D

/-- Effective interface drift coefficient `A = -P - u + ∂_v D` from Section 3.2. -/
@[expose] def cc2DDriftCoeff (P u dD : ℝ) : ℝ := -P - u + dD

/-- Definitional expansion of `cc2DDriftCoeff`. -/
theorem cc2DDriftCoeff_def (P u dD : ℝ) : cc2DDriftCoeff P u dD = -P - u + dD := rfl

@[simp]
theorem cc2DDriftCoeff_apply (P u dD : ℝ) : cc2DDriftCoeff P u dD = -P - u + dD := rfl

/-- Horizontal interior interface numerical flux `ℱ^{(1)}_{k+1/2, j}[f]` along the first axis. -/
@[expose] noncomputable def cc2DHorizFlux {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (dv₁ : ℝ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (k : Fin N₁) (j : Fin (N₂ + 1)) : ℝ :=
  changCooperFlux (A₁ (k, j)) (D₁ (k, j)) dv₁ (f (k.castSucc, j)) (f (k.succ, j))

/-- Definitional expansion of `cc2DHorizFlux`. -/
theorem cc2DHorizFlux_def {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (dv₁ : ℝ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (k : Fin N₁) (j : Fin (N₂ + 1)) :
    cc2DHorizFlux A₁ D₁ dv₁ f k j =
      changCooperFlux (A₁ (k, j)) (D₁ (k, j)) dv₁ (f (k.castSucc, j)) (f (k.succ, j)) := rfl

@[simp]
theorem cc2DHorizFlux_apply {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (dv₁ : ℝ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (k : Fin N₁) (j : Fin (N₂ + 1)) :
    cc2DHorizFlux A₁ D₁ dv₁ f k j =
      changCooperFlux (A₁ (k, j)) (D₁ (k, j)) dv₁ (f (k.castSucc, j)) (f (k.succ, j)) := rfl

/-- Vertical interior interface numerical flux `ℱ^{(2)}_{i, l+1/2}[f]` along the second axis. -/
@[expose] noncomputable def cc2DVertFlux {N₁ N₂ : ℕ}
    (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ) (dv₂ : ℝ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (i : Fin (N₁ + 1)) (l : Fin N₂) : ℝ :=
  changCooperFlux (B₂ (i, l)) (D₂ (i, l)) dv₂ (f (i, l.castSucc)) (f (i, l.succ))

/-- Definitional expansion of `cc2DVertFlux`. -/
theorem cc2DVertFlux_def {N₁ N₂ : ℕ}
    (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ) (dv₂ : ℝ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (i : Fin (N₁ + 1)) (l : Fin N₂) :
    cc2DVertFlux B₂ D₂ dv₂ f i l =
      changCooperFlux (B₂ (i, l)) (D₂ (i, l)) dv₂ (f (i, l.castSucc)) (f (i, l.succ)) := rfl

@[simp]
theorem cc2DVertFlux_apply {N₁ N₂ : ℕ}
    (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ) (dv₂ : ℝ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) (i : Fin (N₁ + 1)) (l : Fin N₂) :
    cc2DVertFlux B₂ D₂ dv₂ f i l =
      changCooperFlux (B₂ (i, l)) (D₂ (i, l)) dv₂ (f (i, l.castSucc)) (f (i, l.succ)) := rfl

/-- Conservative two-dimensional zero-flux Chang–Cooper spatial operator
`(ℱ^{(1)}_{i+1/2,j} - ℱ^{(1)}_{i-1/2,j}) / Δv₁ + (ℱ^{(2)}_{i,j+1/2} - ℱ^{(2)}_{i,j-1/2}) / Δv₂`
with zero boundary fluxes on all four edges (`Remark 2`). -/
@[expose] noncomputable def cc2DOperator {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) : ℝ :=
  ((if hR : (p.1 : ℕ) < N₁ then cc2DHorizFlux A₁ D₁ dv₁ f ⟨p.1, hR⟩ p.2 else 0) -
   (if hL : 0 < (p.1 : ℕ) then
     cc2DHorizFlux A₁ D₁ dv₁ f ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 else 0)) / dv₁ +
  ((if hU : (p.2 : ℕ) < N₂ then cc2DVertFlux B₂ D₂ dv₂ f p.1 ⟨p.2, hU⟩ else 0) -
   (if hD : 0 < (p.2 : ℕ) then
     cc2DVertFlux B₂ D₂ dv₂ f p.1 ⟨(p.2 : ℕ) - 1, by omega⟩ else 0)) / dv₂

/-- Definitional expansion of `cc2DOperator`. -/
theorem cc2DOperator_def {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    cc2DOperator A₁ D₁ B₂ D₂ dv₁ dv₂ f p =
      ((if hR : (p.1 : ℕ) < N₁ then cc2DHorizFlux A₁ D₁ dv₁ f ⟨p.1, hR⟩ p.2 else 0) -
       (if hL : 0 < (p.1 : ℕ) then
         cc2DHorizFlux A₁ D₁ dv₁ f ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 else 0)) / dv₁ +
      ((if hU : (p.2 : ℕ) < N₂ then cc2DVertFlux B₂ D₂ dv₂ f p.1 ⟨p.2, hU⟩ else 0) -
       (if hD : 0 < (p.2 : ℕ) then
         cc2DVertFlux B₂ D₂ dv₂ f p.1 ⟨(p.2 : ℕ) - 1, by omega⟩ else 0)) / dv₂ := rfl

@[simp]
theorem cc2DOperator_apply {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    cc2DOperator A₁ D₁ B₂ D₂ dv₁ dv₂ f p =
      ((if hR : (p.1 : ℕ) < N₁ then cc2DHorizFlux A₁ D₁ dv₁ f ⟨p.1, hR⟩ p.2 else 0) -
       (if hL : 0 < (p.1 : ℕ) then
         cc2DHorizFlux A₁ D₁ dv₁ f ⟨(p.1 : ℕ) - 1, by omega⟩ p.2 else 0)) / dv₁ +
      ((if hU : (p.2 : ℕ) < N₂ then cc2DVertFlux B₂ D₂ dv₂ f p.1 ⟨p.2, hU⟩ else 0) -
       (if hD : 0 < (p.2 : ℕ) then
         cc2DVertFlux B₂ D₂ dv₂ f p.1 ⟨(p.2 : ℕ) - 1, by omega⟩ else 0)) / dv₂ := rfl

/-- Line-by-line decomposition of `cc2DOperator` into horizontal and vertical 1D Chang–Cooper
matrix actions. -/
theorem cc2DOperator_eq_add_1d {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ)
    (i : Fin (N₁ + 1)) (j : Fin (N₂ + 1)) :
    cc2DOperator A₁ D₁ B₂ D₂ dv₁ dv₂ f (i, j) =
      (changCooper1DMatrix (fun k ↦ A₁ (k, j)) (fun k ↦ D₁ (k, j)) dv₁ *ᵥ
        (fun i' ↦ f (i', j))) i +
      (changCooper1DMatrix (fun l ↦ B₂ (i, l)) (fun l ↦ D₂ (i, l)) dv₂ *ᵥ
        (fun j' ↦ f (i, j'))) j := by
  rw [cc2DOperator_apply, changCooper1DMatrix_mulVec, changCooper1DMatrix_mulVec]
  rfl

/-- Matrix representation `ℒ_{2D}` of the two-dimensional zero-flux Chang–Cooper operator on
`Fin (N₁ + 1) × Fin (N₂ + 1)`. -/
@[expose] noncomputable def cc2DMatrix {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) :
    Matrix (Fin (N₁ + 1) × Fin (N₂ + 1)) (Fin (N₁ + 1) × Fin (N₂ + 1)) ℝ :=
  Matrix.of fun p q ↦
    (if p.2 = q.2 then
      changCooper1DMatrix (fun k ↦ A₁ (k, p.2)) (fun k ↦ D₁ (k, p.2)) dv₁ p.1 q.1
    else 0) +
    (if p.1 = q.1 then
      changCooper1DMatrix (fun l ↦ B₂ (p.1, l)) (fun l ↦ D₂ (p.1, l)) dv₂ p.2 q.2
    else 0)

/-- Definitional expansion of `cc2DMatrix`. -/
theorem cc2DMatrix_def {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (p q : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂ p q =
      (if p.2 = q.2 then
        changCooper1DMatrix (fun k ↦ A₁ (k, p.2)) (fun k ↦ D₁ (k, p.2)) dv₁ p.1 q.1
      else 0) +
      (if p.1 = q.1 then
        changCooper1DMatrix (fun l ↦ B₂ (p.1, l)) (fun l ↦ D₂ (p.1, l)) dv₂ p.2 q.2
      else 0) := rfl

@[simp]
theorem cc2DMatrix_apply {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (p q : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂ p q =
      (if p.2 = q.2 then
        changCooper1DMatrix (fun k ↦ A₁ (k, p.2)) (fun k ↦ D₁ (k, p.2)) dv₁ p.1 q.1
      else 0) +
      (if p.1 = q.1 then
        changCooper1DMatrix (fun l ↦ B₂ (p.1, l)) (fun l ↦ D₂ (p.1, l)) dv₂ p.2 q.2
      else 0) := rfl

/-- Matrix-vector multiplication by `cc2DMatrix` coincides with `cc2DOperator`. -/
theorem cc2DMatrix_mulVec {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂ *ᵥ f = cc2DOperator A₁ D₁ B₂ D₂ dv₁ dv₂ f := by
  ext ⟨i, j⟩
  rw [cc2DOperator_eq_add_1d]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, cc2DMatrix_apply, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp [ite_mul, zero_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    simp [ite_mul, zero_mul]

/-- For separable coefficients, `cc2DMatrix` equals the Kronecker sum `(L₁ ⊗ₖ 1) + (1 ⊗ₖ L₂)`. -/
theorem cc2DMatrix_separable_eq_kronecker {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ → ℝ) (B₂ D₂ : Fin N₂ → ℝ) (dv₁ dv₂ : ℝ) :
    cc2DMatrix (fun p : Fin N₁ × Fin (N₂ + 1) ↦ A₁ p.1)
      (fun p : Fin N₁ × Fin (N₂ + 1) ↦ D₁ p.1)
      (fun p : Fin (N₁ + 1) × Fin N₂ ↦ B₂ p.2)
      (fun p : Fin (N₁ + 1) × Fin N₂ ↦ D₂ p.2) dv₁ dv₂ =
      (changCooper1DMatrix A₁ D₁ dv₁ ⊗ₖ (1 : Matrix (Fin (N₂ + 1)) (Fin (N₂ + 1)) ℝ)) +
      ((1 : Matrix (Fin (N₁ + 1)) (Fin (N₁ + 1)) ℝ) ⊗ₖ changCooper1DMatrix B₂ D₂ dv₂) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [cc2DMatrix_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hj : j = j' <;> by_cases hi : i = i' <;> simp [hj, hi]

/-- **Exact two-dimensional discrete mass conservation** for `cc2DOperator`. -/
theorem sum_cc2DOperator_eq_zero {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1), cc2DOperator A₁ D₁ B₂ D₂ dv₁ dv₂ f p = 0 := by
  simp only [Fintype.sum_prod_type, cc2DOperator_eq_add_1d, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
      (changCooper1DMatrix (fun k ↦ A₁ (k, j)) (fun k ↦ D₁ (k, j)) dv₁ *ᵥ
        (fun i' ↦ f (i', j))) i) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact sum_changCooper1DMatrix_mulVec_eq_zero _ _ _ _
  have h2 : (∑ i : Fin (N₁ + 1), ∑ j : Fin (N₂ + 1),
      (changCooper1DMatrix (fun l ↦ B₂ (i, l)) (fun l ↦ D₂ (i, l)) dv₂ *ᵥ
        (fun j' ↦ f (i, j'))) j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact sum_changCooper1DMatrix_mulVec_eq_zero _ _ _ _
  rw [h1, h2, add_zero]

/-- Every column of `cc2DMatrix` sums to zero. -/
theorem colSum_cc2DMatrix_eq_zero {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ) (B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ : ℝ) (q : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1), cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂ p q = 0 := by
  have h := sum_cc2DOperator_eq_zero A₁ D₁ B₂ D₂ dv₁ dv₂ (Pi.single q 1)
  rw [← cc2DMatrix_mulVec] at h
  simpa using h

/-- **Metzler property of the two-dimensional Chang–Cooper matrix** (`D₁ > 0`, `D₂ > 0`,
`dv₁ > 0`, `dv₂ > 0`). -/
theorem isMetzler_cc2DMatrix {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ} {B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ : ℝ} (hD₁ : ∀ k j, 0 < D₁ (k, j)) (hD₂ : ∀ i l, 0 < D₂ (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) :
    (cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro p q hpq
  rw [cc2DMatrix_apply]
  refine add_nonneg ?_ ?_
  · split_ifs with hp2
    · have hp1 : p.1 ≠ q.1 := fun h1 ↦ hpq (Prod.ext h1 hp2)
      exact (isMetzler_changCooper1DMatrix (fun k ↦ hD₁ k p.2) hdv₁).offDiag hp1
    · exact le_rfl
  · split_ifs with hp1
    · have hp2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext hp1 h2)
      exact (isMetzler_changCooper1DMatrix (fun l ↦ hD₂ p.1 l) hdv₂).offDiag hp2
    · exact le_rfl

/-- **Unconditional invertibility** of `1 - τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂` for all `τ ≥ 0`. -/
theorem isUnit_one_sub_smul_cc2DMatrix {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ} {B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ τ : ℝ} (hD₁ : ∀ k j, 0 < D₁ (k, j)) (hD₂ : ∀ i l, 0 < D₂ (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hτ : 0 ≤ τ) :
    IsUnit (1 - τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂) :=
  (isMetzler_cc2DMatrix hD₁ hD₂ hdv₁ hdv₂).isUnit_one_sub_smul_of_colSum_eq_zero
    (colSum_cc2DMatrix_eq_zero A₁ D₁ B₂ D₂ dv₁ dv₂) hτ

/-- **Unconditional entrywise nonnegativity** of `(1 - τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂)⁻¹`
for all `τ ≥ 0`. -/
theorem isEntrywiseNonneg_inv_one_sub_smul_cc2DMatrix {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ} {B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ τ : ℝ} (hD₁ : ∀ k j, 0 < D₁ (k, j)) (hD₂ : ∀ i l, 0 < D₂ (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hτ : 0 ≤ τ) :
    ((1 - τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂)⁻¹).IsEntrywiseNonneg :=
  (isMetzler_cc2DMatrix hD₁ hD₂ hdv₁ hdv₂).isEntrywiseNonneg_inv_one_sub_smul_of_colSum_eq_zero
    (colSum_cc2DMatrix_eq_zero A₁ D₁ B₂ D₂ dv₁ dv₂) hτ

/-- **Unconditional mass conservation** of `(1 - τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂)⁻¹ *ᵥ f`
for all `τ ≥ 0`. -/
theorem sum_inv_one_sub_smul_cc2DMatrix_mulVec {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ} {B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ τ : ℝ} (hD₁ : ∀ k j, 0 < D₁ (k, j)) (hD₂ : ∀ i l, 0 < D₂ (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hτ : 0 ≤ τ)
    (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1),
      ((1 - τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂)⁻¹ *ᵥ f) p =
        ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1), f p :=
  (isMetzler_cc2DMatrix hD₁ hD₂ hdv₁ hdv₂).sum_inv_one_sub_smul_mulVec_of_colSum_eq_zero
    (colSum_cc2DMatrix_eq_zero A₁ D₁ B₂ D₂ dv₁ dv₂) hτ f

/-- Two-dimensional separable Maxwell–Boltzmann–Gibbs stationary distribution
`f^∞_{i,j} = f^{(1),∞}_i * f^{(2),∞}_j`. -/
@[expose] noncomputable def cc2DSeparableGibbs {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ → ℝ) (B₂ D₂ : Fin N₂ → ℝ) (dv₁ dv₂ : ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) : ℝ :=
  changCooperGibbsProfile A₁ D₁ dv₁ p.1 * changCooperGibbsProfile B₂ D₂ dv₂ p.2

/-- Definitional expansion of `cc2DSeparableGibbs`. -/
theorem cc2DSeparableGibbs_def {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ → ℝ) (B₂ D₂ : Fin N₂ → ℝ) (dv₁ dv₂ : ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ p =
      changCooperGibbsProfile A₁ D₁ dv₁ p.1 * changCooperGibbsProfile B₂ D₂ dv₂ p.2 := rfl

@[simp]
theorem cc2DSeparableGibbs_apply {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ → ℝ) (B₂ D₂ : Fin N₂ → ℝ) (dv₁ dv₂ : ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ p =
      changCooperGibbsProfile A₁ D₁ dv₁ p.1 * changCooperGibbsProfile B₂ D₂ dv₂ p.2 := rfl

/-- Every entry of `cc2DSeparableGibbs` is strictly positive. -/
theorem cc2DSeparableGibbs_pos {N₁ N₂ : ℕ}
    (A₁ D₁ : Fin N₁ → ℝ) (B₂ D₂ : Fin N₂ → ℝ) (dv₁ dv₂ : ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    0 < cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ p :=
  mul_pos (changCooperGibbsProfile_pos A₁ D₁ dv₁ p.1) (changCooperGibbsProfile_pos B₂ D₂ dv₂ p.2)

/-- **Exact capture of 2D separable Maxwell–Boltzmann–Gibbs stationary states** by
`cc2DOperator`. -/
theorem cc2DOperator_separableGibbs_eq_zero {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ → ℝ} {B₂ D₂ : Fin N₂ → ℝ} {dv₁ dv₂ : ℝ}
    (hD₁ : ∀ k, 0 < D₁ k) (hD₂ : ∀ l, 0 < D₂ l) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) :
    cc2DOperator (fun p : Fin N₁ × Fin (N₂ + 1) ↦ A₁ p.1)
      (fun p : Fin N₁ × Fin (N₂ + 1) ↦ D₁ p.1)
      (fun p : Fin (N₁ + 1) × Fin N₂ ↦ B₂ p.2)
      (fun p : Fin (N₁ + 1) × Fin N₂ ↦ D₂ p.2) dv₁ dv₂
      (cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂) = 0 := by
  ext ⟨i, j⟩
  rw [Pi.zero_apply, cc2DOperator_eq_add_1d]
  have hrow : (fun i' ↦ cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ (i', j)) =
      changCooperGibbsProfile B₂ D₂ dv₂ j • changCooperGibbsProfile A₁ D₁ dv₁ := by
    ext i'
    simp [cc2DSeparableGibbs_apply, mul_comm]
  have hcol : (fun j' ↦ cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ (i, j')) =
      changCooperGibbsProfile A₁ D₁ dv₁ i • changCooperGibbsProfile B₂ D₂ dv₂ := by
    ext j'
    simp [cc2DSeparableGibbs_apply]
  rw [hrow, hcol, Matrix.mulVec_smul, Matrix.mulVec_smul,
    changCooper1DMatrix_mulVec_gibbsProfile hD₁ hdv₁,
    changCooper1DMatrix_mulVec_gibbsProfile hD₂ hdv₂]
  simp

/-- Matrix form of exact 2D separable Gibbs equilibrium capture: `ℒ_{2D} *ᵥ f^∞ = 0`. -/
theorem cc2DMatrix_mulVec_separableGibbs_eq_zero {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ → ℝ} {B₂ D₂ : Fin N₂ → ℝ} {dv₁ dv₂ : ℝ}
    (hD₁ : ∀ k, 0 < D₁ k) (hD₂ : ∀ l, 0 < D₂ l) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) :
    cc2DMatrix (fun p : Fin N₁ × Fin (N₂ + 1) ↦ A₁ p.1)
      (fun p : Fin N₁ × Fin (N₂ + 1) ↦ D₁ p.1)
      (fun p : Fin (N₁ + 1) × Fin N₂ ↦ B₂ p.2)
      (fun p : Fin (N₁ + 1) × Fin N₂ ↦ D₂ p.2) dv₁ dv₂ *ᵥ
      cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ = 0 := by
  rw [cc2DMatrix_mulVec, cc2DOperator_separableGibbs_eq_zero hD₁ hD₂ hdv₁ hdv₂]

end ChangCooper2D

/-! ### 3. Two-Dimensional IMEX-RK2 Time Step and Positivity CFL Condition -/

section IMEXChangCooper2D

/-- Stage tuple `(F, G)` solving the duplicated partitioned IMEX Runge–Kutta system
`F^h = u₀ + dt • ∑_k a_{hk} • S(F^k, G^k)`, `G^h = u₀ + dt • ∑_k â_{hk} • S(F^k, G^k)`
from Section 3.2 (`\eqref{eq:fluxes_rk}`--line 464). -/
@[expose] def IsPartitionedIMEXStageSolution {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) : Prop :=
  (∀ h : Fin s, F h = u₀ + dt • ∑ k : Fin s, T.implicit.matrix h k • S (F k) (G k)) ∧
  (∀ h : Fin s, G h = u₀ + dt • ∑ k : Fin s, T.explicit.matrix h k • S (F k) (G k))

/-- Definitional expansion of `IsPartitionedIMEXStageSolution`. -/
theorem isPartitionedIMEXStageSolution_def {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) :
    IsPartitionedIMEXStageSolution T S dt u₀ F G =
      ((∀ h : Fin s, F h = u₀ + dt • ∑ k : Fin s, T.implicit.matrix h k • S (F k) (G k)) ∧
       (∀ h : Fin s, G h = u₀ + dt • ∑ k : Fin s, T.explicit.matrix h k • S (F k) (G k))) := rfl

@[simp]
theorem isPartitionedIMEXStageSolution_iff {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : IMEXButcherTableau s} {S : E → E → E} {dt : ℝ} {u₀ : E} {F G : Fin s → E} :
    IsPartitionedIMEXStageSolution T S dt u₀ F G ↔
      (∀ h : Fin s, F h = u₀ + dt • ∑ k : Fin s, T.implicit.matrix h k • S (F k) (G k)) ∧
      (∀ h : Fin s, G h = u₀ + dt • ∑ k : Fin s, T.explicit.matrix h k • S (F k) (G k)) := Iff.rfl

/-- Partitioned IMEX Runge–Kutta readout `f^{n+1} = u₀ + dt • ∑_k b_k • S(F^k, G^k)` for `f`. -/
@[expose] def partitionedIMEXFOut {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) : E :=
  u₀ + dt • ∑ k : Fin s, T.implicit.weights k • S (F k) (G k)

/-- Definitional expansion of `partitionedIMEXFOut`. -/
theorem partitionedIMEXFOut_def {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) :
    partitionedIMEXFOut T S dt u₀ F G =
      u₀ + dt • ∑ k : Fin s, T.implicit.weights k • S (F k) (G k) := rfl

@[simp]
theorem partitionedIMEXFOut_apply {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) :
    partitionedIMEXFOut T S dt u₀ F G =
      u₀ + dt • ∑ k : Fin s, T.implicit.weights k • S (F k) (G k) := rfl

/-- Partitioned IMEX Runge–Kutta readout `g^{n+1} = u₀ + dt • ∑_k b̂_k • S(F^k, G^k)` for `g`. -/
@[expose] def partitionedIMEXGOut {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) : E :=
  u₀ + dt • ∑ k : Fin s, T.explicit.weights k • S (F k) (G k)

/-- Definitional expansion of `partitionedIMEXGOut`. -/
theorem partitionedIMEXGOut_def {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) :
    partitionedIMEXGOut T S dt u₀ F G =
      u₀ + dt • ∑ k : Fin s, T.explicit.weights k • S (F k) (G k) := rfl

@[simp]
theorem partitionedIMEXGOut_apply {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (T : IMEXButcherTableau s) (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) :
    partitionedIMEXGOut T S dt u₀ F G =
      u₀ + dt • ∑ k : Fin s, T.explicit.weights k • S (F k) (G k) := rfl

/-- When `T.implicit.weights = T.explicit.weights`, the duplicated variable `g^{n+1}` coincides
with `f^{n+1}` (`partitionedIMEXGOut = partitionedIMEXFOut`). -/
theorem partitionedIMEXGOut_eq_partitionedIMEXFOut {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : IMEXButcherTableau s} (hw : T.implicit.weights = T.explicit.weights)
    (S : E → E → E) (dt : ℝ) (u₀ : E) (F G : Fin s → E) :
    partitionedIMEXGOut T S dt u₀ F G = partitionedIMEXFOut T S dt u₀ F G := by
  simp only [partitionedIMEXGOut_apply, partitionedIMEXFOut_apply, hw]

/-- When `T.implicit` is stiffly accurate, `partitionedIMEXFOut` coincides with the final implicit
stage `F (Fin.last s)`. -/
theorem partitionedIMEXFOut_eq_last_of_implicit_isStifflyAccurate {s : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {T : IMEXButcherTableau (s + 1)}
    (hSA : T.implicit.IsStifflyAccurate) {S : E → E → E} {dt : ℝ} {u₀ : E}
    {F G : Fin (s + 1) → E} (hFG : IsPartitionedIMEXStageSolution T S dt u₀ F G) :
    partitionedIMEXFOut T S dt u₀ F G = F (Fin.last s) := by
  rw [partitionedIMEXFOut_apply, hFG.1 (Fin.last s)]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hSA k]

/-- Explicit second-stage predictor `G² = f^n + dt • ℒ_{2D}[f^n] *ᵥ f^n` in the 2D IMEX-RK2
Chang–Cooper scheme. -/
@[expose] noncomputable def imexChangCooper2DPredictor {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ dt : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ :=
  f + dt • cc2DOperator (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ f

/-- Definitional expansion of `imexChangCooper2DPredictor`. -/
theorem imexChangCooper2DPredictor_def {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ dt : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f =
      f + dt • cc2DOperator (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ f := rfl

@[simp]
theorem imexChangCooper2DPredictor_apply {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ dt : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f p =
      f p + dt * cc2DOperator (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ f p := rfl

/-- Full two-dimensional IMEX-RK2 structure-preserving Chang–Cooper time step:
`f^{n+1} = (1 - (dt / 2) • ℒ_{2D}[G²])⁻¹ *ᵥ ((1 + (dt / 2) • ℒ_{2D}[f^n]) *ᵥ f^n)`. -/
@[expose] noncomputable def imexChangCooper2DStep {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ dt : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ :=
  let g₂ := imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f
  (1 - (dt / 2) • cc2DMatrix (A₁_fn g₂) (D₁_fn g₂) (B₂_fn g₂) (D₂_fn g₂) dv₁ dv₂)⁻¹ *ᵥ
    ((1 + (dt / 2) • cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂) *ᵥ f)

/-- Definitional expansion of `imexChangCooper2DStep`. -/
theorem imexChangCooper2DStep_def {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    (dv₁ dv₂ dt : ℝ) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f =
      let g₂ := imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f
      (1 - (dt / 2) • cc2DMatrix (A₁_fn g₂) (D₁_fn g₂) (B₂_fn g₂) (D₂_fn g₂) dv₁ dv₂)⁻¹ *ᵥ
        ((1 + (dt / 2) • cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂) *ᵥ f) := rfl

/-- **Exact equivalence with the 2-stage IMEX-RK2 stage recurrence** (`\eqref{eq:fluxes_rk}`--line
468): for any `dt ≥ 0`, `F = ![f^n, f^{n+1}]` and `G = ![f^n, G²]` solve the partitioned
IMEX-RK2 stage system with `f^{n+1} = g^{n+1} = F²`. -/
theorem imexChangCooper2DStep_isStageSolution {N₁ N₂ : ℕ}
    {A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ}
    {B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ dt : ℝ} (hD₁ : ∀ g k j, 0 < D₁_fn g (k, j))
    (hD₂ : ∀ g i l, 0 < D₂_fn g (i, l)) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    (hdt : 0 ≤ dt) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    let S := fun u v ↦ cc2DOperator (A₁_fn v) (D₁_fn v) (B₂_fn v) (D₂_fn v) dv₁ dv₂ u
    let F := ![f, imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f]
    let G := ![f, imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f]
    IsPartitionedIMEXStageSolution imexRK2Tableau S dt f F G ∧
      partitionedIMEXFOut imexRK2Tableau S dt f F G =
        imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f ∧
      partitionedIMEXGOut imexRK2Tableau S dt f F G =
        imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f := by
  dsimp only
  set S := fun u v ↦ cc2DOperator (A₁_fn v) (D₁_fn v) (B₂_fn v) (D₂_fn v) dv₁ dv₂ u
  set g₂ := imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f
  set f₁ := imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f
  set F : Fin 2 → Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ := ![f, f₁]
  set G : Fin 2 → Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ := ![f, g₂]
  set L₂ := cc2DMatrix (A₁_fn g₂) (D₁_fn g₂) (B₂_fn g₂) (D₂_fn g₂) dv₁ dv₂
  set L₀ := cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂
  have hunit : IsUnit (1 - (dt / 2) • L₂) :=
    isUnit_one_sub_smul_cc2DMatrix (hD₁ g₂) (hD₂ g₂) hdv₁ hdv₂ (by linarith)
  have hdet : IsUnit (1 - (dt / 2) • L₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hlin : (1 - (dt / 2) • L₂) *ᵥ f₁ = (1 + (dt / 2) • L₀) *ᵥ f := by
    have hf₁_def : f₁ = (1 - (dt / 2) • L₂)⁻¹ *ᵥ ((1 + (dt / 2) • L₀) *ᵥ f) := rfl
    rw [hf₁_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hf₁_eq : f₁ = f + dt • ((1 / 2 : ℝ) • S f f + (1 / 2 : ℝ) • S f₁ g₂) := by
    ext p
    have hp := congr_fun hlin p
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    have hL₂p : (L₂ *ᵥ f₁) p = S f₁ g₂ p := congr_fun (cc2DMatrix_mulVec _ _ _ _ _ _ f₁) p
    have hL₀p : (L₀ *ᵥ f) p = S f f p := congr_fun (cc2DMatrix_mulVec _ _ _ _ _ _ f) p
    rw [hL₂p, hL₀p] at hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hFG : IsPartitionedIMEXStageSolution imexRK2Tableau S dt f F G := by
    rw [isPartitionedIMEXStageSolution_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · fin_cases h
      · simp [Fin.sum_univ_two, F]
      · simp only [Fin.sum_univ_two, F, G]
        simpa [smul_add] using hf₁_eq
    · fin_cases h
      · simp [Fin.sum_univ_two, G]
      · simp [Fin.sum_univ_two, F, G, g₂, imexChangCooper2DPredictor_def, S]
  have hFout : partitionedIMEXFOut imexRK2Tableau S dt f F G = f₁ :=
    partitionedIMEXFOut_eq_last_of_implicit_isStifflyAccurate
      imexRK2Tableau_implicit_isStifflyAccurate hFG
  have hGout : partitionedIMEXGOut imexRK2Tableau S dt f F G = f₁ := by
    rw [partitionedIMEXGOut_eq_partitionedIMEXFOut rfl, hFout]
  exact ⟨hFG, hFout, hGout⟩

/-- **Unconditional discrete mass conservation** of `imexChangCooper2DStep`:
`∑_{i,j} f^{n+1}_{i,j} = ∑_{i,j} f^n_{i,j}` for every `dt ≥ 0`. -/
theorem sum_imexChangCooper2DStep_eq {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    {dv₁ dv₂ dt : ℝ} (hD₁ : ∀ g k j, 0 < D₁_fn g (k, j))
    (hD₂ : ∀ g i l, 0 < D₂_fn g (i, l)) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    (hdt : 0 ≤ dt) (f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) :
    ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1),
      imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f p =
        ∑ p : Fin (N₁ + 1) × Fin (N₂ + 1), f p := by
  set g₂ := imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f
  rw [imexChangCooper2DStep_def]
  dsimp only
  rw [sum_inv_one_sub_smul_cc2DMatrix_mulVec (hD₁ g₂) (hD₂ g₂) hdv₁ hdv₂ (by linarith)]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, cc2DMatrix_mulVec,
    sum_cc2DOperator_eq_zero, mul_zero, add_zero]

/-- **Exact steady-state preservation** of `imexChangCooper2DStep`: if `ℒ_{2D}[f^n] *ᵥ f^n = 0`,
then `imexChangCooper2DStep ... dt f^n = f^n` for all `dt ≥ 0`. -/
theorem imexChangCooper2DStep_fixed_of_steadyState {N₁ N₂ : ℕ}
    (A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ)
    (B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ)
    {dv₁ dv₂ dt : ℝ} (hD₁ : ∀ g k j, 0 < D₁_fn g (k, j))
    (hD₂ : ∀ g i l, 0 < D₂_fn g (i, l)) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    (hdt : 0 ≤ dt) {f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    (hstat : cc2DOperator (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ f = 0) :
    imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f = f := by
  have hg₂ : imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f = f := by
    rw [imexChangCooper2DPredictor_def, hstat, smul_zero, add_zero]
  set L₀ := cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂
  have hL₀f : L₀ *ᵥ f = 0 := by rw [cc2DMatrix_mulVec, hstat]
  have hunit : IsUnit (1 - (dt / 2) • L₀) :=
    isUnit_one_sub_smul_cc2DMatrix (hD₁ f) (hD₂ f) hdv₁ hdv₂ (by linarith)
  have hdet : IsUnit (1 - (dt / 2) • L₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hrhs : (1 + (dt / 2) • L₀) *ᵥ f = (1 - (dt / 2) • L₀) *ᵥ f := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      hL₀f, smul_zero, add_zero, sub_zero]
  rw [imexChangCooper2DStep_def]
  dsimp only
  rw [hg₂]
  change (1 - (dt / 2) • L₀)⁻¹ *ᵥ ((1 + (dt / 2) • L₀) *ᵥ f) = f
  rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Exact preservation of 2D separable Maxwell–Boltzmann–Gibbs stationary states** for
stationary drift-diffusion coefficients. -/
theorem imexChangCooper2DStep_fixed_of_separableGibbs {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ → ℝ} {B₂ D₂ : Fin N₂ → ℝ} {dv₁ dv₂ dt : ℝ}
    (hD₁ : ∀ k, 0 < D₁ k) (hD₂ : ∀ l, 0 < D₂ l) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    (hdt : 0 ≤ dt) :
    imexChangCooper2DStep
      (fun _ (p : Fin N₁ × Fin (N₂ + 1)) ↦ A₁ p.1)
      (fun _ (p : Fin N₁ × Fin (N₂ + 1)) ↦ D₁ p.1)
      (fun _ (p : Fin (N₁ + 1) × Fin N₂) ↦ B₂ p.2)
      (fun _ (p : Fin (N₁ + 1) × Fin N₂) ↦ D₂ p.2)
      dv₁ dv₂ dt (cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂) =
        cc2DSeparableGibbs A₁ D₁ B₂ D₂ dv₁ dv₂ :=
  imexChangCooper2DStep_fixed_of_steadyState _ _ _ _ (fun _ k _ ↦ hD₁ k) (fun _ _ l ↦ hD₂ l)
    hdv₁ hdv₂ hdt (cc2DOperator_separableGibbs_eq_zero hD₁ hD₂ hdv₁ hdv₂)

/-- **Exact explicit-step positivity criterion** for `1 + τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂`:
when `τ ≥ 0`, entrywise nonnegativity holds if and only if `τ * (-ℒ_{2D} p p) ≤ 1` at every cell
`p`. -/
theorem isEntrywiseNonneg_one_add_smul_cc2DMatrix_iff {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ} {B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ τ : ℝ} (hD₁ : ∀ k j, 0 < D₁ (k, j)) (hD₂ : ∀ i l, 0 < D₂ (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hτ : 0 ≤ τ) :
    (1 + τ • cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂).IsEntrywiseNonneg ↔
      ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
        τ * (-cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂ p p) ≤ 1 := by
  rw [Matrix.isEntrywiseNonneg_iff]
  refine ⟨fun hpos p ↦ ?_, fun hdiag p q ↦ ?_⟩
  · have hpp := hpos p p
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] at hpp
    linarith
  · by_cases hpq : p = q
    · subst hpq
      have hpp := hdiag p
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      linarith
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hpq, Matrix.smul_apply, smul_eq_mul,
        zero_add]
      exact mul_nonneg hτ ((isMetzler_cc2DMatrix hD₁ hD₂ hdv₁ hdv₂).offDiag hpq)

/-- **Nonnegativity preservation under the 2D diagonal CFL step bound**
`(dt / 2) * (-ℒ_{2D}[f^n] p p) ≤ 1`. -/
theorem imexChangCooper2DStep_nonneg_of_diag_bound {N₁ N₂ : ℕ}
    {A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ}
    {B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ dt : ℝ} (hD₁ : ∀ g k j, 0 < D₁_fn g (k, j))
    (hD₂ : ∀ g i l, 0 < D₂_fn g (i, l)) (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    (hdt : 0 ≤ dt) {f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    (hdiag : ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
      (dt / 2) * (-cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ p p) ≤ 1)
    (hf : ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1), 0 ≤ f p) :
    ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
      0 ≤ imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f p := by
  have hdt2 : 0 ≤ dt / 2 := by linarith
  set g₂ := imexChangCooper2DPredictor A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f
  have hexp_pos :=
    (isEntrywiseNonneg_one_add_smul_cc2DMatrix_iff (hD₁ f) (hD₂ f) hdv₁ hdv₂ hdt2).mpr hdiag
  have himp_pos :=
    isEntrywiseNonneg_inv_one_sub_smul_cc2DMatrix (A₁ := A₁_fn g₂) (D₁ := D₁_fn g₂)
      (B₂ := B₂_fn g₂) (D₂ := D₂_fn g₂) (hD₁ g₂) (hD₂ g₂) hdv₁ hdv₂ hdt2
  rw [imexChangCooper2DStep_def]
  dsimp only
  exact himp_pos.mulVec_nonneg (hexp_pos.mulVec_nonneg hf)

private lemma bernoulliFun_le_one_add_abs (z : ℝ) : bernoulliFun z ≤ 1 + |z| := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have hexp : -z < Real.exp (-z) - 1 := by linarith [Real.add_one_lt_exp hpos.ne']
    have hB_neg : bernoulliFun (-z) ≤ 1 := by
      rw [bernoulliFun_of_ne_zero hpos.ne']
      exact (div_le_one (hpos.trans hexp)).mpr hexp.le
    have hdiff := bernoulliFun_neg_sub_self z
    rw [abs_of_neg hz]
    linarith
  · simp
  · have hexp : z < Real.exp z - 1 := by linarith [Real.add_one_lt_exp hz.ne']
    have hB : bernoulliFun z ≤ 1 := by
      rw [bernoulliFun_of_ne_zero hz.ne']
      exact (div_le_one (hz.trans hexp)).mpr hexp.le
    have habs : 0 ≤ |z| := abs_nonneg z
    linarith

private lemma neg_changCooper1DMatrix_diag_le {N : ℕ} {A D : Fin N → ℝ} {h Amax Dmax : ℝ}
    (hD : ∀ k, 0 < D k) (hh : 0 < h) (hAmax : 0 ≤ Amax) (hDmax : 0 ≤ Dmax)
    (hA_le : ∀ k, |A k| ≤ Amax) (hD_le : ∀ k, D k ≤ Dmax) (i : Fin (N + 1)) :
    -changCooper1DMatrix A D h i i ≤ 2 * (Dmax / h ^ 2 + Amax / h) := by
  let ei : Fin (N + 1) → ℝ := Pi.single i 1
  have hentry : changCooper1DMatrix A D h i i = (changCooper1DMatrix A D h *ᵥ ei) i := by
    simp [ei]
  rw [hentry, changCooper1DMatrix_mulVec]
  have hflux_bound : ∀ (k : Fin N) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      -(σ * changCooper1DFluxVec A D h ei k) ≤ Dmax / h + Amax := by
    intro k σ hσ
    rw [changCooper1DFluxVec_def, changCooperFlux_eq_bernoulli (hD k) hh]
    set lam : ℝ := h * A k / D k
    have hDh_nn : 0 ≤ D k / h := div_nonneg (hD k).le hh.le
    have hBp_nn : 0 ≤ bernoulliFun lam := (bernoulliFun_pos lam).le
    have hBn_nn : 0 ≤ bernoulliFun (-lam) := (bernoulliFun_pos (-lam)).le
    have habs_lam : |lam| = h * |A k| / D k := by
      dsimp [lam]
      rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (hD k)]
    have hterm_le : ∀ z : ℝ, |z| = h * |A k| / D k →
        (D k / h) * bernoulliFun z ≤ Dmax / h + Amax := by
      intro z hz
      have hB_le : bernoulliFun z ≤ 1 + h * |A k| / D k := by
        simpa [hz] using bernoulliFun_le_one_add_abs z
      have hmul := mul_le_mul_of_nonneg_left hB_le hDh_nn
      have hDk_ne : D k ≠ 0 := (hD k).ne'
      have hh_ne : h ≠ 0 := hh.ne'
      have hid : (D k / h) * (1 + h * |A k| / D k) = D k / h + |A k| := by
        field_simp [hDk_ne, hh_ne]
      have hD_div : D k / h ≤ Dmax / h := div_le_div_of_nonneg_right (hD_le k) hh.le
      have hA_k := hA_le k
      linarith
    have hR_le : (D k / h) * bernoulliFun (-lam) ≤ Dmax / h + Amax :=
      hterm_le (-lam) (by rw [abs_neg, habs_lam])
    have hL_le : (D k / h) * bernoulliFun lam ≤ Dmax / h + Amax :=
      hterm_le lam habs_lam
    have h1 : ei k.castSucc ≤ 1 := by
      dsimp [ei]; simp only [Pi.single_apply]; split_ifs <;> norm_num
    have h2 : ei k.succ ≤ 1 := by
      dsimp [ei]; simp only [Pi.single_apply]; split_ifs <;> norm_num
    have h1_nn : (0 : ℝ) ≤ ei k.castSucc := by
      dsimp [ei]; simp only [Pi.single_apply]; split_ifs <;> norm_num
    have h2_nn : (0 : ℝ) ≤ ei k.succ := by
      dsimp [ei]; simp only [Pi.single_apply]; split_ifs <;> norm_num
    rcases hσ with rfl | rfl
    · have h_nonneg : 0 ≤ (D k / h) * (bernoulliFun (-lam) * ei k.succ) :=
        mul_nonneg hDh_nn (mul_nonneg hBn_nn h2_nn)
      have h_le : (D k / h) * (bernoulliFun lam * ei k.castSucc) ≤ Dmax / h + Amax := by
        calc (D k / h) * (bernoulliFun lam * ei k.castSucc)
            ≤ (D k / h) * (bernoulliFun lam * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hBp_nn) hDh_nn
          _ = (D k / h) * bernoulliFun lam := by ring
          _ ≤ Dmax / h + Amax := hL_le
      linarith
    · have h_nonneg : 0 ≤ (D k / h) * (bernoulliFun lam * ei k.castSucc) :=
        mul_nonneg hDh_nn (mul_nonneg hBp_nn h1_nn)
      have h_le : (D k / h) * (bernoulliFun (-lam) * ei k.succ) ≤ Dmax / h + Amax := by
        calc (D k / h) * (bernoulliFun (-lam) * ei k.succ)
            ≤ (D k / h) * (bernoulliFun (-lam) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hBn_nn) hDh_nn
          _ = (D k / h) * bernoulliFun (-lam) := by ring
          _ ≤ Dmax / h + Amax := hR_le
      linarith
  have hbound_nn : 0 ≤ Dmax / h + Amax := by positivity
  have hR_term :
      -(if hR : (i : ℕ) < N then changCooper1DFluxVec A D h ei ⟨i, hR⟩ else 0) ≤
        Dmax / h + Amax := by
    split_ifs with hR
    · simpa using hflux_bound ⟨i, hR⟩ 1 (Or.inl rfl)
    · simpa using hbound_nn
  have hL_term :
      (if hL : 0 < (i : ℕ) then
        changCooper1DFluxVec A D h ei ⟨(i : ℕ) - 1, by omega⟩ else 0) ≤
        Dmax / h + Amax := by
    split_ifs with hL
    · simpa using hflux_bound ⟨(i : ℕ) - 1, by omega⟩ (-1) (Or.inr rfl)
    · simpa using hbound_nn
  have hnum :
      -((if hR : (i : ℕ) < N then changCooper1DFluxVec A D h ei ⟨i, hR⟩ else 0) -
        (if hL : 0 < (i : ℕ) then
          changCooper1DFluxVec A D h ei ⟨(i : ℕ) - 1, by omega⟩ else 0)) ≤
        2 * (Dmax / h + Amax) := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum hh.le
  have hdiv_eq :
      -(((if hR : (i : ℕ) < N then changCooper1DFluxVec A D h ei ⟨i, hR⟩ else 0) -
         (if hL : 0 < (i : ℕ) then
           changCooper1DFluxVec A D h ei ⟨(i : ℕ) - 1, by omega⟩ else 0)) / h) =
      (-((if hR : (i : ℕ) < N then changCooper1DFluxVec A D h ei ⟨i, hR⟩ else 0) -
         (if hL : 0 < (i : ℕ) then
           changCooper1DFluxVec A D h ei ⟨(i : ℕ) - 1, by omega⟩ else 0))) / h :=
    (neg_div _ _).symm
  have hrhs_eq : (2 * (Dmax / h + Amax)) / h = 2 * (Dmax / h ^ 2 + Amax / h) := by
    field_simp [hh.ne']
  linarith

/-- Explicit upper bound on the negative diagonal entries `-ℒ_{2D} p p` of the 2D Chang–Cooper
matrix in terms of grid spacings and drift-diffusion suprema. -/
theorem neg_cc2DMatrix_diag_le {N₁ N₂ : ℕ}
    {A₁ D₁ : Fin N₁ × Fin (N₂ + 1) → ℝ} {B₂ D₂ : Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ Amax₁ Dmax₁ Bmax₂ Dmax₂ : ℝ}
    (hD₁ : ∀ k j, 0 < D₁ (k, j)) (hD₂ : ∀ i l, 0 < D₂ (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂)
    (hAmax₁ : 0 ≤ Amax₁) (hDmax₁ : 0 ≤ Dmax₁)
    (hBmax₂ : 0 ≤ Bmax₂) (hDmax₂ : 0 ≤ Dmax₂)
    (hA₁_le : ∀ k j, |A₁ (k, j)| ≤ Amax₁) (hD₁_le : ∀ k j, D₁ (k, j) ≤ Dmax₁)
    (hB₂_le : ∀ i l, |B₂ (i, l)| ≤ Bmax₂) (hD₂_le : ∀ i l, D₂ (i, l) ≤ Dmax₂)
    (p : Fin (N₁ + 1) × Fin (N₂ + 1)) :
    -cc2DMatrix A₁ D₁ B₂ D₂ dv₁ dv₂ p p ≤
      2 * (Dmax₁ / dv₁ ^ 2 + Amax₁ / dv₁ + Dmax₂ / dv₂ ^ 2 + Bmax₂ / dv₂) := by
  have h1 := neg_changCooper1DMatrix_diag_le (fun k ↦ hD₁ k p.2) hdv₁ hAmax₁ hDmax₁
    (fun k ↦ hA₁_le k p.2) (fun k ↦ hD₁_le k p.2) p.1
  have h2 := neg_changCooper1DMatrix_diag_le (fun l ↦ hD₂ p.1 l) hdv₂ hBmax₂ hDmax₂
    (fun l ↦ hB₂_le p.1 l) (fun l ↦ hD₂_le p.1 l) p.2
  simp only [cc2DMatrix_apply, ↓reduceIte]
  linarith

/-- **Positivity preservation under the 2D CFL step bound**
`dt ≤ dv₁ * dv₂ / (κ * (dv₁ + dv₂))` (Section 3.2, 2D extension of Pareschi–Zanella):
whenever `Dmax₁ / dv₁ + Amax₁ ≤ κ` and `Dmax₂ / dv₂ + Bmax₂ ≤ κ`, every cell value of
`f^{n+1}` remains nonnegative. -/
theorem imexChangCooper2DStep_nonneg_of_cfl {N₁ N₂ : ℕ}
    {A₁_fn D₁_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin N₁ × Fin (N₂ + 1) → ℝ}
    {B₂_fn D₂_fn : (Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ) → Fin (N₁ + 1) × Fin N₂ → ℝ}
    {dv₁ dv₂ dt Amax₁ Dmax₁ Bmax₂ Dmax₂ κ : ℝ}
    (hD₁ : ∀ g k j, 0 < D₁_fn g (k, j)) (hD₂ : ∀ g i l, 0 < D₂_fn g (i, l))
    (hdv₁ : 0 < dv₁) (hdv₂ : 0 < dv₂) (hdt : 0 ≤ dt) (hκ : 0 < κ)
    (hAmax₁ : 0 ≤ Amax₁) (hDmax₁ : 0 ≤ Dmax₁)
    (hBmax₂ : 0 ≤ Bmax₂) (hDmax₂ : 0 ≤ Dmax₂)
    {f : Fin (N₁ + 1) × Fin (N₂ + 1) → ℝ}
    (hA₁_le : ∀ k j, |A₁_fn f (k, j)| ≤ Amax₁) (hD₁_le : ∀ k j, D₁_fn f (k, j) ≤ Dmax₁)
    (hB₂_le : ∀ i l, |B₂_fn f (i, l)| ≤ Bmax₂) (hD₂_le : ∀ i l, D₂_fn f (i, l) ≤ Dmax₂)
    (hκ₁ : Dmax₁ / dv₁ + Amax₁ ≤ κ)
    (hκ₂ : Dmax₂ / dv₂ + Bmax₂ ≤ κ)
    (hcfl : dt ≤ dv₁ * dv₂ / (κ * (dv₁ + dv₂)))
    (hf : ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1), 0 ≤ f p) :
    ∀ p : Fin (N₁ + 1) × Fin (N₂ + 1),
      0 ≤ imexChangCooper2DStep A₁_fn D₁_fn B₂_fn D₂_fn dv₁ dv₂ dt f p := by
  refine imexChangCooper2DStep_nonneg_of_diag_bound hD₁ hD₂ hdv₁ hdv₂ hdt (fun p ↦ ?_) hf
  have hdiag := neg_cc2DMatrix_diag_le (hD₁ f) (hD₂ f) hdv₁ hdv₂ hAmax₁ hDmax₁ hBmax₂ hDmax₂
    hA₁_le hD₁_le hB₂_le hD₂_le p
  have hrate₁ : Dmax₁ / dv₁ ^ 2 + Amax₁ / dv₁ ≤ κ / dv₁ := by
    have hdiv := div_le_div_of_nonneg_right hκ₁ hdv₁.le
    have hid : (Dmax₁ / dv₁ + Amax₁) / dv₁ = Dmax₁ / dv₁ ^ 2 + Amax₁ / dv₁ := by
      field_simp [hdv₁.ne']
    linarith
  have hrate₂ : Dmax₂ / dv₂ ^ 2 + Bmax₂ / dv₂ ≤ κ / dv₂ := by
    have hdiv := div_le_div_of_nonneg_right hκ₂ hdv₂.le
    have hid : (Dmax₂ / dv₂ + Bmax₂) / dv₂ = Dmax₂ / dv₂ ^ 2 + Bmax₂ / dv₂ := by
      field_simp [hdv₂.ne']
    linarith
  have hsum_rate :
      Dmax₁ / dv₁ ^ 2 + Amax₁ / dv₁ + Dmax₂ / dv₂ ^ 2 + Bmax₂ / dv₂ ≤
        κ * (dv₁ + dv₂) / (dv₁ * dv₂) := by
    have hadd : κ / dv₁ + κ / dv₂ = κ * (dv₁ + dv₂) / (dv₁ * dv₂) := by
      field_simp [hdv₁.ne', hdv₂.ne']
      ring
    linarith
  have hstep1 :
      (dt / 2) * (-cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ p p) ≤
        dt * (κ * (dv₁ + dv₂) / (dv₁ * dv₂)) := by
    have hdt2_nn : 0 ≤ dt / 2 := by linarith
    calc (dt / 2) * (-cc2DMatrix (A₁_fn f) (D₁_fn f) (B₂_fn f) (D₂_fn f) dv₁ dv₂ p p)
        ≤ (dt / 2) * (2 * (Dmax₁ / dv₁ ^ 2 + Amax₁ / dv₁ + Dmax₂ / dv₂ ^ 2 + Bmax₂ / dv₂)) :=
          mul_le_mul_of_nonneg_left hdiag hdt2_nn
      _ = dt * (Dmax₁ / dv₁ ^ 2 + Amax₁ / dv₁ + Dmax₂ / dv₂ ^ 2 + Bmax₂ / dv₂) := by ring
      _ ≤ dt * (κ * (dv₁ + dv₂) / (dv₁ * dv₂)) :=
          mul_le_mul_of_nonneg_left hsum_rate hdt
  have hden_pos : 0 < κ * (dv₁ + dv₂) := mul_pos hκ (add_pos hdv₁ hdv₂)
  have hnum_pos : 0 < dv₁ * dv₂ := mul_pos hdv₁ hdv₂
  have hrate_nn : 0 ≤ κ * (dv₁ + dv₂) / (dv₁ * dv₂) := div_nonneg hden_pos.le hnum_pos.le
  have hstep2 :
      dt * (κ * (dv₁ + dv₂) / (dv₁ * dv₂)) ≤
        (dv₁ * dv₂ / (κ * (dv₁ + dv₂))) * (κ * (dv₁ + dv₂) / (dv₁ * dv₂)) :=
    mul_le_mul_of_nonneg_right hcfl hrate_nn
  have hcancel :
      (dv₁ * dv₂ / (κ * (dv₁ + dv₂))) * (κ * (dv₁ + dv₂) / (dv₁ * dv₂)) = 1 := by
    field_simp [hden_pos.ne', hnum_pos.ne']
  linarith

end IMEXChangCooper2D

end Papers.arxiv_2503_09848
