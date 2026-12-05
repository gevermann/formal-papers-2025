module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Hamid R.
   Rabiee, "Momentum-based Accelerated Algorithm for Distributed Optimization under Sector-Bound
   Nonlinearity", arXiv:2506.22855 (v1), https://arxiv.org/abs/2506.22855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Problem Formulation, Assumptions, and HBNP-GT Dynamics (`arXiv:2506.22855v1`)

Core mathematical definitions and verified standing constructions from Section 2 (`sec_prob`),
Section 3 (`sec_alg`), and Figures 1–2 (`fig_remov`, `fig_sector`) of Doostmohammadian and
Rabiee (2025), *Momentum-based Accelerated Algorithm for Distributed Optimization under
Sector-Bound Nonlinearity* (`arXiv:2506.22855v1`).

## Main declarations

- Cost objectives & differential operators (`eq_prob`, `eq_fij`): `globalCost`, `localCost`,
  `euclideanGrad`, `euclideanHessian`.
- Assumption 1 (`ass_nonconv`, `eq_ass1`, `eq_ass2`): `hessianBlockDiag`, `onesKronId`,
  `AssumpNonconv`, `AssumpNonconvAt`.
- Assumption 2 (`ass_net`) & Figure 1 (`fig_remov`): `AssumpNet`, `paperLaplacian`,
  `sum_weighted_diff_eq_zero`, `figRemovBefore`, `figRemovAfter`,
  `figRemov_link_failure_witness`.
- Assumption 3 (`ass_nonlin`, `eq_sector`) & clipping (`eq_hl_sat`):
  `IsOddSignPreservingSectorBound`, `clippedMap`, `clippedSectorExtension`.
- Algorithm 1 / HBNP-GT ODE & linearized matrix (`alg_1`, `eq_xdot_g`, `eq_ydot_g`, `eq_xdot_g2`,
  `eq_M_g`, `eq_Mg`): `IsHbnpGtTraj`, `isHbnpGtTraj_x_ode_iff_momentumForm`,
  `paperSystemMatrix`, `paperSystemMatrixBase`, `paperSystemMatrixPert`,
  `paperSystemMatrix_eq_add_pert`.
- Standing-hypothesis non-vacuity (`standingHypotheses_nonvacuous`).

## Source correspondence

- `elsarticle_MomentOpt_rev1.tex` (`arXiv:2506.22855v1`):
  - `\label{eq_prob}`, `\label{eq_fij}`: `globalCost`, `localCost`.
  - `\label{ass_nonconv}`, `\label{eq_ass2}`: `hessianBlockDiag`,
    `onesKronId`, `AssumpNonconvAt`, `AssumpNonconv`.
  - `\label{ass_net}`, `\label{fig_remov}`: `AssumpNet`, `paperLaplacian`, `figRemovBefore`,
    `figRemovAfter`, `figRemov_link_failure_witness`.
  - `\label{ass_nonlin}`, `\label{fig_sector}`:
    `IsOddSignPreservingSectorBound`.
  - `\label{eq_xdot_g}`, `\label{alg_1}`:
    `IsHbnpGtTraj`, `isHbnpGtTraj_x_ode_iff_momentumForm`.
  - `\label{eq_M_g}`, `\label{eq_Mg}`: `paperSystemMatrix`, `paperSystemMatrixBase`,
    `paperSystemMatrixPert`, `paperSystemMatrix_eq_add_pert`.

## Formalization Notes

- In `\eqref{eq_sector}`, the sector bound $\underline{\kappa}\mathbf{x} \le g(\mathbf{x}) \le
  \overline{\kappa}\mathbf{x}$ omits the sign reversal on negative inputs shown in Figure 2;
  `IsOddSignPreservingSectorBound` captures the intended odd sector-bound
  condition $\underline{\kappa} x \le g(x) \le \overline{\kappa} x$ for $x \ge 0$ (equivalently
  $\underline{\kappa} x^2 \le x g(x) \le \overline{\kappa} x^2$ for all $x$).
- In `\eqref{eq_hl_sat}`, the negative saturation branch is printed as $\rho$ instead of $-\rho$;
  `clippedMap` uses the standard odd clamp $\max(-\rho, \min(\rho, z))$.
-/

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2506_22855

@[expose] public section

/-! ### 1. Global/Local Objectives, Gradients, and Hessians (`eq_prob`, `eq_fij`) -/

section ObjectivesAndCalculus

variable {V : Type*} [Fintype V]

/-- Global distributed optimization objective `F(x) = (card V)⁻¹ * ∑ i, f i x` (`\eqref{eq_prob}`).
Totalized to `0` when `V` is empty; callers require `[Nonempty V]`. -/
noncomputable def globalCost {m : ℕ} (f : V → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x

theorem globalCost_def {m : ℕ} (f : V → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    globalCost f x = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x := rfl

@[simp] theorem globalCost_apply {m : ℕ} (f : V → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    globalCost f x = (∑ i : V, f i x) / Fintype.card V := by
  rw [globalCost_def, div_eq_inv_mul]

/-- Local node objective `f_i(x_i) = (mᵢ)⁻¹ * ∑ j, fᵢⱼ(x_i)` (`\eqref{eq_fij}`). -/
noncomputable def localCost {ι : Type*} [Fintype ι] {m : ℕ}
    (fij : ι → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, fij j x

theorem localCost_def {ι : Type*} [Fintype ι] {m : ℕ}
    (fij : ι → (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    localCost fij x = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, fij j x := rfl

/-- Coordinate partial derivative `(∇f(x))_k = D_x f(e_k)` on `Fin m → ℝ`. -/
noncomputable def euclideanGrad {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun k ↦ fderiv ℝ f x (Pi.single k 1)

theorem euclideanGrad_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    euclideanGrad f x = fun k ↦ fderiv ℝ f x (Pi.single k 1) := rfl

@[simp] theorem euclideanGrad_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (k : Fin m) :
    euclideanGrad f x k = fderiv ℝ f x (Pi.single k 1) := rfl

/-- Coordinate Hessian matrix `(∇² f(x))_{a,b} = D_x (y ↦ (∇f(y))_b)(e_a)` on `Fin m → ℝ`. -/
noncomputable def euclideanHessian {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ euclideanGrad f y b) x (Pi.single a 1)

theorem euclideanHessian_def {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    euclideanHessian f x =
      Matrix.of fun a b ↦ fderiv ℝ (fun y ↦ euclideanGrad f y b) x (Pi.single a 1) := rfl

@[simp] theorem euclideanHessian_apply {m : ℕ} (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ)
    (a b : Fin m) :
    euclideanHessian f x a b = fderiv ℝ (fun y ↦ euclideanGrad f y b) x (Pi.single a 1) := rfl

end ObjectivesAndCalculus

/-! ### 2. Assumption 1: Block-Diagonal Hessian Conditions (`ass_nonconv`) -/

section AssumptionOne

section BlockDiag

variable {V : Type*} [DecidableEq V]

/-- Block-diagonal matrix `diag[Hᵢ]` indexed by `V × Fin m`. -/
def hessianBlockDiag {m : ℕ} (Hblk : V → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (V × Fin m) (V × Fin m) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then Hblk p.1 p.2 q.2 else 0

theorem hessianBlockDiag_def {m : ℕ} (Hblk : V → Matrix (Fin m) (Fin m) ℝ) :
    hessianBlockDiag Hblk =
      Matrix.of fun p q ↦ if p.1 = q.1 then Hblk p.1 p.2 q.2 else 0 := rfl

@[simp] theorem hessianBlockDiag_apply {m : ℕ} (Hblk : V → Matrix (Fin m) (Fin m) ℝ)
    (i j : V) (a b : Fin m) :
    hessianBlockDiag Hblk (i, a) (j, b) = if i = j then Hblk i a b else 0 := rfl

end BlockDiag

/-- The Kronecker consensus-lifting matrix `1_V ⊗ I_m : ℝ^{m} → ℝ^{V × Fin m}`. -/
def onesKronId (V : Type*) (m : ℕ) : Matrix (V × Fin m) (Fin m) ℝ :=
  Matrix.of fun p b ↦ if p.2 = b then 1 else 0

theorem onesKronId_def (V : Type*) (m : ℕ) :
    onesKronId V m = Matrix.of fun p b ↦ if p.2 = b then 1 else 0 := rfl

@[simp] theorem onesKronId_apply (V : Type*) (m : ℕ) (i : V) (a b : Fin m) :
    onesKronId V m (i, a) b = if a = b then 1 else 0 := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algebraic identity `(1_V ⊗ I_m)ᵀ * diag[Hᵢ] * (1_V ⊗ I_m) = ∑ i, Hᵢ` (`\eqref{eq_ass2}`). -/
theorem onesKronId_transpose_mul_hessianBlockDiag_mul_onesKronId {m : ℕ}
    (Hblk : V → Matrix (Fin m) (Fin m) ℝ) :
    (onesKronId V m)ᵀ * hessianBlockDiag Hblk * onesKronId V m = ∑ i : V, Hblk i := by
  have hR : ∀ (i : V) (c b : Fin m),
      (hessianBlockDiag Hblk * onesKronId V m) (i, c) b = Hblk i c b := fun i c b ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hessianBlockDiag_apply, onesKronId_apply,
      mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  ext a b
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, onesKronId_apply, Fintype.sum_prod_type,
    hR, ite_mul, one_mul, zero_mul, Matrix.sum_apply]
  simp

/-- Pointwise Assumption 1: at a block-diagonal Hessian `H = diag[Hᵢ]`,
`H ≼ ζ I` (`\eqref{eq_ass1}`) and `(1_n ⊗ I_m)ᵀ H (1_n ⊗ I_m) ≻ 0` (`\eqref{eq_ass2}`). -/
structure AssumpNonconvAt {m : ℕ} (ζ : ℝ) (Hblk : V → Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- Upper spectral bound `H ≼ ζ I`, i.e., `ζ • 1 - diag[Hᵢ]` is positive semidefinite. -/
  upperBound : (ζ • (1 : Matrix (V × Fin m) (V × Fin m) ℝ) - hessianBlockDiag Hblk).PosSemidef
  /-- Aggregate positive definiteness `(1_n ⊗ I_m)ᵀ H (1_n ⊗ I_m) ≻ 0`. -/
  aggregatePosDef : ((onesKronId V m)ᵀ * hessianBlockDiag Hblk * onesKronId V m).PosDef

/-- Global Assumption 1 along all local states `x : V → Fin m → ℝ`. -/
def AssumpNonconv {m : ℕ} (ζ : ℝ) (f : V → (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x : V → Fin m → ℝ, AssumpNonconvAt ζ (fun i ↦ euclideanHessian (f i) (x i))

theorem assumpNonconv_def {m : ℕ} (ζ : ℝ) (f : V → (Fin m → ℝ) → ℝ) :
    AssumpNonconv ζ f ↔
      ∀ x : V → Fin m → ℝ, AssumpNonconvAt ζ (fun i ↦ euclideanHessian (f i) (x i)) := Iff.rfl

end AssumptionOne

/-! ### 3. Assumption 2: Weight-Balanced Strongly Connected Networks (`ass_net`) -/

section AssumptionTwo

section GraphProps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Assumption 2: nonnegative weight matrix `W` that is weight-balanced
(`W *ᵥ 1 = Wᵀ *ᵥ 1`) and strongly connected. -/
structure AssumpNet (W : Matrix V V ℝ) : Prop where
  /-- All edge weights are nonnegative. -/
  nonneg : W.IsNonnegWeightMatrix
  /-- Every node has equal weighted out-degree and in-degree. -/
  balanced : W.IsWeightBalanced
  /-- The positive-weight support digraph is strongly connected. -/
  stronglyConnected : W.IsStronglyConnected

/-- The paper's signed Laplacian matrix `\overline{W}_γ = -W.outLaplacian`: off-diagonal entries
`(i, j)` equal `W i j` and diagonal entries `(i, i)` equal `W i i - outWeight W i`. -/
def paperLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := -W.outLaplacian

theorem paperLaplacian_def (W : Matrix V V ℝ) : paperLaplacian W = -W.outLaplacian := rfl

@[simp] theorem paperLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    paperLaplacian W i j = W i j - (if i = j then W.outWeight i else 0) := by
  simp [paperLaplacian_def, outLaplacian_apply]

/-- Diagonal entry of `paperLaplacian W` at vertex `i`. -/
theorem paperLaplacian_diag (W : Matrix V V ℝ) (i : V) :
    paperLaplacian W i i = W i i - W.outWeight i := by simp

/-- Off-diagonal entry of `paperLaplacian W` for distinct vertices `i ≠ j`. -/
theorem paperLaplacian_apply_of_ne (W : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    paperLaplacian W i j = W i j := by simp [hij]

/-- The all-ones vector is in the right nullspace of `paperLaplacian W`. -/
theorem paperLaplacian_mulVec_one (W : Matrix V V ℝ) :
    paperLaplacian W *ᵥ (fun _ : V ↦ (1 : ℝ)) = 0 := by
  rw [paperLaplacian_def, neg_mulVec, outLaplacian_mulVec_const, neg_zero]

/-- Under weight balance, the all-ones vector is in the left nullspace of `paperLaplacian W`. -/
theorem vecMul_one_paperLaplacian {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) :
    (fun _ : V ↦ (1 : ℝ)) ᵥ* paperLaplacian W = 0 := by
  rw [paperLaplacian_def, vecMul_neg, (isWeightBalanced_iff_vecMul_one_outLaplacian W).mp hbal,
    neg_zero]

end GraphProps

/-- Consensus cancellation for any link map `u : V → E` over a weight-balanced matrix `W`:
`∑ i, ∑ j, W i j • (u i - u j) = 0` (used in Lemma 2, Eq. `\eqref{eq_xdot_g_proof}`). -/
theorem sum_weighted_diff_eq_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : Matrix V V ℝ} (hbal : W.IsWeightBalanced) (u : V → E) :
    ∑ i : V, ∑ j : V, W i j • (u i - u j) = 0 := by
  have hsplit : ∀ i j : V, W i j • (u i - u j) = W i j • u i - W i j • u j :=
    fun i j ↦ smul_sub (W i j) (u i) (u j)
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ W i j • u j)]
  simp_rw [← Finset.sum_smul]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : (∑ j : V, W i j) = ∑ j : V, W j i := hbal i
  rw [hbi]

/-- Five-node graph before link removal in Figure 1: undirected 5-cycle
with edge weight `1 / 2`. -/
noncomputable def figRemovBefore : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then (1 / 2 : ℝ) else 0

/-- Five-node graph after removing edge `(v₁, v₂)` (`0 ↔ 1`) in Figure 1. -/
noncomputable def figRemovAfter : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 0 else figRemovBefore i j

private lemma isStronglyConnected_of_five_path {A : Matrix (Fin 5) (Fin 5) ℝ}
    (h12 : A.supportDigraph.Adj 1 2) (h23 : A.supportDigraph.Adj 2 3)
    (h34 : A.supportDigraph.Adj 3 4) (h40 : A.supportDigraph.Adj 4 0)
    (hsym : A.IsSymm) : A.IsStronglyConnected := by
  have adj_sym : ∀ {u v : Fin 5}, A.supportDigraph.Adj u v → A.supportDigraph.Adj v u := by
    intro u v huv
    simpa [supportDigraph_adj, hsym.apply u v] using huv
  have h21 := adj_sym h12
  have h32 := adj_sym h23
  have h43 := adj_sym h34
  have h04 := adj_sym h40
  have reach_all : ∀ k : Fin 5, Relation.ReflTransGen A.supportDigraph.Adj 1 k := fun k ↦ by
    fin_cases k
    · exact ((Relation.ReflTransGen.single h12).tail h23).tail h34 |>.tail h40
    · exact .refl
    · exact .single h12
    · exact (Relation.ReflTransGen.single h12).tail h23
    · exact ((Relation.ReflTransGen.single h12).tail h23).tail h34
  have to_one : ∀ i : Fin 5, Relation.ReflTransGen A.supportDigraph.Adj i 1 := fun i ↦ by
    fin_cases i
    · exact (((Relation.ReflTransGen.single h04).tail h43).tail h32).tail h21
    · exact .refl
    · exact .single h21
    · exact (Relation.ReflTransGen.single h32).tail h21
    · exact ((Relation.ReflTransGen.single h43).tail h32).tail h21
  exact fun i j ↦ (to_one i).trans (reach_all j)

/-- Verification of Figure 1: both `figRemovBefore` and `figRemovAfter`
satisfy `AssumpNet`, `figRemovBefore` is row-stochastic (`outWeight = 1`), and `figRemovAfter`
fails row-stochasticity (`outWeight 0 = 1 / 2 ≠ 1`). -/
theorem figRemov_link_failure_witness :
    AssumpNet figRemovBefore ∧ AssumpNet figRemovAfter ∧
      (∀ i : Fin 5, figRemovBefore.outWeight i = 1) ∧
      figRemovAfter.outWeight 0 = 1 / 2 := by
  have hsymB : figRemovBefore.IsSymm := by
    ext i j; simp [figRemovBefore, or_comm]
  have hsymA : figRemovAfter.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, figRemovAfter, Matrix.of_apply]
    have hbij : figRemovBefore j i = figRemovBefore i j := hsymB.apply i j
    have hcond : (j = 0 ∧ i = 1 ∨ j = 1 ∧ i = 0) ↔ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) := by
      tauto
    simp only [hcond, hbij]
  have hnnB : figRemovBefore.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [figRemovBefore, Matrix.of_apply]; split_ifs <;> norm_num
  have hnnA : figRemovAfter.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [figRemovAfter, Matrix.of_apply]; split_ifs
    · exact le_rfl
    · exact hnnB i j
  have hconnA : figRemovAfter.IsStronglyConnected :=
    isStronglyConnected_of_five_path
      (by norm_num [figRemovAfter, figRemovBefore])
      (by norm_num [figRemovAfter, figRemovBefore])
      (by norm_num [figRemovAfter, figRemovBefore])
      (by norm_num [figRemovAfter, figRemovBefore]) hsymA
  have hconnB : figRemovBefore.IsStronglyConnected := fun i j ↦ by
    induction hconnA i j with
    | refl => exact .refl
    | tail _ huv ih =>
      refine ih.tail ?_
      simp only [supportDigraph_adj, figRemovAfter, Matrix.of_apply] at huv ⊢
      split_ifs at huv with h
      · exact absurd huv (lt_irrefl 0)
      · exact huv
  refine ⟨⟨hnnB, hsymB.isWeightBalanced, hconnB⟩, ⟨hnnA, hsymA.isWeightBalanced, hconnA⟩,
    fun i ↦ ?_, ?_⟩
  · rw [outWeight_def, Fin.sum_univ_five]
    fin_cases i <;> norm_num [figRemovBefore]
  · rw [outWeight_def, Fin.sum_univ_five]
    norm_num [figRemovAfter, figRemovBefore]

end AssumptionTwo

/-! ### 4. Assumption 3: Odd Sign-Preserving Sector-Bound Nonlinearities (`ass_nonlin`) -/

section AssumptionThree

/-- Assumption 3 (`\label{ass_nonlin}`, `\eqref{eq_sector}`, Figure 2 `\label{fig_sector}`):
scalar map `g : ℝ → ℝ` is odd, sign-preserving, monotonically non-decreasing, and satisfies the
sector bounds `κLow * x ≤ g x ≤ κHigh * x` for `x ≥ 0` with `0 < κLow ≤ κHigh`. -/
structure IsOddSignPreservingSectorBound (κLow κHigh : ℝ) (g : ℝ → ℝ) : Prop where
  lower_pos : 0 < κLow
  lower_le_upper : κLow ≤ κHigh
  odd : ∀ x : ℝ, g (-x) = -g x
  signPreserving : ∀ x : ℝ, 0 < x → 0 < g x
  monotone : Monotone g
  sectorNonneg : ∀ x : ℝ, 0 ≤ x → κLow * x ≤ g x ∧ g x ≤ κHigh * x

namespace IsOddSignPreservingSectorBound

variable {κLow κHigh : ℝ} {g : ℝ → ℝ} (hg : IsOddSignPreservingSectorBound κLow κHigh g)
include hg

/-- Any odd sector-bound map vanishes at `0`. -/
theorem map_zero : g 0 = 0 := by
  have h := hg.odd 0
  rw [neg_zero] at h
  linarith

/-- Any odd sign-preserving sector-bound map sends negative inputs to negative outputs. -/
theorem map_neg_lt_zero {x : ℝ} (hx : x < 0) : g x < 0 := by
  have hpos : 0 < g (-x) := hg.signPreserving (-x) (neg_pos.mpr hx)
  rw [hg.odd] at hpos
  linarith

/-- Reversed sector inequality for nonpositive inputs: `κHigh * x ≤ g x ≤ κLow * x`. -/
theorem sector_nonpos {x : ℝ} (hx : x ≤ 0) : κHigh * x ≤ g x ∧ g x ≤ κLow * x := by
  have h := hg.sectorNonneg (-x) (neg_nonneg.mpr hx)
  rw [hg.odd] at h
  constructor <;> linarith

/-- Quadratic form of the sector-bound condition: `κLow * x ^ 2 ≤ x * g x ≤ κHigh * x ^ 2`. -/
theorem mul_sector_bounds (x : ℝ) : κLow * x ^ 2 ≤ x * g x ∧ x * g x ≤ κHigh * x ^ 2 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := hg.sectorNonneg x hx
    constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := hg.sector_nonpos hx
    constructor <;> nlinarith

end IsOddSignPreservingSectorBound

/-- Odd saturation / clipping map `max (-ρ) (min ρ z)` (repaired from `\eqref{eq_hl_sat}`). -/
noncomputable def clippedMap (ρ z : ℝ) : ℝ := max (-ρ) (min ρ z)

theorem clippedMap_def (ρ z : ℝ) : clippedMap ρ z = max (-ρ) (min ρ z) := rfl

/-- On any bounded interval `[-M, M]`, the odd clipping map satisfies
`(ρ / M) * z ≤ clippedMap ρ z ≤ z` for `0 ≤ z ≤ M` with `0 < ρ ≤ M`. -/
theorem clippedMap_sector_on_Icc {ρ M z : ℝ} (hρ : 0 < ρ) (hρM : ρ ≤ M)
    (hz0 : 0 ≤ z) (hzM : z ≤ M) :
    (ρ / M) * z ≤ clippedMap ρ z ∧ clippedMap ρ z ≤ z := by
  have hM : 0 < M := lt_of_lt_of_le hρ hρM
  rw [clippedMap_def]
  have hneg : -ρ ≤ min ρ z := le_trans (by linarith) (le_min hρ.le hz0)
  rw [max_eq_right hneg]
  refine ⟨?_, min_le_right _ _⟩
  rcases le_total z ρ with hzρ | hρz
  · rw [min_eq_right hzρ]
    have hdiv : ρ / M ≤ 1 := (div_le_one hM).mpr hρM
    nlinarith
  · rw [min_eq_left hρz]
    have hdiv : z / M ≤ 1 := (div_le_one hM).mpr hzM
    calc (ρ / M) * z = ρ * (z / M) := by ring
      _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hdiv hρ.le
      _ = ρ := mul_one ρ

/-- Odd symmetry of `clippedMap ρ` for `ρ ≥ 0`. -/
theorem clippedMap_odd {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℝ) : clippedMap ρ (-z) = -clippedMap ρ z := by
  simp only [clippedMap_def, min_def, max_def]
  split_ifs <;> linarith

/-- Monotonicity of `clippedMap ρ`. -/
theorem clippedMap_monotone (ρ : ℝ) : Monotone (clippedMap ρ) := fun _ _ hab ↦
  max_le_max le_rfl (min_le_min le_rfl hab)

/-- Global odd monotone extension of `clippedMap ρ` agrees with `clippedMap ρ` on `[-M, M]`
and satisfies `IsOddSignPreservingSectorBound (ρ / M) 1`. -/
noncomputable def clippedSectorExtension (ρ M z : ℝ) : ℝ :=
  if |z| ≤ M then clippedMap ρ z else if 0 ≤ z then ρ + (z - M) else -ρ + (z + M)

/-- `clippedSectorExtension ρ M` satisfies `IsOddSignPreservingSectorBound (ρ / M) 1` whenever
`0 < ρ ≤ M`. -/
theorem clippedSectorExtension_isSectorBound {ρ M : ℝ} (hρ : 0 < ρ) (hρM : ρ ≤ M) :
    IsOddSignPreservingSectorBound (ρ / M) 1 (clippedSectorExtension ρ M) where
  lower_pos := div_pos hρ (lt_of_lt_of_le hρ hρM)
  lower_le_upper := (div_le_one (lt_of_lt_of_le hρ hρM)).mpr hρM
  odd x := by
    simp only [clippedSectorExtension, abs_neg]
    by_cases hM : |x| ≤ M
    · simp [hM, clippedMap_odd hρ.le]
    · have hxn : x ≠ 0 := fun h0 ↦ hM (by simpa [h0] using (lt_of_lt_of_le hρ hρM).le)
      by_cases hx : 0 ≤ x
      · have hnx : ¬ 0 ≤ -x := by linarith [lt_of_le_of_ne hx hxn.symm]
        simp [hM, hx, hnx]; ring
      · have hnx : 0 ≤ -x := by linarith
        simp [hM, hx, hnx]; ring
  signPreserving x hx := by
    simp only [clippedSectorExtension]
    split_ifs with h1 h2
    · have hle : -ρ ≤ min ρ x := le_trans (by linarith) (le_min hρ.le hx.le)
      rw [clippedMap_def, max_eq_right hle]
      exact lt_min hρ hx
    · have hMx : M < x := by
        rw [abs_of_pos hx] at h1; exact lt_of_not_ge h1
      linarith
    · exact absurd hx.le h2
  monotone := by
    intro a b hab
    have hsat_eq : ∀ y : ℝ, |y| ≤ M →
        clippedSectorExtension ρ M y = clippedMap ρ y := fun y hy ↦ by
      simp [clippedSectorExtension, hy]
    have hval_M : clippedMap ρ M = ρ := by
      rw [clippedMap_def, min_eq_left hρM, max_eq_right (by linarith)]
    have hval_negM : clippedMap ρ (-M) = -ρ := by
      rw [clippedMap_odd hρ.le, hval_M]
    have hlower : ∀ y : ℝ, y < -M → clippedSectorExtension ρ M y = -ρ + (y + M) := fun y hy ↦ by
      have habs : ¬ |y| ≤ M := by rw [abs_of_neg (by linarith)]; linarith
      have hny : ¬ 0 ≤ y := by linarith
      simp [clippedSectorExtension, habs, hny]
    have hupper : ∀ y : ℝ, M < y → clippedSectorExtension ρ M y = ρ + (y - M) := fun y hy ↦ by
      have habs : ¬ |y| ≤ M := by rw [abs_of_pos (by linarith)]; linarith
      have hny : 0 ≤ y := by linarith
      simp [clippedSectorExtension, habs, hny]
    have hbound_mid : ∀ y : ℝ, -M ≤ y → y ≤ M → -ρ ≤ clippedMap ρ y ∧ clippedMap ρ y ≤ ρ :=
      fun y _ _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    rcases lt_trichotomy a (-M) with ha1 | ha1 | ha1
    · rcases lt_trichotomy b (-M) with hb1 | hb1 | hb1
      · rw [hlower a ha1, hlower b hb1]; linarith
      · rw [hlower a ha1, hsat_eq b (by rw [abs_le]; constructor <;> linarith), hb1, hval_negM]
        linarith
      · rw [hlower a ha1]
        rcases le_or_gt b M with hb2 | hb2
        · rw [hsat_eq b (abs_le.mpr ⟨hb1.le, hb2⟩)]
          linarith [(hbound_mid b hb1.le hb2).1]
        · rw [hupper b hb2]; linarith
    · rcases le_or_gt b M with hb2 | hb2
      · rw [hsat_eq a (abs_le.mpr ⟨ha1.ge, hab.trans hb2⟩),
          hsat_eq b (abs_le.mpr ⟨ha1.ge.trans hab, hb2⟩)]
        exact clippedMap_monotone ρ hab
      · rcases le_or_gt a M with ha2 | ha2
        · rw [hsat_eq a (abs_le.mpr ⟨ha1.ge, ha2⟩), hupper b hb2]
          linarith [(hbound_mid a ha1.ge ha2).2]
        · rw [hupper a ha2, hupper b hb2]; linarith
    · rcases le_or_gt b M with hb2 | hb2
      · rw [hsat_eq a (abs_le.mpr ⟨ha1.le, hab.trans hb2⟩),
          hsat_eq b (abs_le.mpr ⟨ha1.le.trans hab, hb2⟩)]
        exact clippedMap_monotone ρ hab
      · rcases le_or_gt a M with ha2 | ha2
        · rw [hsat_eq a (abs_le.mpr ⟨ha1.le, ha2⟩), hupper b hb2]
          linarith [(hbound_mid a ha1.le ha2).2]
        · rw [hupper a ha2, hupper b hb2]; linarith
  sectorNonneg x hx := by
    have hMpos : 0 < M := lt_of_lt_of_le hρ hρM
    by_cases hM : |x| ≤ M
    · have hxM : x ≤ M := (abs_le.mp hM).2
      simpa [clippedSectorExtension, hM] using clippedMap_sector_on_Icc hρ hρM hx hxM
    · have hxM : M < x := by rw [abs_of_nonneg hx] at hM; exact lt_of_not_ge hM
      simp only [clippedSectorExtension, hM, ↓reduceIte, hx]
      have hdiv : ρ / M ≤ 1 := (div_le_one hMpos).mpr hρM
      have h1 : (ρ / M) * M = ρ := div_mul_cancel₀ ρ hMpos.ne'
      exact ⟨by nlinarith, by linarith⟩

end AssumptionThree

/-! ### 5. HBNP-GT Continuous-Time Dynamics and System Matrix (`eq_xdot_g`, `eq_M_g`, `eq_Mg`) -/

section DynamicsAndLinearization

/-- Continuous-time HBNP-GT trajectory (`\eqref{eq_xdot_g}`–`\eqref{eq_ydot_g}`):
`(1 - β) * ẋᵢ = -∑ j, W i j * (g(xᵢ) - g(xⱼ)) - α * zᵢ` and
`żᵢ = -∑ j, W i j * (g(zᵢ) - g(zⱼ)) + d/dt (∇fᵢ(xᵢ))`. -/
structure IsHbnpGtTraj {V : Type*} [Fintype V] {m : ℕ} (W : Matrix V V ℝ) (g : ℝ → ℝ)
    (f : V → (Fin m → ℝ) → ℝ) (α β : ℝ)
    (x z x' z' gradDot : ℝ → V → Fin m → ℝ) : Prop where
  x_deriv : ∀ t i k, HasDerivAt (fun s ↦ x s i k) (x' t i k) t
  z_deriv : ∀ t i k, HasDerivAt (fun s ↦ z s i k) (z' t i k) t
  grad_deriv : ∀ t i k, HasDerivAt (fun s ↦ euclideanGrad (f i) (x s i) k) (gradDot t i k) t
  x_ode : ∀ t i k, (1 - β) * x' t i k =
    -(∑ j : V, W i j * (g (x t i k) - g (x t j k))) - α * z t i k
  z_ode : ∀ t i k, z' t i k =
    -(∑ j : V, W i j * (g (z t i k) - g (z t j k))) + gradDot t i k

/-- Equivalent heavy-ball momentum form `\eqref{eq_xdot_g2}`:
`ẋᵢ = -∑ j, W i j * (g(xᵢ) - g(xⱼ)) - α * zᵢ + β * ẋᵢ`. -/
theorem isHbnpGtTraj_x_ode_iff_momentumForm {V : Type*} [Fintype V] {m : ℕ}
    (W : Matrix V V ℝ) (g : ℝ → ℝ) (α β : ℝ) (x z x' : ℝ → V → Fin m → ℝ)
    (t : ℝ) (i : V) (k : Fin m) :
    ((1 - β) * x' t i k = -(∑ j : V, W i j * (g (x t i k) - g (x t j k))) - α * z t i k) ↔
      x' t i k = -(∑ j : V, W i j * (g (x t i k) - g (x t j k))) - α * z t i k +
        β * x' t i k := by
  constructor <;> intro h <;> linarith

section SystemMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Channel-scaled Laplacian `(\overline{W}_γ * diag(ξ)) ⊗ I_m` in `\eqref{eq_M_g}`. -/
def scaledLaplacianKron (W : Matrix V V ℝ) (ξ : V → ℝ) (m : ℕ) :
    Matrix (V × Fin m) (V × Fin m) ℝ :=
  (paperLaplacian W * Matrix.diagonal ξ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)

theorem scaledLaplacianKron_def (W : Matrix V V ℝ) (ξ : V → ℝ) (m : ℕ) :
    scaledLaplacianKron W ξ m =
      (paperLaplacian W * Matrix.diagonal ξ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

@[simp] theorem scaledLaplacianKron_apply (W : Matrix V V ℝ) (ξ : V → ℝ) (m : ℕ)
    (i j : V) (a b : Fin m) :
    scaledLaplacianKron W ξ m (i, a) (j, b) =
      if a = b then (W i j - (if i = j then W.outWeight i else 0)) * ξ j else 0 := by
  simp [scaledLaplacianKron_def, Matrix.mul_diagonal, Matrix.one_apply]

/-- Linearized system matrix `A_g(t, α, β, γ)` from `\eqref{eq_M_g}`. -/
noncomputable def paperSystemMatrix {m : ℕ} (W : Matrix V V ℝ)
    (H : Matrix (V × Fin m) (V × Fin m) ℝ) (ξ : V → ℝ) (α β : ℝ) :
    Matrix ((V × Fin m) ⊕ (V × Fin m)) ((V × Fin m) ⊕ (V × Fin m)) ℝ :=
  let Wg := scaledLaplacianKron W ξ m
  Matrix.fromBlocks
    ((1 - β)⁻¹ • Wg)
    (-(α * (1 - β)⁻¹) • (1 : Matrix (V × Fin m) (V × Fin m) ℝ))
    ((1 - β)⁻¹ • (H * Wg))
    (Wg - (α * (1 - β)⁻¹) • H)

/-- Unperturbed sector-scaled block matrix `A_g^0` in `\eqref{eq_Mg}`. -/
noncomputable def paperSystemMatrixBase {m : ℕ} (W : Matrix V V ℝ)
    (H : Matrix (V × Fin m) (V × Fin m) ℝ) (ξ : V → ℝ) (β : ℝ) :
    Matrix ((V × Fin m) ⊕ (V × Fin m)) ((V × Fin m) ⊕ (V × Fin m)) ℝ :=
  let Wg := scaledLaplacianKron W ξ m
  Matrix.fromBlocks ((1 - β)⁻¹ • Wg) 0 ((1 - β)⁻¹ • (H * Wg)) Wg

/-- Perturbation matrix `A` in `\eqref{eq_Mg}`. -/
def paperSystemMatrixPert {m : ℕ} (H : Matrix (V × Fin m) (V × Fin m) ℝ) :
    Matrix ((V × Fin m) ⊕ (V × Fin m)) ((V × Fin m) ⊕ (V × Fin m)) ℝ :=
  Matrix.fromBlocks 0 (-(1 : Matrix (V × Fin m) (V × Fin m) ℝ)) 0 (-H)

/-- Perturbation decomposition `\eqref{eq_Mg}`:
`A_g(t, α, β, γ) = A_g^0 + (α / (1 - β)) • A`. -/
theorem paperSystemMatrix_eq_add_pert {m : ℕ} (W : Matrix V V ℝ)
    (H : Matrix (V × Fin m) (V × Fin m) ℝ) (ξ : V → ℝ) (α β : ℝ) :
    paperSystemMatrix W H ξ α β =
      paperSystemMatrixBase W H ξ β + (α * (1 - β)⁻¹) • paperSystemMatrixPert H := by
  ext r c
  rcases r with p | p <;> rcases c with q | q <;>
    simp [paperSystemMatrix, paperSystemMatrixBase, paperSystemMatrixPert, sub_eq_add_neg]

end SystemMatrix

end DynamicsAndLinearization

/-! ### 6. Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- Non-degenerate intended-domain witness inhabiting Assumptions 1–3 (`AssumpNonconvAt`,
`AssumpNet`, `IsOddSignPreservingSectorBound`) and parameter range `α > 0, 0 ≤ β < 1`
jointly on the asymmetric strongly connected weight-balanced 3-cycle `directedCycle3` with
non-convex Hessian `diag(-1, 2, 2)` and clipped sector-bound nonlinearity. -/
theorem standingHypotheses_nonvacuous :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (Hblk : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ)
      (ζ κLow κHigh α β : ℝ) (g : ℝ → ℝ),
      AssumpNet W ∧
      AssumpNonconvAt ζ Hblk ∧
      (∃ i : Fin 3, ¬ (Hblk i).PosSemidef) ∧
      IsOddSignPreservingSectorBound κLow κHigh g ∧
      0 < α ∧ 0 ≤ β ∧ β < 1 := by
  let Hblk : Fin 3 → Matrix (Fin 1) (Fin 1) ℝ :=
    fun i ↦ Matrix.of fun (_ _ : Fin 1) ↦ if i = 0 then (-1 : ℝ) else 2
  refine ⟨directedCycle3, Hblk, 2, 1 / 2, 1, 1 / 4, 1 / 2, clippedSectorExtension 1 2,
    ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · have hdir := directedCycle3_properties
    exact ⟨hdir.1, hdir.2.1, hdir.2.2.1⟩
  · refine ⟨?_, ?_⟩
    · have hdiag : (2 : ℝ) • (1 : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ) -
          hessianBlockDiag Hblk = Matrix.diagonal (fun p ↦ if p.1 = 0 then (3 : ℝ) else 0) := by
        ext p q
        rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
        fin_cases a; fin_cases b
        by_cases hij : i = j
        · subst hij; by_cases hi0 : i = 0 <;> simp [Hblk, hi0]; norm_num
        · simp [hij]
      rw [hdiag, posSemidef_diagonal_iff]
      intro p
      split_ifs <;> norm_num
    · have hsum : (onesKronId (Fin 3) 1)ᵀ * hessianBlockDiag Hblk * onesKronId (Fin 3) 1 =
          (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [onesKronId_transpose_mul_hessianBlockDiag_mul_onesKronId]
        ext a b; fin_cases a; fin_cases b
        simp [Hblk, Fin.sum_univ_three]; norm_num
      rw [hsum]
      exact Matrix.PosDef.one.smul (by norm_num)
  · refine ⟨0, fun h ↦ ?_⟩
    have h0 := h.diag_nonneg (i := (0 : Fin 1))
    simp [Hblk] at h0; norm_num at h0
  · exact clippedSectorExtension_isSectorBound (by norm_num) (by norm_num)

end NonVacuity

end

end Papers.arxiv_2506_22855
