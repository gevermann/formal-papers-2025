module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabyasachi Mondal, Bhaskar Biswas, and Venkatraman Renganathan, "Cooperative missile guidance
design using Distributed Nonlinear Dynamic Inversion", arXiv:2509.18022 (v1),
https://arxiv.org/abs/2509.18022v1. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18022/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2509_18022.WeightedGraph

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Control-Affine Output Dynamics, Kronecker Consensus Error, and DNDI Protocol

Formalization of control-affine output differentiation, scalar and Kronecker-product vector
consensus tracking errors, and the Distributed Nonlinear Dynamic Inversion (DNDI) consensus
tracking protocol from Section 4 of `main.tex` (Sabyasachi Mondal,
Bhaskar Biswas, and Venkatraman Renganathan, *Cooperative missile guidance design using Distributed
Nonlinear Dynamic Inversion*, `arXiv:2509.18022v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_18022.outputDrift`,
  `Papers.arxiv_2509_18022.outputInputMatrix`,
  `Papers.arxiv_2509_18022.hasDerivAt_controlAffine_output`:
  Lie-derivative output drift, decoupling matrix, and control-affine output differentiation.
- `Papers.arxiv_2509_18022.scalarConsensusError`,
  `Papers.arxiv_2509_18022.stackVec`,
  `Papers.arxiv_2509_18022.kroneckerScalarId`,
  `Papers.arxiv_2509_18022.kroneckerRowId`,
  `Papers.arxiv_2509_18022.consensusTrackingError`,
  `Papers.arxiv_2509_18022.consensusTrackingError_eq_sum`,
  `Papers.arxiv_2509_18022.consensusTrackingError_eq_pinnedLaplacian_smul`,
  `Papers.arxiv_2509_18022.stackVec_consensusTrackingError`,
  `Papers.arxiv_2509_18022.sub_leader_eq_inv_pinnedLaplacian_smul`,
  `Papers.arxiv_2509_18022.consensusTrackingError_eq_zero_iff`:
  scalar and Kronecker-product consensus tracking errors, pinned-Laplacian form, tracking-error
  inversion, and zero-error characterization.
- `Papers.arxiv_2509_18022.hasDerivAt_consensusTrackingError`,
  `Papers.arxiv_2509_18022.dndiControl`,
  `Papers.arxiv_2509_18022.dndiControl_iff_error_algebraic`,
  `Papers.arxiv_2509_18022.hasDerivAt_consensusTrackingError_of_dndiControl`,
  `Papers.arxiv_2509_18022.networkDndiOutputDeriv`,
  `Papers.arxiv_2509_18022.networkDndiControl`,
  `Papers.arxiv_2509_18022.networkDndiControl_spec`,
  `Papers.arxiv_2509_18022.existsUnique_network_dndiControl`:
  consensus error derivative, DNDI control law, closed-loop error ODE, and network-wide existence
  and uniqueness of simultaneous output derivatives and DNDI inputs.

## Source correspondence

- Section 4 of `main.tex` (`\eqref{non_dyn1}`–`\eqref{non_dyn2}`
  and output differentiation):
  `Papers.arxiv_2509_18022.outputDrift`,
  `Papers.arxiv_2509_18022.outputInputMatrix`,
  `Papers.arxiv_2509_18022.hasDerivAt_controlAffine_output`.
- Section 4 of `main.tex` (`\eqref{error}` and `\eqref{ly3}`):
  `Papers.arxiv_2509_18022.scalarConsensusError`,
  `Papers.arxiv_2509_18022.stackVec`,
  `Papers.arxiv_2509_18022.kroneckerScalarId`,
  `Papers.arxiv_2509_18022.kroneckerRowId`,
  `Papers.arxiv_2509_18022.consensusTrackingError`,
  `Papers.arxiv_2509_18022.stackVec_consensusTrackingError`,
  `Papers.arxiv_2509_18022.consensusTrackingError_eq_zero_iff`.
- Section 4 of `main.tex` (`\eqref{ly4}`, `\eqref{err_dyn1}`,
  `\eqref{cont_cons_di}`):
  `Papers.arxiv_2509_18022.hasDerivAt_consensusTrackingError`,
  `Papers.arxiv_2509_18022.dndiControl`,
  `Papers.arxiv_2509_18022.dndiControl_iff_error_algebraic`,
  `Papers.arxiv_2509_18022.hasDerivAt_consensusTrackingError_of_dndiControl`,
  `Papers.arxiv_2509_18022.networkDndiOutputDeriv`,
  `Papers.arxiv_2509_18022.networkDndiControl`,
  `Papers.arxiv_2509_18022.networkDndiControl_spec`,
  `Papers.arxiv_2509_18022.existsUnique_network_dndiControl`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_18022

open Matrix
open scoped Kronecker Matrix

/-! ### 4. Control-Affine Output Dynamics, Kronecker Consensus Error, and DNDI Protocol -/

section ControlAffineOutput

variable {n m p : Type*} [Fintype n] [Fintype m]

/-- Output-space Lie drift `f_Y(X) = (∂h/∂X)(X) f(X)` for a state drift `f : (n → ℝ) → n → ℝ`
and output Jacobian matrix `Jh : (n → ℝ) → Matrix p n ℝ`. -/
def outputDrift (Jh : (n → ℝ) → Matrix p n ℝ) (f : (n → ℝ) → n → ℝ) (X : n → ℝ) : p → ℝ :=
  Jh X *ᵥ f X

theorem outputDrift_def (Jh : (n → ℝ) → Matrix p n ℝ) (f : (n → ℝ) → n → ℝ) (X : n → ℝ) :
    outputDrift Jh f X = Jh X *ᵥ f X := by rfl

@[simp, grind =]
theorem outputDrift_apply (Jh : (n → ℝ) → Matrix p n ℝ) (f : (n → ℝ) → n → ℝ)
    (X : n → ℝ) (r : p) :
    outputDrift Jh f X r = (Jh X *ᵥ f X) r := by rfl

omit [Fintype m] in
/-- Output-space decoupling matrix `g_Y(X) = (∂h/∂X)(X) g(X)` for an input matrix
`g : (n → ℝ) → Matrix n m ℝ` and output Jacobian matrix `Jh : (n → ℝ) → Matrix p n ℝ`. -/
def outputInputMatrix (Jh : (n → ℝ) → Matrix p n ℝ) (g : (n → ℝ) → Matrix n m ℝ)
    (X : n → ℝ) : Matrix p m ℝ :=
  Jh X * g X

omit [Fintype m] in
theorem outputInputMatrix_def (Jh : (n → ℝ) → Matrix p n ℝ) (g : (n → ℝ) → Matrix n m ℝ)
    (X : n → ℝ) :
    outputInputMatrix Jh g X = Jh X * g X := by rfl

@[simp, grind =]
theorem outputInputMatrix_mulVec (Jh : (n → ℝ) → Matrix p n ℝ) (g : (n → ℝ) → Matrix n m ℝ)
    (X : n → ℝ) (U : m → ℝ) :
    outputInputMatrix Jh g X *ᵥ U = Jh X *ᵥ (g X *ᵥ U) := by
  rw [outputInputMatrix_def, Matrix.mulVec_mulVec]

/-- **Control-affine output time derivative**: along a trajectory `X : ℝ → n → ℝ` satisfying
`X'(t) = f(X(t)) + g(X(t)) U` at `t`, if `h : (n → ℝ) → p → ℝ` has Fréchet derivative represented
by `Jh (X t)` at `X t`, then `(h ∘ X)'(t) = f_Y(X(t)) + g_Y(X(t)) U`. -/
theorem hasDerivAt_controlAffine_output [Finite p]
    {f : (n → ℝ) → n → ℝ} {g : (n → ℝ) → Matrix n m ℝ}
    {h : (n → ℝ) → p → ℝ} {Jh : (n → ℝ) → Matrix p n ℝ}
    {X : ℝ → n → ℝ} {U : m → ℝ} {t : ℝ}
    (hX : HasDerivAt X (f (X t) + g (X t) *ᵥ U) t)
    (hh : HasFDerivAt h (Jh (X t)).mulVecLin.toContinuousLinearMap (X t)) :
    HasDerivAt (fun s ↦ h (X s))
      (outputDrift Jh f (X t) + outputInputMatrix Jh g (X t) *ᵥ U) t := by
  let _ : Fintype p := Fintype.ofFinite p
  refine (hh.comp_hasDerivAt t hX).congr_deriv ?_
  change Jh (X t) *ᵥ (f (X t) + g (X t) *ᵥ U) = _
  rw [Matrix.mulVec_add, outputDrift_def, outputInputMatrix_mulVec]

end ControlAffineOutput

section ScalarConsensusError

variable {ι : Type*} [Fintype ι]

/-- **Scalar consensus tracking error** of follower `i`:
`e_i = ∑_j a_{ij} (y_i - y_j) + β_i (y_i - y_L)`. -/
def scalarConsensusError (A : Matrix ι ι ℝ) (β : ι → ℝ) (y : ι → ℝ) (yL : ℝ) (i : ι) : ℝ :=
  (∑ j, A i j * (y i - y j)) + β i * (y i - yL)

theorem scalarConsensusError_def (A : Matrix ι ι ℝ) (β : ι → ℝ) (y : ι → ℝ) (yL : ℝ) (i : ι) :
    scalarConsensusError A β y yL i = (∑ j, A i j * (y i - y j)) + β i * (y i - yL) := by rfl

/-- For an undirected weighted adjacency matrix `A`, the neighbor sum in `scalarConsensusError`
restricts to `(supportGraph A).neighborFinset i`. -/
theorem scalarConsensusError_eq_sum_neighborFinset {A : Matrix ι ι ℝ}
    (hA : IsUndirectedWeightedAdj A) [DecidableRel (supportGraph A).Adj]
    (β : ι → ℝ) (y : ι → ℝ) (yL : ℝ) (i : ι) :
    scalarConsensusError A β y yL i =
      (∑ j ∈ (supportGraph A).neighborFinset i, A i j * (y i - y j)) + β i * (y i - yL) := by
  rw [scalarConsensusError_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [SimpleGraph.mem_neighborFinset] at hj
  rw [hA.apply_eq_zero_iff_not_adj.mpr hj, zero_mul]

/-- Algebraic simplification of `scalarConsensusError` into degree-minus-row-product form:
`e_i = (d_i + β_i) y_i - (A_i ⬝ᵥ y) - β_i y_L`. -/
theorem scalarConsensusError_eq_deg_sub (A : Matrix ι ι ℝ) (β : ι → ℝ) (y : ι → ℝ) (yL : ℝ)
    (i : ι) :
    scalarConsensusError A β y yL i =
      (weightedDegree A i + β i) * y i - (A i ⬝ᵥ y) - β i * yL := by
  simp only [scalarConsensusError_def, weightedDegree_def, dotProduct, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Representation of `scalarConsensusError` via the leader-pinned Laplacian `L + diag(β)`:
`e_i = ((pinnedLaplacian A β) *ᵥ (fun j ↦ y j - yL)) i`. -/
theorem scalarConsensusError_eq_pinnedLaplacian_mulVec [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (y : ι → ℝ) (yL : ℝ) (i : ι) :
    scalarConsensusError A β y yL i =
      (pinnedLaplacian A β *ᵥ fun j ↦ y j - yL) i := by
  rw [scalarConsensusError_eq_deg_sub, pinnedLaplacian_def, Matrix.add_mulVec, Pi.add_apply,
    weightedLaplacian_def, Matrix.sub_mulVec, Pi.sub_apply, weightedDegMatrix_def,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  have hsum : (A *ᵥ fun j ↦ y j - yL) i = (A i ⬝ᵥ y) - weightedDegree A i * yL := by
    simp only [Matrix.mulVec, dotProduct, weightedDegree_def, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  rw [hsum]
  ring

/-- Vector form of `scalarConsensusError_eq_pinnedLaplacian_mulVec`. -/
theorem fun_scalarConsensusError_eq_pinnedLaplacian_mulVec [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (y : ι → ℝ) (yL : ℝ) :
    (fun i ↦ scalarConsensusError A β y yL i) =
      pinnedLaplacian A β *ᵥ fun j ↦ y j - yL :=
  funext (scalarConsensusError_eq_pinnedLaplacian_mulVec A β y yL)

end ScalarConsensusError

section KroneckerConsensusError

/-- Stacked network output vector `Y = [Y_1ᵀ, …, Y_Nᵀ]ᵀ : ι × κ → ℝ`. -/
def stackVec {ι κ : Type*} (Y : ι → κ → ℝ) : ι × κ → ℝ :=
  fun p ↦ Y p.1 p.2

theorem stackVec_def {ι κ : Type*} (Y : ι → κ → ℝ) :
    stackVec Y = fun p ↦ Y p.1 p.2 := by rfl

@[simp, grind =]
theorem stackVec_apply {ι κ : Type*} (Y : ι → κ → ℝ) (p : ι × κ) :
    stackVec Y p = Y p.1 p.2 := by rfl

/-- Kronecker scalar-identity block `c ⊗ I_κ ∈ ℝ^{κ × κ}`, constructed directly from the `1 × 1`
matrix `[c]` via `(Matrix.of fun _ _ : Fin 1 ↦ c) ⊗ₖ (1 : Matrix κ κ ℝ)`. -/
def kroneckerScalarId (κ : Type*) [DecidableEq κ] (c : ℝ) : Matrix κ κ ℝ :=
  ((Matrix.of fun (_ _ : Fin 1) ↦ c) ⊗ₖ (1 : Matrix κ κ ℝ)).submatrix (Prod.mk 0) (Prod.mk 0)

theorem kroneckerScalarId_def (κ : Type*) [DecidableEq κ] (c : ℝ) :
    kroneckerScalarId κ c =
      ((Matrix.of fun (_ _ : Fin 1) ↦ c) ⊗ₖ (1 : Matrix κ κ ℝ)).submatrix
        (Prod.mk 0) (Prod.mk 0) := by rfl

@[simp, grind =]
theorem kroneckerScalarId_eq_smul_one (κ : Type*) [DecidableEq κ] (c : ℝ) :
    kroneckerScalarId κ c = c • (1 : Matrix κ κ ℝ) := by
  ext r s
  simp [kroneckerScalarId_def]

/-- Kronecker row-identity block `a ⊗ I_κ ∈ ℝ^{κ × (ι × κ)}` associated with a row `a : ι → ℝ`. -/
def kroneckerRowId {ι : Type*} (κ : Type*) [DecidableEq κ] (a : ι → ℝ) : Matrix κ (ι × κ) ℝ :=
  ((Matrix.of fun (_ : Fin 1) j ↦ a j) ⊗ₖ (1 : Matrix κ κ ℝ)).submatrix (Prod.mk 0) id

theorem kroneckerRowId_def {ι : Type*} (κ : Type*) [DecidableEq κ] (a : ι → ℝ) :
    kroneckerRowId κ a =
      ((Matrix.of fun (_ : Fin 1) j ↦ a j) ⊗ₖ (1 : Matrix κ κ ℝ)).submatrix
        (Prod.mk 0) id := by rfl

@[simp, grind =]
theorem kroneckerRowId_mulVec_stackVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (a : ι → ℝ) (Y : ι → κ → ℝ) :
    kroneckerRowId κ a *ᵥ stackVec Y = ∑ j, a j • Y j := by
  ext r
  simp [kroneckerRowId_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, Finset.sum_ite_eq]

section ErrorIdentities

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Vector Kronecker-product consensus tracking error** of follower `i`:
`E_i = (d̄_i + β̄_i) Y_i - ā_i Y - β̄_i Y_L`, where `d̄_i = d_i ⊗ I_κ`, `β̄_i = β_i ⊗ I_κ`, and
`ā_i = a_i ⊗ I_κ`. -/
def consensusTrackingError (A : Matrix ι ι ℝ) (β : ι → ℝ) (Y : ι → κ → ℝ) (YL : κ → ℝ)
    (i : ι) : κ → ℝ :=
  (kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)) *ᵥ Y i -
    kroneckerRowId κ (A i) *ᵥ stackVec Y -
    kroneckerScalarId κ (β i) *ᵥ YL

theorem consensusTrackingError_def (A : Matrix ι ι ℝ) (β : ι → ℝ) (Y : ι → κ → ℝ) (YL : κ → ℝ)
    (i : ι) :
    consensusTrackingError A β Y YL i =
      (kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)) *ᵥ Y i -
        kroneckerRowId κ (A i) *ᵥ stackVec Y -
        kroneckerScalarId κ (β i) *ᵥ YL := by rfl

/-- Each coordinate `r : κ` of `consensusTrackingError` coincides with `scalarConsensusError` on the
`r`-th output channel. -/
theorem consensusTrackingError_apply_eq_scalarConsensusError
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (Y : ι → κ → ℝ) (YL : κ → ℝ) (i : ι) (r : κ) :
    consensusTrackingError A β Y YL i r =
      scalarConsensusError A β (fun j ↦ Y j r) (YL r) i := by
  rw [consensusTrackingError_def, scalarConsensusError_eq_deg_sub]
  simp only [kroneckerScalarId_eq_smul_one, kroneckerRowId_mulVec_stackVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, dotProduct]
  ring

/-- Pairwise relative-output sum representation of `consensusTrackingError`:
`E_i = ∑_j a_{ij} • (Y_i - Y_j) + β_i • (Y_i - Y_L)`. -/
theorem consensusTrackingError_eq_sum (A : Matrix ι ι ℝ) (β : ι → ℝ) (Y : ι → κ → ℝ)
    (YL : κ → ℝ) (i : ι) :
    consensusTrackingError A β Y YL i =
      (∑ j, A i j • (Y i - Y j)) + β i • (Y i - YL) := by
  ext r
  rw [consensusTrackingError_apply_eq_scalarConsensusError, scalarConsensusError_def]
  simp

/-- Pinned-Laplacian linear-combination form of `consensusTrackingError`:
`E_i = ∑_j (pinnedLaplacian A β)_{ij} • (Y_j - Y_L)`. -/
theorem consensusTrackingError_eq_pinnedLaplacian_smul [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (Y : ι → κ → ℝ) (YL : κ → ℝ) (i : ι) :
    consensusTrackingError A β Y YL i =
      ∑ j, pinnedLaplacian A β i j • (Y j - YL) := by
  ext r
  rw [consensusTrackingError_apply_eq_scalarConsensusError,
    scalarConsensusError_eq_pinnedLaplacian_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- Stacked network Kronecker-product identity:
`stackVec E = (pinnedLaplacian A β ⊗ₖ I_κ) *ᵥ stackVec (fun j ↦ Y_j - Y_L)`. -/
theorem stackVec_consensusTrackingError [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (Y : ι → κ → ℝ) (YL : κ → ℝ) :
    stackVec (consensusTrackingError A β Y YL) =
      (pinnedLaplacian A β ⊗ₖ (1 : Matrix κ κ ℝ)) *ᵥ stackVec (fun j ↦ Y j - YL) := by
  ext ⟨i, r⟩
  rw [stackVec_apply, consensusTrackingError_eq_pinnedLaplacian_smul]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul,
    Finset.sum_ite_eq]

/-- **Exact tracking-error inversion**: whenever `pinnedLaplacian A β` is invertible, each
follower's tracking deviation `Y_i - Y_L` is recovered from the local consensus errors via
`Y_i - Y_L = ∑_j ((pinnedLaplacian A β)⁻¹)_{ij} • E_j`. -/
theorem sub_leader_eq_inv_pinnedLaplacian_smul [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} (hP : IsUnit (pinnedLaplacian A β))
    (Y : ι → κ → ℝ) (YL : κ → ℝ) (i : ι) :
    Y i - YL = ∑ j, (pinnedLaplacian A β)⁻¹ i j • consensusTrackingError A β Y YL j := by
  have hdet : IsUnit (pinnedLaplacian A β).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  ext r
  rw [Pi.sub_apply]
  have hvec : ((pinnedLaplacian A β)⁻¹ *ᵥ
      (pinnedLaplacian A β *ᵥ fun k ↦ Y k r - YL r)) i = Y i r - YL r := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [← hvec]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [consensusTrackingError_eq_pinnedLaplacian_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- Under connected pinned graph hypotheses, all local consensus tracking errors vanish if and only
if every follower output equals the leader output (`∀ i, Y i = YL`). -/
theorem consensusTrackingError_eq_zero_iff
    {A : Matrix ι ι ℝ} {β : ι → ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (Y : ι → κ → ℝ) (YL : κ → ℝ) :
    (∀ i, consensusTrackingError A β Y YL i = 0) ↔ ∀ i, Y i = YL := by
  classical
  have hP := isUnit_pinnedLaplacian hA hconn hβ_nonneg hβ_pos
  refine ⟨fun h0 i ↦ sub_eq_zero.mp ?_, fun hY i ↦ ?_⟩
  · rw [sub_leader_eq_inv_pinnedLaplacian_smul hP Y YL i]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, smul_zero]
  · rw [consensusTrackingError_eq_sum]
    simp [hY]

end ErrorIdentities

end KroneckerConsensusError

section DNDIProtocol

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Time derivative of the vector consensus tracking error**: if each follower output `Y j` has
derivative `dY j` at `t` and the leader output `YL` has derivative `dYL` at `t`, then `E_i` has
derivative `(d̄_i + β̄_i) dY_i - ā_i dY - β̄_i dYL` (`= consensusTrackingError A β dY dYL i`) at
`t`. -/
theorem hasDerivAt_consensusTrackingError
    {A : Matrix ι ι ℝ} {β : ι → ℝ}
    {Y : ι → ℝ → κ → ℝ} {dY : ι → κ → ℝ}
    {YL : ℝ → κ → ℝ} {dYL : κ → ℝ} {t : ℝ}
    (hY : ∀ j, HasDerivAt (Y j) (dY j) t)
    (hYL : HasDerivAt YL dYL t) (i : ι) :
    HasDerivAt (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
      ((kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)) *ᵥ dY i -
        kroneckerRowId κ (A i) *ᵥ stackVec dY -
        kroneckerScalarId κ (β i) *ᵥ dYL) t := by
  rw [hasDerivAt_pi]
  intro r
  have hYr : ∀ j, HasDerivAt (fun s ↦ Y j s r) (dY j r) t :=
    fun j ↦ (hasDerivAt_pi.mp (hY j)) r
  have hYLr : HasDerivAt (fun s ↦ YL s r) (dYL r) t :=
    (hasDerivAt_pi.mp hYL) r
  have h1 := (hYr i).const_mul (weightedDegree A i + β i)
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hYr j).const_mul (A i j)
  have h3 := hYLr.const_mul (β i)
  have hcomb := (h1.fun_sub h2).fun_sub h3
  have hfun_eq : (fun s ↦ (weightedDegree A i + β i) * Y i s r -
      (∑ j, A i j * Y j s r) - β i * YL s r) =
      fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i r := by
    funext s
    rw [consensusTrackingError_apply_eq_scalarConsensusError, scalarConsensusError_eq_deg_sub]
    rfl
  rw [hfun_eq] at hcomb
  refine hcomb.congr_deriv ?_
  change _ = consensusTrackingError A β dY dYL i r
  rw [consensusTrackingError_apply_eq_scalarConsensusError, scalarConsensusError_eq_deg_sub]
  rfl

/-- **Distributed Nonlinear Dynamic Inversion (DNDI) consensus tracking control law**:
`U_i = g_Y(X_i)⁻¹ (-f_Y(X_i) + (d̄_i + β̄_i)⁻¹ (ā_i dY + β̄_i dYL - K_i E_i))`. -/
def dndiControl (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix κ κ ℝ)
    (fY : ι → κ → ℝ) (gY : ι → Matrix κ κ ℝ)
    (Y dY : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) : κ → ℝ :=
  (gY i)⁻¹ *ᵥ (-fY i +
    (kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i))⁻¹ *ᵥ
      (kroneckerRowId κ (A i) *ᵥ stackVec dY +
        kroneckerScalarId κ (β i) *ᵥ dYL -
        K i *ᵥ consensusTrackingError A β Y YL i))

theorem dndiControl_def (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix κ κ ℝ)
    (fY : ι → κ → ℝ) (gY : ι → Matrix κ κ ℝ)
    (Y dY : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) :
    dndiControl A β K fY gY Y dY YL dYL i =
      (gY i)⁻¹ *ᵥ (-fY i +
        (kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i))⁻¹ *ᵥ
          (kroneckerRowId κ (A i) *ᵥ stackVec dY +
            kroneckerScalarId κ (β i) *ᵥ dYL -
            K i *ᵥ consensusTrackingError A β Y YL i)) := by rfl

private lemma isUnit_det_kroneckerScalarId_add {c₁ c₂ : ℝ} (hc : c₁ + c₂ ≠ 0) :
    IsUnit (kroneckerScalarId κ c₁ + kroneckerScalarId κ c₂).det := by
  rw [kroneckerScalarId_eq_smul_one, kroneckerScalarId_eq_smul_one, ← add_smul,
    Matrix.det_smul, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)

/-- **Algebraic equivalence of the DNDI control law**: when `gY i` is invertible and
`weightedDegree A i + β i ≠ 0`, `U i = dndiControl A β K fY gY Y dY YL dYL i` holds if and only if
the closed-loop algebraic error-dynamics balance
`(d̄_i + β̄_i)(f_Y(X_i) + g_Y(X_i) U_i) - ā_i dY - β̄_i dYL + K_i E_i = 0` holds. -/
theorem dndiControl_iff_error_algebraic
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {fY : ι → κ → ℝ} {gY : ι → Matrix κ κ ℝ}
    {Y dY : ι → κ → ℝ} {YL dYL : κ → ℝ} {U : ι → κ → ℝ} {i : ι}
    (hg : IsUnit (gY i)) (hc : weightedDegree A i + β i ≠ 0) :
    U i = dndiControl A β K fY gY Y dY YL dYL i ↔
      (kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)) *ᵥ
          (fY i + gY i *ᵥ U i) -
        kroneckerRowId κ (A i) *ᵥ stackVec dY -
        kroneckerScalarId κ (β i) *ᵥ dYL +
        K i *ᵥ consensusTrackingError A β Y YL i = 0 := by
  let D : Matrix κ κ ℝ := kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)
  let R : κ → ℝ := kroneckerRowId κ (A i) *ᵥ stackVec dY +
    kroneckerScalarId κ (β i) *ᵥ dYL - K i *ᵥ consensusTrackingError A β Y YL i
  have hg_det : IsUnit (gY i).det := (Matrix.isUnit_iff_isUnit_det _).mp hg
  have hD_det : IsUnit D.det := isUnit_det_kroneckerScalarId_add hc
  change U i = (gY i)⁻¹ *ᵥ (-fY i + D⁻¹ *ᵥ R) ↔
    D *ᵥ (fY i + gY i *ᵥ U i) - kroneckerRowId κ (A i) *ᵥ stackVec dY -
      kroneckerScalarId κ (β i) *ᵥ dYL + K i *ᵥ consensusTrackingError A β Y YL i = 0
  constructor
  · intro hU
    have hgU : gY i *ᵥ U i = -fY i + D⁻¹ *ᵥ R := by
      rw [hU, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg_det, Matrix.one_mulVec]
    have hDf : D *ᵥ (fY i + gY i *ᵥ U i) = R := by
      rw [hgU, add_neg_cancel_left, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD_det,
        Matrix.one_mulVec]
    rw [hDf]
    dsimp only [R]
    abel
  · intro hbal
    have hDf : D *ᵥ (fY i + gY i *ᵥ U i) = R := by
      dsimp only [R]
      calc D *ᵥ (fY i + gY i *ᵥ U i)
          = (D *ᵥ (fY i + gY i *ᵥ U i) - kroneckerRowId κ (A i) *ᵥ stackVec dY -
              kroneckerScalarId κ (β i) *ᵥ dYL + K i *ᵥ consensusTrackingError A β Y YL i) +
              (kroneckerRowId κ (A i) *ᵥ stackVec dY +
                kroneckerScalarId κ (β i) *ᵥ dYL -
                K i *ᵥ consensusTrackingError A β Y YL i) := by abel
        _ = R := by rw [hbal, zero_add]
    have hfU : fY i + gY i *ᵥ U i = D⁻¹ *ᵥ R := by
      rw [← hDf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD_det, Matrix.one_mulVec]
    have hgU : gY i *ᵥ U i = -fY i + D⁻¹ *ᵥ R := by
      calc gY i *ᵥ U i = -fY i + (fY i + gY i *ᵥ U i) := by abel
        _ = -fY i + D⁻¹ *ᵥ R := by rw [hfU]
    calc U i = (gY i)⁻¹ *ᵥ (gY i *ᵥ U i) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg_det, Matrix.one_mulVec]
      _ = (gY i)⁻¹ *ᵥ (-fY i + D⁻¹ *ᵥ R) := by rw [hgU]

/-- **Closed-loop first-order error ODE under DNDI**: along differentiable trajectories satisfying
`dY i = fY i + gY i *ᵥ U i` and `U i = dndiControl A β K fY gY (fun j ↦ Y j t) dY (YL t) dYL i`
with `IsUnit (gY i)` and `weightedDegree A i + β i ≠ 0`, the consensus tracking error satisfies
`E_i'(t) = -K_i E_i(t)`. -/
theorem hasDerivAt_consensusTrackingError_of_dndiControl
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {fY : ι → κ → ℝ} {gY : ι → Matrix κ κ ℝ}
    {Y : ι → ℝ → κ → ℝ} {dY : ι → κ → ℝ}
    {YL : ℝ → κ → ℝ} {dYL : κ → ℝ} {U : ι → κ → ℝ} {i : ι} {t : ℝ}
    (hY : ∀ j, HasDerivAt (Y j) (dY j) t)
    (hYL : HasDerivAt YL dYL t)
    (hdY : dY i = fY i + gY i *ᵥ U i)
    (hU : U i = dndiControl A β K fY gY (fun j ↦ Y j t) dY (YL t) dYL i)
    (hg : IsUnit (gY i)) (hc : weightedDegree A i + β i ≠ 0) :
    HasDerivAt (fun s ↦ consensusTrackingError A β (fun j ↦ Y j s) (YL s) i)
      (-(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i)) t := by
  have hbal := (dndiControl_iff_error_algebraic hg hc).mp hU
  rw [← hdY] at hbal
  refine (hasDerivAt_consensusTrackingError hY hYL i).congr_deriv ?_
  calc (kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)) *ᵥ dY i -
        kroneckerRowId κ (A i) *ᵥ stackVec dY -
        kroneckerScalarId κ (β i) *ᵥ dYL
      = ((kroneckerScalarId κ (weightedDegree A i) + kroneckerScalarId κ (β i)) *ᵥ dY i -
          kroneckerRowId κ (A i) *ᵥ stackVec dY -
          kroneckerScalarId κ (β i) *ᵥ dYL +
          K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i) -
          K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i := by abel
    _ = -(K i *ᵥ consensusTrackingError A β (fun j ↦ Y j t) (YL t) i) := by
        rw [hbal, zero_sub]

/-- Closed-form network output rate vector `dY` induced simultaneously across all followers by the
coupled DNDI algebraic loop:
`dY_i = dYL - ∑_j ((pinnedLaplacian A β)⁻¹)_{ij} • (K_j E_j)`. -/
def networkDndiOutputDeriv [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix κ κ ℝ)
    (Y : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) : κ → ℝ :=
  dYL - ∑ j, (pinnedLaplacian A β)⁻¹ i j • (K j *ᵥ consensusTrackingError A β Y YL j)

theorem networkDndiOutputDeriv_def [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix κ κ ℝ)
    (Y : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) :
    networkDndiOutputDeriv A β K Y YL dYL i =
      dYL - ∑ j, (pinnedLaplacian A β)⁻¹ i j •
        (K j *ᵥ consensusTrackingError A β Y YL j) := by rfl

/-- Closed-form network DNDI control vector `U` decoupled via `networkDndiOutputDeriv`:
`U_i = g_Y(X_i)⁻¹ (dY_i - f_Y(X_i))`. -/
def networkDndiControl [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix κ κ ℝ)
    (fY : ι → κ → ℝ) (gY : ι → Matrix κ κ ℝ)
    (Y : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) : κ → ℝ :=
  (gY i)⁻¹ *ᵥ (networkDndiOutputDeriv A β K Y YL dYL i - fY i)

theorem networkDndiControl_def [DecidableEq ι]
    (A : Matrix ι ι ℝ) (β : ι → ℝ) (K : ι → Matrix κ κ ℝ)
    (fY : ι → κ → ℝ) (gY : ι → Matrix κ κ ℝ)
    (Y : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) :
    networkDndiControl A β K fY gY Y YL dYL i =
      (gY i)⁻¹ *ᵥ (networkDndiOutputDeriv A β K Y YL dYL i - fY i) := by rfl

/-- Under connected pinned graph hypotheses and invertible decoupling matrices `gY i`, the explicit
pair `(networkDndiOutputDeriv, networkDndiControl)` satisfies the coupled plant-and-DNDI algebraic
equations at every follower `i`. -/
theorem networkDndiControl_spec [DecidableEq ι]
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {fY : ι → κ → ℝ} {gY : ι → Matrix κ κ ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hg : ∀ i, IsUnit (gY i))
    (Y : ι → κ → ℝ) (YL dYL : κ → ℝ) (i : ι) :
    networkDndiOutputDeriv A β K Y YL dYL i =
        fY i + gY i *ᵥ networkDndiControl A β K fY gY Y YL dYL i ∧
      networkDndiControl A β K fY gY Y YL dYL i =
        dndiControl A β K fY gY Y (networkDndiOutputDeriv A β K Y YL dYL) YL dYL i := by
  let P := pinnedLaplacian A β
  let rhs : ι → κ → ℝ := fun j ↦ -(K j *ᵥ consensusTrackingError A β Y YL j)
  have hP : IsUnit P := isUnit_pinnedLaplacian hA hconn hβ_nonneg hβ_pos
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hg_det : IsUnit (gY i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hg i)
  have hc : weightedDegree A i + β i ≠ 0 :=
    (weightedDegree_add_pinning_pos hA hconn hβ_nonneg hβ_pos i).ne'
  have hdY_eq : fY i + gY i *ᵥ networkDndiControl A β K fY gY Y YL dYL i =
      networkDndiOutputDeriv A β K Y YL dYL i := by
    rw [networkDndiControl_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg_det,
      Matrix.one_mulVec, add_sub_cancel]
  refine ⟨hdY_eq.symm, ?_⟩
  rw [dndiControl_iff_error_algebraic (hg i) hc, hdY_eq]
  have herr : consensusTrackingError A β (networkDndiOutputDeriv A β K Y YL dYL) dYL i = rhs i := by
    rw [consensusTrackingError_eq_pinnedLaplacian_smul]
    ext r
    have hsub : ∀ j, (networkDndiOutputDeriv A β K Y YL dYL j - dYL) r =
        (P⁻¹ *ᵥ fun l ↦ rhs l r) j := fun j ↦ by
      simp [networkDndiOutputDeriv_def, P, rhs, Matrix.mulVec, dotProduct]
    have hmul : (P *ᵥ (P⁻¹ *ᵥ fun l ↦ rhs l r)) i = rhs i r := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mulVec]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsub, Matrix.mulVec,
      dotProduct] using hmul
  change consensusTrackingError A β (networkDndiOutputDeriv A β K Y YL dYL) dYL i +
      K i *ᵥ consensusTrackingError A β Y YL i = 0
  rw [herr]
  dsimp only [rhs]
  exact neg_add_cancel _

/-- **Well-posedness of the coupled network DNDI protocol**: under connected pinned graph
hypotheses and invertible decoupling matrices `∀ i, IsUnit (gY i)`, there exists a unique pair
`(dY, U)` of network output derivatives and control inputs simultaneously satisfying
`dY_i = f_Y(X_i) + g_Y(X_i) U_i` and the DNDI control law at every follower `i`. -/
theorem existsUnique_network_dndiControl
    {A : Matrix ι ι ℝ} {β : ι → ℝ} {K : ι → Matrix κ κ ℝ}
    {fY : ι → κ → ℝ} {gY : ι → Matrix κ κ ℝ}
    (hA : IsUndirectedWeightedAdj A) (hconn : (supportGraph A).Connected)
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_pos : ∃ i₀, 0 < β i₀)
    (hg : ∀ i, IsUnit (gY i))
    (Y : ι → κ → ℝ) (YL dYL : κ → ℝ) :
    ∃! p : (ι → κ → ℝ) × (ι → κ → ℝ),
      ∀ i, p.1 i = fY i + gY i *ᵥ p.2 i ∧
        p.2 i = dndiControl A β K fY gY Y p.1 YL dYL i := by
  classical
  refine ⟨(networkDndiOutputDeriv A β K Y YL dYL, networkDndiControl A β K fY gY Y YL dYL),
    networkDndiControl_spec hA hconn hβ_nonneg hβ_pos hg Y YL dYL, ?_⟩
  rintro ⟨dY, U⟩ hp
  have hP := isUnit_pinnedLaplacian hA hconn hβ_nonneg hβ_pos
  have hdY_err : ∀ j, consensusTrackingError A β dY dYL j =
      -(K j *ᵥ consensusTrackingError A β Y YL j) := fun j ↦ by
    have hc := (weightedDegree_add_pinning_pos hA hconn hβ_nonneg hβ_pos j).ne'
    have hbal := (dndiControl_iff_error_algebraic (hg j) hc).mp (hp j).2
    rw [← (hp j).1] at hbal
    exact eq_neg_of_add_eq_zero_left hbal
  have hdY_eq : dY = networkDndiOutputDeriv A β K Y YL dYL := by
    ext i r
    have hsub := congrFun (sub_leader_eq_inv_pinnedLaplacian_smul hP dY dYL i) r
    simp only [hdY_err, smul_neg, Finset.sum_neg_distrib, Pi.sub_apply, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsub
    have hdef := congrFun (networkDndiOutputDeriv_def A β K Y YL dYL i) r
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hdef
    linarith
  have hU_eq : U = networkDndiControl A β K fY gY Y YL dYL := by
    ext i r
    have hg_det : IsUnit (gY i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hg i)
    have h1 : gY i *ᵥ U i = networkDndiOutputDeriv A β K Y YL dYL i - fY i := by
      have hi := (hp i).1
      rw [hdY_eq] at hi
      exact eq_sub_of_add_eq' hi.symm
    have h2 : U i = (gY i)⁻¹ *ᵥ (networkDndiOutputDeriv A β K Y YL dYL i - fY i) := by
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hg_det, Matrix.one_mulVec]
    rw [h2, networkDndiControl_def]
  exact Prod.ext hdY_eq hU_eq

end DNDIProtocol

end Papers.arxiv_2509_18022
