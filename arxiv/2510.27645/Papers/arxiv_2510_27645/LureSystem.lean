module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aron Karakai, Jaap Eising, Andrea
   Martinelli, Florian Dörfler, "Convergence Analysis of Distributed Optimization: A
   Dissipativity Framework", arXiv:2510.27645, https://arxiv.org/abs/2510.27645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.KroneckerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Network Lur'e Formulation and Distributed Gradient Descent

Formalization of the distributed optimization problem, local LTI plants with static oracle
feedback and linear network coupling, algebraic well-posedness criteria, fixed-point global
optimality for convex gradient methods, and distributed gradient descent (DGD).

## Main declarations

- `IsGlobalMinimizer`, `IsDistributedMinimizer`, `isDistributedMinimizer_iff_isGlobalMinimizer`.
- `LtiPlant` (`step`, `outCon`, `outOpt`, `_sub`), `LureAgent`, `flattenVec`, `unflattenVec`.
- `CoupledNetwork` (`coupleMulVec`, `blockA`..`blockHopt`, `IsClosedLoopSignals`, `IsWellPosed`,
  `isWellPosed_of_feedthrough_zero`, `isWellPosed_of_isUnit_one_sub_blockDcon_mul`,
  `closedLoopSignals`, `uMap`, `yMap`, `zMap`, `wMap`, `stepMap`, `traj`, `IsFixedPoint`).
- `isGlobalMinimizer_of_isClosedLoopSignals`, `isDistributedMinimizer_of_isClosedLoopSignals`,
  `isGlobalMinimizer_of_consensus_isClosedLoopSignals`, `isGlobalMinimizer_of_yMap_consensus`.
- `dgdPlant`, `dgdCouplingMatrix`, `dgdAgent`, `dgdNetwork`, `dgdHomogNetwork`,
  `dgdNetwork_isWellPosed`, `dgdNetwork_stepMap_apply`,
  `dgdHomogNetwork_sum_grad_eq_zero_of_isFixedPoint`.
- `twoAgentLaplacian`, `twoAgentDgdNetwork`, `twoAgentFeedthroughNetwork`.

## Source correspondence

Anchored to `main.tex` (Section II) and
`network-block-diagram-alt.tex`: `eq:opt-problem-global`, `eq:opt-problem-distributed`,
`sec:network-system-formulation`, `eq:sigma`, `fig:network-block-diagram`, `sec:distr-opt`,
`ex:DGD`, `eq:dgd`, `eq:dgd-lti`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_27645

/-! ### Global and Distributed Optimization Problems -/

section OptimizationProblem
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Global minimizer `xStar` of `∑ i, f i x` on `EuclideanSpace ℝ (Fin d)`. -/
def IsGlobalMinimizer (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : Prop := ∀ x, ∑ i, f i xStar ≤ ∑ i, f i x
theorem isGlobalMinimizer_def (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    IsGlobalMinimizer f xStar = ∀ x, ∑ i, f i xStar ≤ ∑ i, f i x := rfl
@[simp, grind =] theorem isGlobalMinimizer_iff {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    IsGlobalMinimizer f xStar ↔ ∀ x, ∑ i, f i xStar ≤ ∑ i, f i x := Iff.rfl
theorem isGlobalMinimizer_iff_isMinOn {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    IsGlobalMinimizer f xStar ↔ IsMinOn (fun x ↦ ∑ i, f i x) Set.univ xStar := by
  simp [IsMinOn, IsMinFilter]

/-- Consensus-constrained distributed minimizer `xStar : ι → EuclideanSpace ℝ (Fin d)`. -/
def IsDistributedMinimizer (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i j, xStar i = xStar j) ∧ ∀ x : ι → EuclideanSpace ℝ (Fin d),
    (∀ i j, x i = x j) → ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)
theorem isDistributedMinimizer_def (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : ι → EuclideanSpace ℝ (Fin d)) :
    IsDistributedMinimizer f xStar = ((∀ i j, xStar i = xStar j) ∧
      ∀ x : ι → EuclideanSpace ℝ (Fin d), (∀ i j, x i = x j) →
        ∑ i, f i (xStar i) ≤ ∑ i, f i (x i)) := rfl
@[simp, grind =] theorem isDistributedMinimizer_iff {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : ι → EuclideanSpace ℝ (Fin d)} :
    IsDistributedMinimizer f xStar ↔ (∀ i j, xStar i = xStar j) ∧
      ∀ x : ι → EuclideanSpace ℝ (Fin d), (∀ i j, x i = x j) →
        ∑ i, f i (xStar i) ≤ ∑ i, f i (x i) := Iff.rfl

/-- Equivalence between constant distributed minimizers and global minimizers for `[Nonempty ι]`. -/
theorem isDistributedMinimizer_iff_isGlobalMinimizer [Nonempty ι]
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {xStar : EuclideanSpace ℝ (Fin d)} :
    IsDistributedMinimizer f (fun _ ↦ xStar) ↔ IsGlobalMinimizer f xStar := by
  refine ⟨fun h x ↦ h.2 (fun _ ↦ x) fun _ _ ↦ rfl, fun h ↦ ⟨fun _ _ ↦ rfl, fun x hx ↦ ?_⟩⟩
  let i₀ : ι := Classical.arbitrary ι
  rw [show ∑ i, f i (x i) = ∑ i, f i (x i₀) from Finset.sum_congr rfl fun i _ ↦ by rw [hx i i₀]]
  exact h (x i₀)

end OptimizationProblem

/-! ### Local LTI Plant and Lur'e Agent -/

/-- Discrete-time local LTI plant with state `Fin n → ℝ`, interconnection `(u, y)`, and oracle
`(z, w)`. -/
@[ext] structure LtiPlant (n m p q r : ℕ) where
  /-- State transition matrix `A_i`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Interconnection input matrix `B_i`. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- Oracle input matrix `G_i`. -/
  G : Matrix (Fin n) (Fin r) ℝ
  /-- Interconnection output state matrix `Ccon_i`. -/
  Ccon : Matrix (Fin p) (Fin n) ℝ
  /-- Interconnection output direct-feedthrough matrix `Dcon_i`. -/
  Dcon : Matrix (Fin p) (Fin m) ℝ
  /-- Interconnection output oracle-feedthrough matrix `Hcon_i`. -/
  Hcon : Matrix (Fin p) (Fin r) ℝ
  /-- Oracle output state matrix `Copt_i`. -/
  Copt : Matrix (Fin q) (Fin n) ℝ
  /-- Oracle output interconnection-feedthrough matrix `Dopt_i`. -/
  Dopt : Matrix (Fin q) (Fin m) ℝ
  /-- Oracle output direct-feedthrough matrix `Hopt_i`. -/
  Hopt : Matrix (Fin q) (Fin r) ℝ

namespace LtiPlant
variable {n m p q r : ℕ} (plant : LtiPlant n m p q r)

/-- One-step state transition `x⁺ = A x + B u + G w`. -/
def step (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) : Fin n → ℝ :=
  plant.A *ᵥ x + plant.B *ᵥ u + plant.G *ᵥ w
theorem step_def : plant.step = fun x u w ↦ plant.A *ᵥ x + plant.B *ᵥ u + plant.G *ᵥ w := rfl
@[simp, grind =] theorem step_apply (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) :
    plant.step x u w = plant.A *ᵥ x + plant.B *ᵥ u + plant.G *ᵥ w := rfl

/-- Interconnection output `y = Ccon x + Dcon u + Hcon w`. -/
def outCon (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) : Fin p → ℝ :=
  plant.Ccon *ᵥ x + plant.Dcon *ᵥ u + plant.Hcon *ᵥ w
theorem outCon_def :
    plant.outCon = fun x u w ↦ plant.Ccon *ᵥ x + plant.Dcon *ᵥ u + plant.Hcon *ᵥ w := rfl
@[simp, grind =] theorem outCon_apply (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) :
    plant.outCon x u w = plant.Ccon *ᵥ x + plant.Dcon *ᵥ u + plant.Hcon *ᵥ w := rfl

/-- Oracle output `z = Copt x + Dopt u + Hopt w`. -/
def outOpt (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) : Fin q → ℝ :=
  plant.Copt *ᵥ x + plant.Dopt *ᵥ u + plant.Hopt *ᵥ w
theorem outOpt_def :
    plant.outOpt = fun x u w ↦ plant.Copt *ᵥ x + plant.Dopt *ᵥ u + plant.Hopt *ᵥ w := rfl
@[simp, grind =] theorem outOpt_apply (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin r → ℝ) :
    plant.outOpt x u w = plant.Copt *ᵥ x + plant.Dopt *ᵥ u + plant.Hopt *ᵥ w := rfl

theorem step_sub (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : Fin m → ℝ) (w₁ w₂ : Fin r → ℝ) :
    plant.step x₁ u₁ w₁ - plant.step x₂ u₂ w₂ = plant.step (x₁ - x₂) (u₁ - u₂) (w₁ - w₂) := by
  simp only [step_apply, Matrix.mulVec_sub]; abel
theorem outCon_sub (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : Fin m → ℝ) (w₁ w₂ : Fin r → ℝ) :
    plant.outCon x₁ u₁ w₁ - plant.outCon x₂ u₂ w₂ =
      plant.outCon (x₁ - x₂) (u₁ - u₂) (w₁ - w₂) := by
  simp only [outCon_apply, Matrix.mulVec_sub]; abel
theorem outOpt_sub (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : Fin m → ℝ) (w₁ w₂ : Fin r → ℝ) :
    plant.outOpt x₁ u₁ w₁ - plant.outOpt x₂ u₂ w₂ =
      plant.outOpt (x₁ - x₂) (u₁ - u₂) (w₁ - w₂) := by
  simp only [outOpt_apply, Matrix.mulVec_sub]; abel

end LtiPlant

/-- Local Lur'e agent pairing an LTI `plant` with a static nonlinear `oracle`. -/
@[ext] structure LureAgent (n m p q r : ℕ) where
  /-- Local discrete-time LTI subsystem `Σ_i`. -/
  plant : LtiPlant n m p q r
  /-- Static nonlinear oracle map `φ_i : (Fin q → ℝ) → (Fin r → ℝ)`. -/
  oracle : (Fin q → ℝ) → (Fin r → ℝ)

/-! ### Vector Flattening and Coupled Network Interconnection -/

section Flattening
variable {ι : Type*} {k l : ι → ℕ}

/-- Flattens `∀ i, Fin (k i) → ℝ` into `(Σ i, Fin (k i)) → ℝ`. -/
def flattenVec (v : ∀ i, Fin (k i) → ℝ) : (Σ i, Fin (k i)) → ℝ := fun s ↦ v s.1 s.2
theorem flattenVec_def : (flattenVec (ι := ι) (k := k)) = fun v s ↦ v s.1 s.2 := rfl
@[simp, grind =] theorem flattenVec_apply (v : ∀ i, Fin (k i) → ℝ) (s : Σ i, Fin (k i)) :
    flattenVec v s = v s.1 s.2 := rfl
theorem flattenVec_sub (v₁ v₂ : ∀ i, Fin (k i) → ℝ) :
    flattenVec (v₁ - v₂) = flattenVec v₁ - flattenVec v₂ := rfl

/-- Unflattens `(Σ i, Fin (k i)) → ℝ` into `∀ i, Fin (k i) → ℝ`. -/
def unflattenVec (v : (Σ i, Fin (k i)) → ℝ) : ∀ i, Fin (k i) → ℝ := fun i a ↦ v ⟨i, a⟩
theorem unflattenVec_def : (unflattenVec (ι := ι) (k := k)) = fun v i a ↦ v ⟨i, a⟩ := rfl
@[simp, grind =] theorem unflattenVec_apply (v : (Σ i, Fin (k i)) → ℝ) (i : ι) (a : Fin (k i)) :
    unflattenVec v i a = v ⟨i, a⟩ := rfl
@[simp] theorem unflattenVec_flattenVec (v : ∀ i, Fin (k i) → ℝ) :
    unflattenVec (flattenVec v) = v := rfl
@[simp] theorem flattenVec_unflattenVec (v : (Σ i, Fin (k i)) → ℝ) :
    flattenVec (unflattenVec v) = v := rfl

/-- Block-diagonal matrix multiplication acts coordinatewise on `flattenVec`. -/
theorem blockDiagonal'_mulVec_flattenVec [DecidableEq ι] [Fintype ι]
    (B : ∀ i, Matrix (Fin (k i)) (Fin (l i)) ℝ) (x : ∀ i, Fin (l i) → ℝ)
    (i : ι) (a : Fin (k i)) :
    (Matrix.blockDiagonal' B *ᵥ flattenVec x) ⟨i, a⟩ = (B i *ᵥ x i) a := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.blockDiagonal'_apply, flattenVec_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact Finset.sum_eq_zero fun b _ ↦ by rw [dite_eq_right (Ne.symm hj), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Flattening

/-- Network of `LureAgent`s coupled linearly by `u = M y`. -/
@[ext] structure CoupledNetwork (ι : Type*) (n m p q r : ι → ℕ) where
  /-- Indexed family of local Lur'e agents `Σ_i` and oracles `φ_i`. -/
  agents : ∀ i, LureAgent (n i) (m i) (p i) (q i) (r i)
  /-- Global linear coupling matrix `M` satisfying `u = M y`. -/
  M : Matrix (Σ i, Fin (m i)) (Σ i, Fin (p i)) ℝ

namespace CoupledNetwork

section CouplingAndBlocks
variable {ι : Type*} {n m p q r : ι → ℕ}

/-- Linear network coupling action `y ↦ M y`. -/
def coupleMulVec [Fintype ι] (net : CoupledNetwork ι n m p q r)
    (y : ∀ i, Fin (p i) → ℝ) : ∀ i, Fin (m i) → ℝ := fun i a ↦ (net.M *ᵥ flattenVec y) ⟨i, a⟩
theorem coupleMulVec_def [Fintype ι] (net : CoupledNetwork ι n m p q r) :
    net.coupleMulVec = fun y i a ↦ (net.M *ᵥ flattenVec y) ⟨i, a⟩ := rfl
@[simp, grind =] theorem coupleMulVec_apply [Fintype ι] (net : CoupledNetwork ι n m p q r)
    (y : ∀ i, Fin (p i) → ℝ) (i : ι) (a : Fin (m i)) :
    net.coupleMulVec y i a = (net.M *ᵥ flattenVec y) ⟨i, a⟩ := rfl
@[simp] theorem flattenVec_coupleMulVec [Fintype ι] (net : CoupledNetwork ι n m p q r)
    (y : ∀ i, Fin (p i) → ℝ) : flattenVec (net.coupleMulVec y) = net.M *ᵥ flattenVec y := rfl
theorem coupleMulVec_sub [Fintype ι] (net : CoupledNetwork ι n m p q r)
    (y₁ y₂ : ∀ i, Fin (p i) → ℝ) :
    net.coupleMulVec y₁ - net.coupleMulVec y₂ = net.coupleMulVec (y₁ - y₂) := by
  ext i a; simp only [Pi.sub_apply, coupleMulVec_apply, flattenVec_sub, Matrix.mulVec_sub]

section Blocks
variable [DecidableEq ι] (net : CoupledNetwork ι n m p q r)

/-- Global block-diagonal matrix `diag(A_i)`. -/
def blockA : Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.A
theorem blockA_def : net.blockA = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.A := rfl
@[simp, grind =] theorem blockA_apply_eq (k : ι) (a b : Fin (n k)) :
    net.blockA ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.A a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(B_i)`. -/
def blockB : Matrix (Σ i, Fin (n i)) (Σ i, Fin (m i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.B
theorem blockB_def : net.blockB = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.B := rfl
@[simp, grind =] theorem blockB_apply_eq (k : ι) (a : Fin (n k)) (b : Fin (m k)) :
    net.blockB ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.B a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(G_i)`. -/
def blockG : Matrix (Σ i, Fin (n i)) (Σ i, Fin (r i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.G
theorem blockG_def : net.blockG = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.G := rfl
@[simp, grind =] theorem blockG_apply_eq (k : ι) (a : Fin (n k)) (b : Fin (r k)) :
    net.blockG ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.G a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(Ccon_i)`. -/
def blockCcon : Matrix (Σ i, Fin (p i)) (Σ i, Fin (n i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Ccon
theorem blockCcon_def :
    net.blockCcon = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Ccon := rfl
@[simp, grind =] theorem blockCcon_apply_eq (k : ι) (a : Fin (p k)) (b : Fin (n k)) :
    net.blockCcon ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.Ccon a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(Dcon_i)`. -/
def blockDcon : Matrix (Σ i, Fin (p i)) (Σ i, Fin (m i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Dcon
theorem blockDcon_def :
    net.blockDcon = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Dcon := rfl
@[simp, grind =] theorem blockDcon_apply_eq (k : ι) (a : Fin (p k)) (b : Fin (m k)) :
    net.blockDcon ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.Dcon a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(Hcon_i)`. -/
def blockHcon : Matrix (Σ i, Fin (p i)) (Σ i, Fin (r i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Hcon
theorem blockHcon_def :
    net.blockHcon = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Hcon := rfl
@[simp, grind =] theorem blockHcon_apply_eq (k : ι) (a : Fin (p k)) (b : Fin (r k)) :
    net.blockHcon ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.Hcon a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(Copt_i)`. -/
def blockCopt : Matrix (Σ i, Fin (q i)) (Σ i, Fin (n i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Copt
theorem blockCopt_def :
    net.blockCopt = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Copt := rfl
@[simp, grind =] theorem blockCopt_apply_eq (k : ι) (a : Fin (q k)) (b : Fin (n k)) :
    net.blockCopt ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.Copt a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(Dopt_i)`. -/
def blockDopt : Matrix (Σ i, Fin (q i)) (Σ i, Fin (m i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Dopt
theorem blockDopt_def :
    net.blockDopt = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Dopt := rfl
@[simp, grind =] theorem blockDopt_apply_eq (k : ι) (a : Fin (q k)) (b : Fin (m k)) :
    net.blockDopt ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.Dopt a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _
/-- Global block-diagonal matrix `diag(Hopt_i)`. -/
def blockHopt : Matrix (Σ i, Fin (q i)) (Σ i, Fin (r i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Hopt
theorem blockHopt_def :
    net.blockHopt = Matrix.blockDiagonal' fun i ↦ (net.agents i).plant.Hopt := rfl
@[simp, grind =] theorem blockHopt_apply_eq (k : ι) (a : Fin (q k)) (b : Fin (r k)) :
    net.blockHopt ⟨k, a⟩ ⟨k, b⟩ = (net.agents k).plant.Hopt a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _

end Blocks
end CouplingAndBlocks

/-! ### Closed-Loop Signals, Well-Posedness, and Closed-Loop Dynamics -/

section WellPosedness
variable {ι : Type*} [Fintype ι] {n m p q r : ι → ℕ}

/-- Closed-loop signal consistency `(u, y, z, w)` at state `x`. -/
def IsClosedLoopSignals (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ)
    (u : ∀ i, Fin (m i) → ℝ) (y : ∀ i, Fin (p i) → ℝ) (z : ∀ i, Fin (q i) → ℝ)
    (w : ∀ i, Fin (r i) → ℝ) : Prop :=
  (∀ i, y i = (net.agents i).plant.outCon (x i) (u i) (w i)) ∧
    (∀ i, z i = (net.agents i).plant.outOpt (x i) (u i) (w i)) ∧
    (∀ i, w i = (net.agents i).oracle (z i)) ∧ u = net.coupleMulVec y
theorem isClosedLoopSignals_def (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ)
    (u : ∀ i, Fin (m i) → ℝ) (y : ∀ i, Fin (p i) → ℝ) (z : ∀ i, Fin (q i) → ℝ)
    (w : ∀ i, Fin (r i) → ℝ) :
    net.IsClosedLoopSignals x u y z w =
      ((∀ i, y i = (net.agents i).plant.outCon (x i) (u i) (w i)) ∧
        (∀ i, z i = (net.agents i).plant.outOpt (x i) (u i) (w i)) ∧
        (∀ i, w i = (net.agents i).oracle (z i)) ∧ u = net.coupleMulVec y) := rfl
@[simp, grind =] theorem isClosedLoopSignals_iff {net : CoupledNetwork ι n m p q r}
    {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ} {y : ∀ i, Fin (p i) → ℝ}
    {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ} :
    net.IsClosedLoopSignals x u y z w ↔
      (∀ i, y i = (net.agents i).plant.outCon (x i) (u i) (w i)) ∧
        (∀ i, z i = (net.agents i).plant.outOpt (x i) (u i) (w i)) ∧
        (∀ i, w i = (net.agents i).oracle (z i)) ∧ u = net.coupleMulVec y := Iff.rfl

/-- Incremental linear relations for the difference of two closed-loop signal tuples. -/
theorem IsClosedLoopSignals.sub_relations {net : CoupledNetwork ι n m p q r}
    {x₁ x₂ : ∀ i, Fin (n i) → ℝ} {u₁ u₂ : ∀ i, Fin (m i) → ℝ}
    {y₁ y₂ : ∀ i, Fin (p i) → ℝ} {z₁ z₂ : ∀ i, Fin (q i) → ℝ} {w₁ w₂ : ∀ i, Fin (r i) → ℝ}
    (h₁ : net.IsClosedLoopSignals x₁ u₁ y₁ z₁ w₁)
    (h₂ : net.IsClosedLoopSignals x₂ u₂ y₂ z₂ w₂) :
    (∀ i, y₁ i - y₂ i =
        (net.agents i).plant.outCon (x₁ i - x₂ i) (u₁ i - u₂ i) (w₁ i - w₂ i)) ∧
      (∀ i, z₁ i - z₂ i =
        (net.agents i).plant.outOpt (x₁ i - x₂ i) (u₁ i - u₂ i) (w₁ i - w₂ i)) ∧
      u₁ - u₂ = net.coupleMulVec (y₁ - y₂) :=
  ⟨fun i ↦ by rw [h₁.1 i, h₂.1 i, LtiPlant.outCon_sub],
   fun i ↦ by rw [h₁.2.1 i, h₂.2.1 i, LtiPlant.outOpt_sub],
   by rw [h₁.2.2.2, h₂.2.2.2, coupleMulVec_sub]⟩

/-- Well-posedness predicate: every state `x` admits a unique closed-loop tuple `(u, y, z, w)`. -/
def IsWellPosed (net : CoupledNetwork ι n m p q r) : Prop :=
  ∀ x, ∃! uyzw : (∀ i, Fin (m i) → ℝ) × (∀ i, Fin (p i) → ℝ) ×
      (∀ i, Fin (q i) → ℝ) × (∀ i, Fin (r i) → ℝ),
      net.IsClosedLoopSignals x uyzw.1 uyzw.2.1 uyzw.2.2.1 uyzw.2.2.2
theorem isWellPosed_def (net : CoupledNetwork ι n m p q r) :
    net.IsWellPosed = ∀ x, ∃! uyzw : (∀ i, Fin (m i) → ℝ) × (∀ i, Fin (p i) → ℝ) ×
        (∀ i, Fin (q i) → ℝ) × (∀ i, Fin (r i) → ℝ),
        net.IsClosedLoopSignals x uyzw.1 uyzw.2.1 uyzw.2.2.1 uyzw.2.2.2 := rfl
@[simp, grind =] theorem isWellPosed_iff {net : CoupledNetwork ι n m p q r} :
    net.IsWellPosed ↔ ∀ x, ∃! uyzw : (∀ i, Fin (m i) → ℝ) × (∀ i, Fin (p i) → ℝ) ×
        (∀ i, Fin (q i) → ℝ) × (∀ i, Fin (r i) → ℝ),
        net.IsClosedLoopSignals x uyzw.1 uyzw.2.1 uyzw.2.2.1 uyzw.2.2.2 := Iff.rfl

/-- Algebraic well-posedness when `Dcon_i = 0`, `Hcon_i = 0`, and `Hopt_i = 0` for all `i`. -/
theorem isWellPosed_of_feedthrough_zero (net : CoupledNetwork ι n m p q r)
    (hfeed : ∀ i, (net.agents i).plant.Dcon = 0 ∧
      (net.agents i).plant.Hcon = 0 ∧ (net.agents i).plant.Hopt = 0) : net.IsWellPosed := by
  intro x
  let y := fun i ↦ (net.agents i).plant.Ccon *ᵥ x i
  let u := net.coupleMulVec y
  let z := fun i ↦ (net.agents i).plant.Copt *ᵥ x i + (net.agents i).plant.Dopt *ᵥ u i
  let w := fun i ↦ (net.agents i).oracle (z i)
  refine ⟨(u, y, z, w), ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ rfl, rfl⟩, ?_⟩
  · rcases hfeed i with ⟨hD, hHc, _⟩; simp [y, LtiPlant.outCon_apply, hD, hHc]
  · rcases hfeed i with ⟨_, _, hHo⟩; simp [z, LtiPlant.outOpt_apply, hHo]
  · rintro ⟨u', y', z', w'⟩ ⟨hy', hz', hw', hu'⟩; dsimp only at hy' hz' hw' hu'
    have hy_eq : y' = y := funext fun i ↦ by
      rcases hfeed i with ⟨hD, hHc, _⟩; simpa [y, LtiPlant.outCon_apply, hD, hHc] using hy' i
    have hu_eq : u' = u := by rw [hu', hy_eq]
    have hz_eq : z' = z := funext fun i ↦ by
      rcases hfeed i with ⟨_, _, hHo⟩; simpa [z, LtiPlant.outOpt_apply, hHo, hu_eq] using hz' i
    have hw_eq : w' = w := funext fun i ↦ by rw [hw' i, hz_eq]
    simp [hu_eq, hy_eq, hz_eq, hw_eq]

/-- Algebraic well-posedness when `Hcon_i = 0`, `Hopt_i = 0`, and `1 - blockDcon * M` is a unit. -/
theorem isWellPosed_of_isUnit_one_sub_blockDcon_mul [DecidableEq ι]
    (net : CoupledNetwork ι n m p q r)
    (hH : ∀ i, (net.agents i).plant.Hcon = 0 ∧ (net.agents i).plant.Hopt = 0)
    (hUnit : IsUnit (1 - net.blockDcon * net.M)) : net.IsWellPosed := by
  obtain ⟨U, hU⟩ := hUnit
  let Uinv : Matrix (Σ i, Fin (p i)) (Σ i, Fin (p i)) ℝ := ↑U⁻¹
  have hmulR : (1 - net.blockDcon * net.M) * Uinv = 1 := by rw [← hU]; exact U.mul_inv
  have hmulL : Uinv * (1 - net.blockDcon * net.M) = 1 := by rw [← hU]; exact U.inv_mul
  intro x
  let yFlat := Uinv *ᵥ (net.blockCcon *ᵥ flattenVec x)
  let y := unflattenVec yFlat; let u := net.coupleMulVec y
  let z := fun i ↦ (net.agents i).plant.Copt *ᵥ x i + (net.agents i).plant.Dopt *ᵥ u i
  let w := fun i ↦ (net.agents i).oracle (z i)
  refine ⟨(u, y, z, w), ?_, ?_⟩
  · have hloop : yFlat = net.blockCcon *ᵥ flattenVec x + net.blockDcon *ᵥ flattenVec u := by
      refine eq_add_of_sub_eq ?_
      have hlin : (1 - net.blockDcon * net.M) *ᵥ yFlat = net.blockCcon *ᵥ flattenVec x := by
        rw [show yFlat = Uinv *ᵥ (net.blockCcon *ᵥ flattenVec x) from rfl,
          Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, u,
        flattenVec_coupleMulVec, y, flattenVec_unflattenVec] using hlin
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ rfl, rfl⟩
    · ext a; have hcoord := congr_fun hloop ⟨i, a⟩
      simp only [Pi.add_apply, blockCcon_def, blockDcon_def,
        blockDiagonal'_mulVec_flattenVec] at hcoord
      simpa [y, LtiPlant.outCon_apply, (hH i).1] using hcoord
    · simp [z, LtiPlant.outOpt_apply, (hH i).2]
  · rintro ⟨u', y', z', w'⟩ ⟨hy', hz', hw', hu'⟩; dsimp only at hy' hz' hw' hu'
    have hloop' : (1 - net.blockDcon * net.M) *ᵥ flattenVec y' =
        net.blockCcon *ᵥ flattenVec x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      refine sub_eq_iff_eq_add'.mpr ?_; ext ⟨i, a⟩
      have hcon := congr_fun (hy' i) a
      rw [← flattenVec_coupleMulVec, ← hu']
      simp only [flattenVec_apply, Pi.add_apply, blockCcon_def, blockDcon_def,
        blockDiagonal'_mulVec_flattenVec]
      rw [add_comm]; simpa [LtiPlant.outCon_apply, (hH i).1] using hcon
    have hy_eq : y' = y := by
      rw [← unflattenVec_flattenVec y', ← Matrix.one_mulVec (flattenVec y'), ← hmulL,
        ← Matrix.mulVec_mulVec, hloop']
    have hu_eq : u' = u := by rw [hu', hy_eq]
    have hz_eq : z' = z := funext fun i ↦ by
      simpa [z, LtiPlant.outOpt_apply, (hH i).2, hu_eq] using hz' i
    have hw_eq : w' = w := funext fun i ↦ by rw [hw' i, hz_eq]
    simp [hu_eq, hy_eq, hz_eq, hw_eq]

/-- Choice-selected closed-loop signal tuple `(u, y, z, w)` at state `x`. -/
noncomputable def closedLoopSignals (net : CoupledNetwork ι n m p q r)
    (x : ∀ i, Fin (n i) → ℝ) : (∀ i, Fin (m i) → ℝ) × (∀ i, Fin (p i) → ℝ) ×
      (∀ i, Fin (q i) → ℝ) × (∀ i, Fin (r i) → ℝ) :=
  @dite _ (∃ uyzw : (∀ i, Fin (m i) → ℝ) × (∀ i, Fin (p i) → ℝ) ×
      (∀ i, Fin (q i) → ℝ) × (∀ i, Fin (r i) → ℝ),
      net.IsClosedLoopSignals x uyzw.1 uyzw.2.1 uyzw.2.2.1 uyzw.2.2.2)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
theorem closedLoopSignals_def (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    net.closedLoopSignals x = @dite _ (∃ uyzw : (∀ i, Fin (m i) → ℝ) × (∀ i, Fin (p i) → ℝ) ×
        (∀ i, Fin (q i) → ℝ) × (∀ i, Fin (r i) → ℝ),
        net.IsClosedLoopSignals x uyzw.1 uyzw.2.1 uyzw.2.2.1 uyzw.2.2.2)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Closed-loop interconnection input map `u(x)`. -/
noncomputable def uMap (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    ∀ i, Fin (m i) → ℝ := (net.closedLoopSignals x).1
theorem uMap_def (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    net.uMap x = (net.closedLoopSignals x).1 := rfl
/-- Closed-loop interconnection output map `y(x)`. -/
noncomputable def yMap (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    ∀ i, Fin (p i) → ℝ := (net.closedLoopSignals x).2.1
theorem yMap_def (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    net.yMap x = (net.closedLoopSignals x).2.1 := rfl
/-- Closed-loop oracle input map `z(x)`. -/
noncomputable def zMap (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    ∀ i, Fin (q i) → ℝ := (net.closedLoopSignals x).2.2.1
theorem zMap_def (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    net.zMap x = (net.closedLoopSignals x).2.2.1 := rfl
/-- Closed-loop oracle output map `w(x)`. -/
noncomputable def wMap (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    ∀ i, Fin (r i) → ℝ := (net.closedLoopSignals x).2.2.2
theorem wMap_def (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    net.wMap x = (net.closedLoopSignals x).2.2.2 := rfl

/-- Closed-loop state transition map `x ↦ x⁺`. -/
noncomputable def stepMap (net : CoupledNetwork ι n m p q r) (x : ∀ i, Fin (n i) → ℝ) :
    ∀ i, Fin (n i) → ℝ := fun i ↦ (net.agents i).plant.step (x i) (net.uMap x i) (net.wMap x i)
theorem stepMap_def (net : CoupledNetwork ι n m p q r) :
    net.stepMap = fun x i ↦ (net.agents i).plant.step (x i) (net.uMap x i) (net.wMap x i) := rfl
@[simp, grind =] theorem stepMap_apply (net : CoupledNetwork ι n m p q r)
    (x : ∀ i, Fin (n i) → ℝ) (i : ι) :
    net.stepMap x i = (net.agents i).plant.step (x i) (net.uMap x i) (net.wMap x i) := rfl

/-- For a well-posed network, `(uMap x, yMap x, zMap x, wMap x)` satisfies `IsClosedLoopSignals`. -/
theorem isClosedLoopSignals_closedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) (x : ∀ i, Fin (n i) → ℝ) :
    net.IsClosedLoopSignals x (net.uMap x) (net.yMap x) (net.zMap x) (net.wMap x) := by
  have hex := (hwp x).exists
  have heq : net.closedLoopSignals x = Classical.choose hex := by
    rw [closedLoopSignals_def, dite_eq_left hex]
  simpa only [uMap_def, yMap_def, zMap_def, wMap_def, heq] using Classical.choose_spec hex

theorem outCon_stepMap {net : CoupledNetwork ι n m p q r} (hwp : net.IsWellPosed)
    (x : ∀ i, Fin (n i) → ℝ) (i : ι) :
    net.yMap x i = (net.agents i).plant.outCon (x i) (net.uMap x i) (net.wMap x i) :=
  (isClosedLoopSignals_closedLoopSignals hwp x).1 i
theorem outOpt_stepMap {net : CoupledNetwork ι n m p q r} (hwp : net.IsWellPosed)
    (x : ∀ i, Fin (n i) → ℝ) (i : ι) :
    net.zMap x i = (net.agents i).plant.outOpt (x i) (net.uMap x i) (net.wMap x i) :=
  (isClosedLoopSignals_closedLoopSignals hwp x).2.1 i
theorem oracle_stepMap {net : CoupledNetwork ι n m p q r} (hwp : net.IsWellPosed)
    (x : ∀ i, Fin (n i) → ℝ) (i : ι) :
    net.wMap x i = (net.agents i).oracle (net.zMap x i) :=
  (isClosedLoopSignals_closedLoopSignals hwp x).2.2.1 i
theorem couple_stepMap {net : CoupledNetwork ι n m p q r} (hwp : net.IsWellPosed)
    (x : ∀ i, Fin (n i) → ℝ) : net.uMap x = net.coupleMulVec (net.yMap x) :=
  (isClosedLoopSignals_closedLoopSignals hwp x).2.2.2

theorem closedLoopSignals_eq_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ}
    {y : ∀ i, Fin (p i) → ℝ} {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals x u y z w) : net.closedLoopSignals x = (u, y, z, w) :=
  (hwp x).unique (isClosedLoopSignals_closedLoopSignals hwp x) hsig
theorem uMap_eq_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ}
    {y : ∀ i, Fin (p i) → ℝ} {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals x u y z w) : net.uMap x = u :=
  congrArg Prod.fst (closedLoopSignals_eq_of_isClosedLoopSignals hwp hsig)
theorem yMap_eq_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ}
    {y : ∀ i, Fin (p i) → ℝ} {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals x u y z w) : net.yMap x = y :=
  congrArg (fun t ↦ t.2.1) (closedLoopSignals_eq_of_isClosedLoopSignals hwp hsig)
theorem zMap_eq_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ}
    {y : ∀ i, Fin (p i) → ℝ} {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals x u y z w) : net.zMap x = z :=
  congrArg (fun t ↦ t.2.2.1) (closedLoopSignals_eq_of_isClosedLoopSignals hwp hsig)
theorem wMap_eq_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ}
    {y : ∀ i, Fin (p i) → ℝ} {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals x u y z w) : net.wMap x = w :=
  congrArg (fun t ↦ t.2.2.2) (closedLoopSignals_eq_of_isClosedLoopSignals hwp hsig)

theorem stepMap_eq_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {x : ∀ i, Fin (n i) → ℝ} {u : ∀ i, Fin (m i) → ℝ}
    {y : ∀ i, Fin (p i) → ℝ} {z : ∀ i, Fin (q i) → ℝ} {w : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals x u y z w) :
    net.stepMap x = fun i ↦ (net.agents i).plant.step (x i) (u i) (w i) := by
  ext i a; rw [stepMap_apply, uMap_eq_of_isClosedLoopSignals hwp hsig,
    wMap_eq_of_isClosedLoopSignals hwp hsig]

theorem stepMap_sub_eq (net : CoupledNetwork ι n m p q r) (x₁ x₂ : ∀ i, Fin (n i) → ℝ) (i : ι) :
    net.stepMap x₁ i - net.stepMap x₂ i = (net.agents i).plant.step (x₁ i - x₂ i)
      (net.uMap x₁ i - net.uMap x₂ i) (net.wMap x₁ i - net.wMap x₂ i) := by
  simp only [stepMap_apply, LtiPlant.step_sub]

/-- Discrete-time closed-loop trajectory `x(k) = (stepMap^[k]) x₀` and fixed points. -/
noncomputable def traj (net : CoupledNetwork ι n m p q r)
    (x₀ : ∀ i, Fin (n i) → ℝ) (k : ℕ) : ∀ i, Fin (n i) → ℝ := (net.stepMap^[k]) x₀
theorem traj_def (net : CoupledNetwork ι n m p q r) (x₀ : ∀ i, Fin (n i) → ℝ) (k : ℕ) :
    net.traj x₀ k = (net.stepMap^[k]) x₀ := rfl
@[simp, grind =] theorem traj_zero (net : CoupledNetwork ι n m p q r) (x₀ : ∀ i, Fin (n i) → ℝ) :
    net.traj x₀ 0 = x₀ := rfl
@[simp, grind =] theorem traj_succ (net : CoupledNetwork ι n m p q r)
    (x₀ : ∀ i, Fin (n i) → ℝ) (k : ℕ) : net.traj x₀ (k + 1) = net.stepMap (net.traj x₀ k) :=
  Function.iterate_succ_apply' net.stepMap k x₀
/-- Predicate asserting `xStar` is a closed-loop fixed point (`stepMap xStar = xStar`). -/
def IsFixedPoint (net : CoupledNetwork ι n m p q r) (xStar : ∀ i, Fin (n i) → ℝ) : Prop :=
  net.stepMap xStar = xStar
theorem isFixedPoint_def (net : CoupledNetwork ι n m p q r) (xStar : ∀ i, Fin (n i) → ℝ) :
    net.IsFixedPoint xStar = (net.stepMap xStar = xStar) := rfl
@[simp, grind =] theorem isFixedPoint_iff {net : CoupledNetwork ι n m p q r}
    {xStar : ∀ i, Fin (n i) → ℝ} : net.IsFixedPoint xStar ↔ net.stepMap xStar = xStar := Iff.rfl
theorem traj_of_isFixedPoint {net : CoupledNetwork ι n m p q r}
    {xStar : ∀ i, Fin (n i) → ℝ} (hfix : net.IsFixedPoint xStar) (k : ℕ) :
    net.traj xStar k = xStar := by
  induction k with | zero => rfl | succ k ih => rw [traj_succ, ih, hfix]
theorem isFixedPoint_of_isClosedLoopSignals {net : CoupledNetwork ι n m p q r}
    (hwp : net.IsWellPosed) {xStar : ∀ i, Fin (n i) → ℝ} {uStar : ∀ i, Fin (m i) → ℝ}
    {yStar : ∀ i, Fin (p i) → ℝ} {zStar : ∀ i, Fin (q i) → ℝ} {wStar : ∀ i, Fin (r i) → ℝ}
    (hsig : net.IsClosedLoopSignals xStar uStar yStar zStar wStar)
    (hstep : ∀ i, (net.agents i).plant.step (xStar i) (uStar i) (wStar i) = xStar i) :
    net.IsFixedPoint xStar := by
  rw [isFixedPoint_iff, stepMap_eq_of_isClosedLoopSignals hwp hsig]; exact funext hstep

end WellPosedness
end CoupledNetwork

/-! ### Fixed-Point Global Optimality for Convex Gradient Oracles -/

section Optimality
variable {ι : Type*} [Fintype ι] {d : ℕ} {n m p : ι → ℕ}

private theorem sum_withLp_eq_zero {w : ι → Fin d → ℝ} (hw : ∑ i, w i = 0) :
    ∑ i, WithLp.toLp 2 (w i) = 0 := by
  ext a; have h := congr_fun hw a; simp only [Pi.zero_apply, Finset.sum_apply] at h; simp [h]

/-- Global optimality when convex gradient oracle inputs agree and oracle outputs sum to zero. -/
theorem isGlobalMinimizer_of_isClosedLoopSignals
    {net : CoupledNetwork ι n m p (fun _ ↦ d) (fun _ ↦ d)}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (horacle : ∀ i z, (net.agents i).oracle z = WithLp.ofLp (g i (WithLp.toLp 2 z)))
    {xStar : ∀ i, Fin (n i) → ℝ} {uStar : ∀ i, Fin (m i) → ℝ} {yStar : ∀ i, Fin (p i) → ℝ}
    {zStar wStar : ι → Fin d → ℝ} (hsig : net.IsClosedLoopSignals xStar uStar yStar zStar wStar)
    {xCommon : EuclideanSpace ℝ (Fin d)} (hz : ∀ i, zStar i = WithLp.ofLp xCommon)
    (hw : ∑ i, wStar i = 0) : IsGlobalMinimizer f xCommon := by
  have hgrad : ∀ i, g i xCommon = WithLp.toLp 2 (wStar i) := fun i ↦ by
    have hwi : wStar i = WithLp.ofLp (g i xCommon) := by
      simpa [hz i] using (hsig.2.2.1 i).trans (horacle i (zStar i))
    ext a; simp [hwi]
  have hsum_g : ∑ i, g i xCommon = 0 := by simp only [hgrad]; exact sum_withLp_eq_zero hw
  intro x
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (hconv i).add_inner_le_of_hasFDerivAt (hderiv i xCommon) x
  rwa [Finset.sum_add_distrib, ← sum_inner, hsum_g, inner_zero_left, add_zero] at hsum

/-- Distributed consensus optimality corollary of `isGlobalMinimizer_of_isClosedLoopSignals`. -/
theorem isDistributedMinimizer_of_isClosedLoopSignals [Nonempty ι]
    {net : CoupledNetwork ι n m p (fun _ ↦ d) (fun _ ↦ d)}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (horacle : ∀ i z, (net.agents i).oracle z = WithLp.ofLp (g i (WithLp.toLp 2 z)))
    {xStar : ∀ i, Fin (n i) → ℝ} {uStar : ∀ i, Fin (m i) → ℝ} {yStar : ∀ i, Fin (p i) → ℝ}
    {zStar wStar : ι → Fin d → ℝ} (hsig : net.IsClosedLoopSignals xStar uStar yStar zStar wStar)
    {xCommon : EuclideanSpace ℝ (Fin d)} (hz : ∀ i, zStar i = WithLp.ofLp xCommon)
    (hw : ∑ i, wStar i = 0) : IsDistributedMinimizer f (fun _ ↦ xCommon) :=
  isDistributedMinimizer_iff_isGlobalMinimizer.mpr
    (isGlobalMinimizer_of_isClosedLoopSignals hconv hderiv horacle hsig hz hw)

/-- Consensus `yStar i = yStar j` and `∑ i, wStar i = 0` imply global optimality when oracle and
interconnection output channels coincide. -/
theorem isGlobalMinimizer_of_consensus_isClosedLoopSignals [Nonempty ι]
    {net : CoupledNetwork ι n m (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d)}
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (horacle : ∀ i z, (net.agents i).oracle z = WithLp.ofLp (g i (WithLp.toLp 2 z)))
    (hchan : ∀ i, (net.agents i).plant.Copt = (net.agents i).plant.Ccon ∧
      (net.agents i).plant.Dopt = (net.agents i).plant.Dcon ∧
      (net.agents i).plant.Hopt = (net.agents i).plant.Hcon)
    {xStar : ∀ i, Fin (n i) → ℝ} {uStar : ∀ i, Fin (m i) → ℝ} {yStar zStar wStar : ι → Fin d → ℝ}
    (hsig : net.IsClosedLoopSignals xStar uStar yStar zStar wStar)
    (hy : ∀ i j, yStar i = yStar j) (hw : ∑ i, wStar i = 0) :
    ∃ xCommon : EuclideanSpace ℝ (Fin d),
      (∀ i, yStar i = WithLp.ofLp xCommon) ∧ IsGlobalMinimizer f xCommon := by
  let i₀ : ι := Classical.arbitrary ι
  let xCommon : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (yStar i₀)
  have hz : ∀ i, zStar i = WithLp.ofLp xCommon := fun i ↦ by
    rcases hchan i with ⟨hC, hD, hH⟩
    rw [hsig.2.1 i, LtiPlant.outOpt_apply, hC, hD, hH, ← LtiPlant.outCon_apply, ← hsig.1 i, hy i i₀]
  exact ⟨xCommon, fun i ↦ by rw [hy i i₀],
    isGlobalMinimizer_of_isClosedLoopSignals hconv hderiv horacle hsig hz hw⟩

/-- Well-posed closed-loop version of `isGlobalMinimizer_of_consensus_isClosedLoopSignals`. -/
theorem isGlobalMinimizer_of_yMap_consensus [Nonempty ι]
    {net : CoupledNetwork ι n m (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d)}
    (hwp : net.IsWellPosed) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    (horacle : ∀ i z, (net.agents i).oracle z = WithLp.ofLp (g i (WithLp.toLp 2 z)))
    (hchan : ∀ i, (net.agents i).plant.Copt = (net.agents i).plant.Ccon ∧
      (net.agents i).plant.Dopt = (net.agents i).plant.Dcon ∧
      (net.agents i).plant.Hopt = (net.agents i).plant.Hcon)
    {xStar : ∀ i, Fin (n i) → ℝ}
    (hy : ∀ i j, net.yMap xStar i = net.yMap xStar j) (hw : ∑ i, net.wMap xStar i = 0) :
    ∃ xCommon : EuclideanSpace ℝ (Fin d),
      (∀ i, net.yMap xStar i = WithLp.ofLp xCommon) ∧ IsGlobalMinimizer f xCommon :=
  isGlobalMinimizer_of_consensus_isClosedLoopSignals hconv hderiv horacle hchan
    (CoupledNetwork.isClosedLoopSignals_closedLoopSignals hwp xStar) hy hw

end Optimality

/-! ### Distributed Gradient Descent (DGD) in Lur'e Network Form -/

section DGD

/-- Local LTI plant for distributed gradient descent: `x⁺ = x - ρ u - η w`, `y = x`, `z = x`. -/
def dgdPlant (d : ℕ) (ρ η : ℝ) : LtiPlant d d d d d where
  A := 1; B := (-ρ) • 1; G := (-η) • 1; Ccon := 1; Dcon := 0; Hcon := 0
  Copt := 1; Dopt := 0; Hopt := 0
theorem dgdPlant_def (d : ℕ) (ρ η : ℝ) :
    dgdPlant d ρ η = LtiPlant.mk 1 ((-ρ) • 1) ((-η) • 1) 1 0 0 1 0 0 := rfl
@[simp, grind =] theorem dgdPlant_A (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).A = 1 := rfl
@[simp, grind =] theorem dgdPlant_B (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).B = (-ρ) • 1 := rfl
@[simp, grind =] theorem dgdPlant_G (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).G = (-η) • 1 := rfl
@[simp, grind =] theorem dgdPlant_Ccon (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).Ccon = 1 := rfl
@[simp, grind =] theorem dgdPlant_Dcon (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).Dcon = 0 := rfl
@[simp, grind =] theorem dgdPlant_Hcon (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).Hcon = 0 := rfl
@[simp, grind =] theorem dgdPlant_Copt (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).Copt = 1 := rfl
@[simp, grind =] theorem dgdPlant_Dopt (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).Dopt = 0 := rfl
@[simp, grind =] theorem dgdPlant_Hopt (d : ℕ) (ρ η : ℝ) : (dgdPlant d ρ η).Hopt = 0 := rfl
theorem dgdPlant_step (d : ℕ) (ρ η : ℝ) (x u w : Fin d → ℝ) :
    (dgdPlant d ρ η).step x u w = x - ρ • u - η • w := by
  rw [LtiPlant.step_apply, dgdPlant_A, dgdPlant_B, dgdPlant_G, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  simp only [Matrix.one_mulVec, neg_smul]; abel
theorem dgdPlant_outCon (d : ℕ) (ρ η : ℝ) (x u w : Fin d → ℝ) :
    (dgdPlant d ρ η).outCon x u w = x := by simp
theorem dgdPlant_outOpt (d : ℕ) (ρ η : ℝ) (x u w : Fin d → ℝ) :
    (dgdPlant d ρ η).outOpt x u w = x := by simp

/-- Kronecker product coupling matrix `L ⊗ I_d`. -/
def dgdCouplingMatrix {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) :
    Matrix (Σ _ : ι, Fin d) (Σ _ : ι, Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then L p.1 q.1 else 0
theorem dgdCouplingMatrix_def {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) :
    dgdCouplingMatrix L d = Matrix.of fun p q ↦ if p.2 = q.2 then L p.1 q.1 else 0 := rfl
@[simp, grind =] theorem dgdCouplingMatrix_apply {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ)
    (p q : Σ _ : ι, Fin d) : dgdCouplingMatrix L d p q = if p.2 = q.2 then L p.1 q.1 else 0 := rfl
theorem dgdCouplingMatrix_mulVec_flattenVec {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ)
    (d : ℕ) (y : ι → Fin d → ℝ) (i : ι) (a : Fin d) :
    (dgdCouplingMatrix L d *ᵥ flattenVec y) ⟨i, a⟩ = MonotoneOperator.kroneckerAct L y i a := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    dgdCouplingMatrix_apply, flattenVec_apply, MonotoneOperator.kroneckerAct_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Local Lur'e agent for distributed gradient descent with step sizes `(ρ, η)` and oracle `grad`.
-/
def dgdAgent (d : ℕ) (ρ η : ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) : LureAgent d d d d d where
  plant := dgdPlant d ρ η; oracle := grad
theorem dgdAgent_def (d : ℕ) (ρ η : ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) :
    dgdAgent d ρ η grad = LureAgent.mk (dgdPlant d ρ η) grad := rfl
@[simp, grind =] theorem dgdAgent_plant (d : ℕ) (ρ η : ℝ)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) : (dgdAgent d ρ η grad).plant = dgdPlant d ρ η := rfl
@[simp, grind =] theorem dgdAgent_oracle (d : ℕ) (ρ η : ℝ)
    (grad : (Fin d → ℝ) → (Fin d → ℝ)) : (dgdAgent d ρ η grad).oracle = grad := rfl
/-- Heterogeneous DGD network over coupling matrix `L` with per-agent step sizes `(ρ i, η i)`. -/
def dgdNetwork {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) :
    CoupledNetwork ι (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d) where
  agents := fun i ↦ dgdAgent d (ρ i) (η i) (grad i); M := dgdCouplingMatrix L d
theorem dgdNetwork_def {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) : dgdNetwork L d ρ η grad =
      CoupledNetwork.mk (fun i ↦ dgdAgent d (ρ i) (η i) (grad i)) (dgdCouplingMatrix L d) := rfl
@[simp, grind =] theorem dgdNetwork_agents {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (i : ι) :
    (dgdNetwork L d ρ η grad).agents i = dgdAgent d (ρ i) (η i) (grad i) := rfl
@[simp, grind =] theorem dgdNetwork_M {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) :
    (dgdNetwork L d ρ η grad).M = dgdCouplingMatrix L d := rfl
/-- Homogeneous DGD network over coupling matrix `L` with uniform step sizes `(ρ, η)`. -/
def dgdHomogNetwork {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) :
    CoupledNetwork ι (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d) (fun _ ↦ d) :=
  dgdNetwork L d (fun _ ↦ ρ) (fun _ ↦ η) grad
theorem dgdHomogNetwork_def {ι : Type*} (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) :
    dgdHomogNetwork L d ρ η grad = dgdNetwork L d (fun _ ↦ ρ) (fun _ ↦ η) grad := rfl

section DgdTheorems
variable {ι : Type*} [Fintype ι]

/-- Coupling operator of `dgdNetwork` equals `MonotoneOperator.kroneckerAct L`. -/
theorem dgdNetwork_coupleMulVec (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (y : ι → Fin d → ℝ) :
    (dgdNetwork L d ρ η grad).coupleMulVec y = MonotoneOperator.kroneckerAct L y := by
  ext i a; simp only [CoupledNetwork.coupleMulVec_apply, dgdNetwork_M]
  exact dgdCouplingMatrix_mulVec_flattenVec L d y i a

/-- Every `dgdNetwork` is algebraically well-posed. -/
theorem dgdNetwork_isWellPosed (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) : (dgdNetwork L d ρ η grad).IsWellPosed :=
  CoupledNetwork.isWellPosed_of_feedthrough_zero _ fun _ ↦ ⟨rfl, rfl, rfl⟩

/-- Explicit closed-loop signal characterization for `dgdNetwork`. -/
theorem dgdNetwork_isClosedLoopSignals_iff (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (x u y z w : ι → Fin d → ℝ) :
    (dgdNetwork L d ρ η grad).IsClosedLoopSignals x u y z w ↔
      y = x ∧ z = x ∧ (∀ i, w i = grad i (x i)) ∧ u = MonotoneOperator.kroneckerAct L x := by
  rw [CoupledNetwork.isClosedLoopSignals_iff]; constructor
  · rintro ⟨hy, hz, hw, hu⟩
    have hyx : y = x := funext fun i ↦ by simpa [dgdPlant_outCon] using hy i
    have hzx : z = x := funext fun i ↦ by simpa [dgdPlant_outOpt] using hz i
    exact ⟨hyx, hzx, fun i ↦ by simpa [hzx] using hw i, by rw [hu, hyx, dgdNetwork_coupleMulVec]⟩
  · rintro ⟨rfl, rfl, hw, hu⟩
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun i ↦ hw i, by rw [hu, dgdNetwork_coupleMulVec]⟩

/-- Closed-loop update of `dgdNetwork`: `x_i⁺ = x_i - η_i grad_i(x_i) - ρ_i (L ⊗ I_d x)_i`. -/
theorem dgdNetwork_stepMap_apply (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ι → ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (x : ι → Fin d → ℝ) (i : ι) :
    ((dgdNetwork L d ρ η grad).stepMap x) i =
      x i - η i • grad i (x i) - ρ i • MonotoneOperator.kroneckerAct L x i := by
  have hsig : (dgdNetwork L d ρ η grad).IsClosedLoopSignals x (MonotoneOperator.kroneckerAct L x)
      x x (fun j ↦ grad j (x j)) :=
    (dgdNetwork_isClosedLoopSignals_iff L d ρ η grad x _ x x _).mpr ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
  rw [congr_fun (CoupledNetwork.stepMap_eq_of_isClosedLoopSignals
    (dgdNetwork_isWellPosed L d ρ η grad) hsig) i, dgdNetwork_agents, dgdAgent_plant, dgdPlant_step]
  exact sub_right_comm (x i) (ρ i • MonotoneOperator.kroneckerAct L x i) (η i • grad i (x i))

/-- Closed-loop update of `dgdHomogNetwork`. -/
theorem dgdHomogNetwork_stepMap_apply (L : Matrix ι ι ℝ) (d : ℕ) (ρ η : ℝ)
    (grad : ι → (Fin d → ℝ) → (Fin d → ℝ)) (x : ι → Fin d → ℝ) (i : ι) :
    ((dgdHomogNetwork L d ρ η grad).stepMap x) i =
      x i - η • grad i (x i) - ρ • MonotoneOperator.kroneckerAct L x i :=
  dgdNetwork_stepMap_apply L d (fun _ ↦ ρ) (fun _ ↦ η) grad x i

/-- Scalar (`d = 1`) specialization matching `x_i⁺ = x_i - η grad_i(x_i) - ρ (L x)_i`. -/
theorem dgdHomogNetwork_scalar_stepMap_apply (L : Matrix ι ι ℝ) (ρ η : ℝ)
    (grad : ι → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (x : ι → Fin 1 → ℝ) (i : ι) :
    ((dgdHomogNetwork L 1 ρ η grad).stepMap x) i 0 =
      x i 0 - η * grad i (x i) 0 - ρ * (L *ᵥ fun j ↦ x j 0) i := by
  rw [dgdHomogNetwork_stepMap_apply]; simp [Matrix.mulVec, dotProduct, smul_eq_mul]

/-- At any fixed point of `dgdHomogNetwork` with zero column sums of `L` and `η ≠ 0`, the
gradients sum to zero. -/
theorem dgdHomogNetwork_sum_grad_eq_zero_of_isFixedPoint {L : Matrix ι ι ℝ}
    (hLcol : ∀ j, ∑ i, L i j = 0) {d : ℕ} {ρ η : ℝ} (hη : η ≠ 0)
    {grad : ι → (Fin d → ℝ) → (Fin d → ℝ)} {xStar : ι → Fin d → ℝ}
    (hfix : (dgdHomogNetwork L d ρ η grad).IsFixedPoint xStar) :
    ∑ i, grad i (xStar i) = 0 := by
  have heq : ∀ i, η • grad i (xStar i) + ρ • MonotoneOperator.kroneckerAct L xStar i = 0 := by
    intro i; ext a; have hi := congr_fun (congr_fun hfix i) a
    rw [dgdHomogNetwork_stepMap_apply] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hsum : η • ∑ i, grad i (xStar i) +
      ρ • ∑ i, MonotoneOperator.kroneckerAct L xStar i = 0 := by
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ heq i
  have hLsum : ∑ i, MonotoneOperator.kroneckerAct L xStar i = 0 := by
    ext a
    simp only [Finset.sum_apply, MonotoneOperator.kroneckerAct_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hLcol j, zero_mul]
  rw [hLsum, smul_zero, add_zero] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left hη

/-- Fixed-point optimality for `dgdHomogNetwork` at a consensus fixed point. -/
theorem dgdHomogNetwork_isGlobalMinimizer_of_isFixedPoint_consensus [Nonempty ι]
    {L : Matrix ι ι ℝ} (hLcol : ∀ j, ∑ i, L i j = 0) {d : ℕ} {ρ η : ℝ} (hη : η ≠ 0)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x)
    {xStar : ι → Fin d → ℝ}
    (hfix : (dgdHomogNetwork L d ρ η
      (fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z)))).IsFixedPoint xStar)
    (hcons : ∀ i j, xStar i = xStar j) :
    ∃ xCommon : EuclideanSpace ℝ (Fin d),
      (∀ i, xStar i = WithLp.ofLp xCommon) ∧ IsGlobalMinimizer f xCommon := by
  let grad : ι → (Fin d → ℝ) → (Fin d → ℝ) := fun i z ↦ WithLp.ofLp (g i (WithLp.toLp 2 z))
  let net := dgdHomogNetwork L d ρ η grad
  have hwp : net.IsWellPosed := dgdNetwork_isWellPosed L d (fun _ ↦ ρ) (fun _ ↦ η) grad
  have hsig : net.IsClosedLoopSignals xStar (MonotoneOperator.kroneckerAct L xStar) xStar xStar
      (fun i ↦ grad i (xStar i)) :=
    (dgdNetwork_isClosedLoopSignals_iff L d (fun _ ↦ ρ) (fun _ ↦ η) grad xStar _ xStar xStar
      _).mpr ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
  have hyMap : net.yMap xStar = xStar := CoupledNetwork.yMap_eq_of_isClosedLoopSignals hwp hsig
  have hwMap : net.wMap xStar = fun i ↦ grad i (xStar i) :=
    CoupledNetwork.wMap_eq_of_isClosedLoopSignals hwp hsig
  obtain ⟨xCommon, hy, hmin⟩ := isGlobalMinimizer_of_yMap_consensus hwp hconv hderiv (fun _ _ ↦ rfl)
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) (fun i j ↦ by rw [hyMap]; exact hcons i j)
    (by rw [hwMap]; exact dgdHomogNetwork_sum_grad_eq_zero_of_isFixedPoint hLcol hη hfix)
  exact ⟨xCommon, fun i ↦ by simpa [hyMap] using hy i, hmin⟩

end DgdTheorems
end DGD

/-! ### Non-Degenerate `N = 2` Benchmarks -/

section Benchmarks
noncomputable section

/-- Two-agent complete-graph Laplacian `[[1, -1], [-1, 1]]`. -/
def twoAgentLaplacian : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
theorem twoAgentLaplacian_def :
    twoAgentLaplacian = Matrix.of fun i j ↦ if i = j then (1 : ℝ) else -1 := rfl
@[simp, grind =] theorem twoAgentLaplacian_apply (i j : Fin 2) :
    twoAgentLaplacian i j = if i = j then (1 : ℝ) else -1 := rfl

private theorem twoAgentLaplacian_eq_lapMatrix :
    twoAgentLaplacian = (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ := by
  rw [SimpleGraph.lapMatrix_top]; ext i j
  simp only [Matrix.sub_apply, Matrix.of_apply, Fintype.card_fin, Matrix.natCast_apply]
  by_cases h : i = j <;> simp [h]
  norm_num

/-- `twoAgentLaplacian` has zero column sums. -/
theorem twoAgentLaplacian_col_sum (j : Fin 2) : ∑ i, twoAgentLaplacian i j = 0 := by
  have hsymm : twoAgentLaplacian.IsSymm :=
    twoAgentLaplacian_eq_lapMatrix ▸ SimpleGraph.isSymm_lapMatrix ℝ ⊤
  have hrow := congr_fun (show twoAgentLaplacian *ᵥ 1 = 0 from
    twoAgentLaplacian_eq_lapMatrix ▸ SimpleGraph.lapMatrix_mulVec_one_eq_zero ℝ ⊤) j
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hrow
  simpa only [← hsymm.apply] using hrow

/-- Shared target point `(1, -2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def twoAgentTarget : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2
theorem twoAgentTarget_def :
    twoAgentTarget = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -2 := rfl
@[simp, grind =] theorem twoAgentTarget_apply (i : Fin 2) :
    twoAgentTarget i = if i = 0 then (1 : ℝ) else -2 := rfl

/-- Heterogeneous quadratic local costs on `EuclideanSpace ℝ (Fin 2)`. -/
def twoAgentQuadCost (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) * ‖x - twoAgentTarget‖ ^ 2 else ‖x - twoAgentTarget‖ ^ 2
theorem twoAgentQuadCost_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    twoAgentQuadCost i x = if i = 0 then (1 / 2 : ℝ) * ‖x - twoAgentTarget‖ ^ 2
      else ‖x - twoAgentTarget‖ ^ 2 := rfl

/-- Gradient field of `twoAgentQuadCost`. -/
def twoAgentQuadGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then x - twoAgentTarget else (2 : ℝ) • (x - twoAgentTarget)
theorem twoAgentQuadGrad_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    twoAgentQuadGrad i x =
      if i = 0 then x - twoAgentTarget else (2 : ℝ) • (x - twoAgentTarget) := rfl

private theorem convexOn_univ_norm_sq_sub (c : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by simp only [add_smul, smul_sub]; abel
  set u := x - c; set v := y - c
  have hadd := norm_add_sq_real (a • u) (b • v); have hsub := norm_sub_sq_real u v
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
    real_inner_smul_left, real_inner_smul_right] at hadd
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [hadd, hsub]; linear_combination -(a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * (sub_eq_zero.mpr hab)
  have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul, hcomb]; linarith

/-- Each local cost `twoAgentQuadCost i` is convex on `Set.univ`. -/
theorem twoAgentQuadCost_convexOn (i : Fin 2) : ConvexOn ℝ Set.univ (twoAgentQuadCost i) := by
  by_cases hi : i = 0
  · rw [show twoAgentQuadCost i = fun x ↦ (1 / 2 : ℝ) • ‖x - twoAgentTarget‖ ^ 2 from by
      ext x; simp [twoAgentQuadCost_def, hi, smul_eq_mul]]
    exact (convexOn_univ_norm_sq_sub twoAgentTarget).smul (by norm_num)
  · rw [show twoAgentQuadCost i = fun x ↦ ‖x - twoAgentTarget‖ ^ 2 from by
      ext x; simp [twoAgentQuadCost_def, hi]]
    exact convexOn_univ_norm_sq_sub twoAgentTarget

/-- Each `twoAgentQuadCost i` has Fréchet derivative `innerSL ℝ (twoAgentQuadGrad i x)`. -/
theorem twoAgentQuadCost_hasFDerivAt (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (twoAgentQuadCost i) (innerSL ℝ (twoAgentQuadGrad i x)) x := by
  have hsq := ((hasFDerivAt_id x).sub (hasFDerivAt_const twoAgentTarget x)).norm_sq
  by_cases hi : i = 0
  · rw [show twoAgentQuadCost i = fun y ↦ (1 / 2 : ℝ) • ‖y - twoAgentTarget‖ ^ 2 from by
      ext y; simp [twoAgentQuadCost_def, hi, smul_eq_mul]]
    refine (hsq.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [twoAgentQuadGrad_def, hi, nsmul_eq_mul]
  · rw [show twoAgentQuadCost i = fun y ↦ ‖y - twoAgentTarget‖ ^ 2 from by
      ext y; simp [twoAgentQuadCost_def, hi]]
    refine hsq.congr_fderiv ?_; ext v; simp [twoAgentQuadGrad_def, hi, nsmul_eq_mul]

/-- Non-degenerate `N = 2, d = 2` heterogeneous DGD network over `twoAgentLaplacian`. -/
def twoAgentDgdNetwork :
    CoupledNetwork (Fin 2) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 2) :=
  dgdNetwork twoAgentLaplacian 2 (fun i ↦ if i = 0 then (1 / 3 : ℝ) else 1 / 2)
    (fun i ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 5)
    (fun i z ↦ WithLp.ofLp (twoAgentQuadGrad i (WithLp.toLp 2 z)))
theorem twoAgentDgdNetwork_def : twoAgentDgdNetwork = dgdNetwork twoAgentLaplacian 2
    (fun i ↦ if i = 0 then (1 / 3 : ℝ) else 1 / 2) (fun i ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 5)
    (fun i z ↦ WithLp.ofLp (twoAgentQuadGrad i (WithLp.toLp 2 z))) := rfl
theorem twoAgentDgdNetwork_isWellPosed : twoAgentDgdNetwork.IsWellPosed :=
  dgdNetwork_isWellPosed twoAgentLaplacian 2 _ _ _

/-- Consensus fixed point and global/distributed optimality for `twoAgentDgdNetwork`. -/
theorem twoAgentDgdNetwork_fixedPoint_and_optimality :
    twoAgentDgdNetwork.IsFixedPoint (fun _ ↦ WithLp.ofLp twoAgentTarget) ∧
      IsGlobalMinimizer twoAgentQuadCost twoAgentTarget ∧
      IsDistributedMinimizer twoAgentQuadCost (fun _ ↦ twoAgentTarget) := by
  have hfix : twoAgentDgdNetwork.IsFixedPoint (fun _ ↦ WithLp.ofLp twoAgentTarget) := by
    rw [CoupledNetwork.isFixedPoint_iff]; ext i a
    rw [twoAgentDgdNetwork_def, dgdNetwork_stepMap_apply]
    fin_cases i <;> simp [MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two,
      twoAgentLaplacian_apply, twoAgentQuadGrad_def]
  have hsig := (dgdNetwork_isClosedLoopSignals_iff twoAgentLaplacian 2
    (fun i ↦ if i = 0 then (1 / 3 : ℝ) else 1 / 2)
    (fun i ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 5)
    (fun i z ↦ WithLp.ofLp (twoAgentQuadGrad i (WithLp.toLp 2 z)))
    (fun _ ↦ WithLp.ofLp twoAgentTarget)
    (MonotoneOperator.kroneckerAct twoAgentLaplacian (fun _ ↦ WithLp.ofLp twoAgentTarget))
    (fun _ ↦ WithLp.ofLp twoAgentTarget) (fun _ ↦ WithLp.ofLp twoAgentTarget)
    (fun i ↦ WithLp.ofLp (twoAgentQuadGrad i (WithLp.toLp 2 (WithLp.ofLp twoAgentTarget))))).mpr
    ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
  have hglob := isGlobalMinimizer_of_isClosedLoopSignals twoAgentQuadCost_convexOn
    twoAgentQuadCost_hasFDerivAt (fun _ _ ↦ rfl) hsig (fun _ ↦ rfl)
    (by ext a; simp [twoAgentQuadGrad_def])
  exact ⟨hfix, hglob, isDistributedMinimizer_iff_isGlobalMinimizer.mpr hglob⟩

/-- Non-degenerate `N = 2` network with nonzero feedthrough `Dcon₀ = (1 / 2) • 1`. -/
def twoAgentFeedthroughNetwork :
    CoupledNetwork (Fin 2) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) where
  agents i := LureAgent.mk (LtiPlant.mk 1 ((-1 : ℝ) • 1) ((-1 : ℝ) • 1) 1
    (if i = 0 then (1 / 2 : ℝ) • 1 else 0) 0 1 0 0) id
  M := dgdCouplingMatrix twoAgentLaplacian 1
theorem twoAgentFeedthroughNetwork_def :
    twoAgentFeedthroughNetwork = CoupledNetwork.mk (fun i ↦ LureAgent.mk (LtiPlant.mk 1
      ((-1 : ℝ) • 1) ((-1 : ℝ) • 1) 1 (if i = 0 then (1 / 2 : ℝ) • 1 else 0) 0 1 0 0) id)
      (dgdCouplingMatrix twoAgentLaplacian 1) := rfl

/-- Explicit algebraic loop invertibility and well-posedness for `twoAgentFeedthroughNetwork`. -/
theorem twoAgentFeedthroughNetwork_isWellPosed : twoAgentFeedthroughNetwork.IsWellPosed := by
  refine CoupledNetwork.isWellPosed_of_isUnit_one_sub_blockDcon_mul _ (fun _ ↦ ⟨rfl, rfl⟩) ?_
  let invMat : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ := Matrix.of fun p q ↦
    if p.1 = 0 then (if q.1 = 0 then 2 else -1) else (if q.1 = 0 then 0 else 1)
  refine ⟨⟨1 - twoAgentFeedthroughNetwork.blockDcon * twoAgentFeedthroughNetwork.M, invMat, ?_,
    ?_⟩, rfl⟩ <;>
  · ext ⟨i, a⟩ ⟨j, b⟩
    (fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, twoAgentFeedthroughNetwork_def,
        CoupledNetwork.blockDcon_def, Matrix.blockDiagonal'_apply, invMat])
    all_goals norm_num

end
end Benchmarks
end Papers.arxiv_2510_27645
