module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02889.Convergence

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Literal Nodewise Algorithm 1 (`\eqref{eq_main_mat_x1}`–`\eqref{eq_main_mat_g1}`)

Exact state-space realization and linear convergence proof for the literal nodewise delayed
DTAC-ADDOPT dynamics (`\eqref{eq_main_mat_x1}`–`\eqref{eq_main_mat_g1}`, Algorithm 1
`\label{alg_1}`), where each node `i` subtracts only its local slot-`0` gradient-tracking vector
`α • g_{k,i}` rather than all delayed buffer slots:

1. **Exact slot-`0` augmented realization (`dtacNodeAugStep`, `dtacNodeAugOrbit`)**: proves the
   1-to-1 buffer-unrolling theorem `dtacNodeAugOrbit_projBlock0_eq_nodeStep` showing that for all
   `k ≥ τbar`, the slot-`0` trajectories literally satisfy `dtacNodeXStep`, `dtacNodeYStep`,
   `dtacNodeZ`, and `dtacNodeGStep`.
2. **Gradient-tracking conservation and slot-`0` stationary mass (`slot0StatMass`)**: proves
   `sum_dtacNodeAugG_eq` and `0 < slot0StatMass C τ τbar ≤ 1`, which scales the effective
   average-gradient step size to `α * p₀` in Step-II.
3. **Perturbed `3 × 3` small-gain stability and linear convergence
   (`dtacNodeAddOpt_linear_convergence`)**: proves linear convergence of every agent's iterate
   `dtacNodeAugZ ... k (0, i)` to the unique global minimizer `zStar` on a nonempty step-size
   interval `(0, α_max)`, instantiated on a concrete two-agent heterogeneous-delay network
   (`exists_nontrivial_dtacNodeAddOpt_linear_convergence`).
-/

namespace Papers.arxiv_2510_02889

public section

noncomputable section

open Filter Finset Matrix Set
open scoped InnerProductSpace Matrix NNReal

/-! ### 1. Exact slot-`0` augmented realization of literal nodewise Algorithm 1 -/

section NodewiseDynamics

/-- Single synchronous step of the exact augmented realization of literal nodewise Algorithm 1
(`\eqref{eq_main_mat_x1}`–`\eqref{eq_main_mat_g1}`): only slot-`0` gradient-tracking entries
`injBlock0 (projBlock0 s.g)` enter the primal update. -/
def dtacNodeAugStep {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (s : DtacState n τbar m) : DtacState n τbar m :=
  let cBar := augConsensusMatrix (τbar := τbar) C τ
  let x' := augMulVec cBar s.x - α • injBlock0 (τbar := τbar) (projBlock0 s.g)
  let y' := cBar *ᵥ s.y
  let zCur : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ (s.y (0, i))⁻¹ • s.x (0, i)
  let zNext : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ (y' (0, i))⁻¹ • x' (0, i)
  ⟨x', y', augMulVec cBar s.g + injBlock0 (τbar := τbar) fun i ↦ g i (zNext i) - g i (zCur i)⟩

/-- `k`-th iterate of literal nodewise DTAC-ADDOPT starting from `dtacAugInit g x₀`. -/
def dtacNodeAugOrbit {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) : DtacState n τbar m :=
  (dtacNodeAugStep C τ g α)^[k] (dtacAugInit g x₀)

/-- Initial state of `dtacNodeAugOrbit`. -/
@[simp] theorem dtacNodeAugOrbit_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacNodeAugOrbit (τbar := τbar) C τ g x₀ α 0 = dtacAugInit g x₀ := by
  simp [dtacNodeAugOrbit]

/-- One-step recursion for `dtacNodeAugOrbit`. -/
theorem dtacNodeAugOrbit_succ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacNodeAugOrbit (τbar := τbar) C τ g x₀ α (k + 1) =
      dtacNodeAugStep C τ g α (dtacNodeAugOrbit (τbar := τbar) C τ g x₀ α k) :=
  Function.iterate_succ_apply' (dtacNodeAugStep C τ g α) k (dtacAugInit g x₀)

/-- Augmented primal iterate of literal nodewise Algorithm 1. -/
def dtacNodeAugX {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m) :=
  (dtacNodeAugOrbit (τbar := τbar) C τ g x₀ α k).x

/-- Augmented scalar weight iterate of literal nodewise Algorithm 1. -/
def dtacNodeAugY {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) : Fin (τbar + 1) × Fin n → ℝ :=
  (dtacNodeAugOrbit (τbar := τbar) C τ g x₀ α k).y

/-- Augmented gradient-tracking iterate of literal nodewise Algorithm 1. -/
def dtacNodeAugG {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m) :=
  (dtacNodeAugOrbit (τbar := τbar) C τ g x₀ α k).g

/-- Augmented ratio iterate of literal nodewise Algorithm 1. -/
def dtacNodeAugZ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ)
    (a : Fin (τbar + 1) × Fin n) : EuclideanSpace ℝ (Fin m) :=
  (dtacNodeAugY (τbar := τbar) C τ g x₀ α k a)⁻¹ •
    dtacNodeAugX (τbar := τbar) C τ g x₀ α k a

/-- Initial primal state of `dtacNodeAugX`. -/
@[simp] theorem dtacNodeAugX_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacNodeAugX (τbar := τbar) C τ g x₀ α 0 = injBlock0 (τbar := τbar) x₀ := by
  simp [dtacNodeAugX, dtacAugInit_x]

/-- Initial gradient-tracking state of `dtacNodeAugG`. -/
@[simp] theorem dtacNodeAugG_zero {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    dtacNodeAugG (τbar := τbar) C τ g x₀ α 0 = injBlock0 (τbar := τbar) (fun i ↦ g i (x₀ i)) := by
  simp [dtacNodeAugG, dtacAugInit_g]

/-- One-step recursion for `dtacNodeAugX`. -/
theorem dtacNodeAugX_succ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacNodeAugX (τbar := τbar) C τ g x₀ α (k + 1) =
      augMulVec (augConsensusMatrix (τbar := τbar) C τ)
        (dtacNodeAugX (τbar := τbar) C τ g x₀ α k) -
      α • injBlock0 (τbar := τbar) (projBlock0 (dtacNodeAugG (τbar := τbar) C τ g x₀ α k)) :=
  congrArg DtacState.x (dtacNodeAugOrbit_succ C τ g x₀ α k)

/-- Evaluation formula for `dtacNodeAugZ`. -/
theorem dtacNodeAugZ_apply {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) (a : Fin (τbar + 1) × Fin n) :
    dtacNodeAugZ (τbar := τbar) C τ g x₀ α k a =
      (dtacNodeAugY (τbar := τbar) C τ g x₀ α k a)⁻¹ •
        dtacNodeAugX (τbar := τbar) C τ g x₀ α k a := by
  rfl

/-- One-step recursion for `dtacNodeAugG`. -/
theorem dtacNodeAugG_succ {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacNodeAugG (τbar := τbar) C τ g x₀ α (k + 1) =
      augMulVec (augConsensusMatrix (τbar := τbar) C τ)
        (dtacNodeAugG (τbar := τbar) C τ g x₀ α k) +
      injBlock0 (τbar := τbar) fun i ↦
        g i (dtacNodeAugZ (τbar := τbar) C τ g x₀ α (k + 1) (0, i)) -
        g i (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i)) := by
  have hx := dtacNodeAugX_succ (τbar := τbar) C τ g x₀ α k
  have hy : dtacNodeAugY (τbar := τbar) C τ g x₀ α (k + 1) =
      augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacNodeAugY (τbar := τbar) C τ g x₀ α k :=
    congrArg DtacState.y (dtacNodeAugOrbit_succ C τ g x₀ α k)
  have hg := congrArg DtacState.g (dtacNodeAugOrbit_succ (τbar := τbar) C τ g x₀ α k)
  simp_rw [dtacNodeAugZ_apply, hx, hy]
  exact hg

/-- The scalar normalization iterates `dtacNodeAugY` coincide identically with `dtacAugY`. -/
theorem dtacNodeAugY_eq_dtacAugY {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    dtacNodeAugY (τbar := τbar) C τ g x₀ α k = dtacAugY (τbar := τbar) C τ g x₀ α k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hy1 : dtacNodeAugY (τbar := τbar) C τ g x₀ α (k + 1) =
        augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacNodeAugY (τbar := τbar) C τ g x₀ α k :=
      congrArg DtacState.y (dtacNodeAugOrbit_succ C τ g x₀ α k)
    have hy2 : dtacAugY (τbar := τbar) C τ g x₀ α (k + 1) =
        augConsensusMatrix (τbar := τbar) C τ *ᵥ dtacAugY (τbar := τbar) C τ g x₀ α k :=
      congrArg DtacState.y (dtacAugOrbit_succ C τ g x₀ α k)
    rw [hy1, hy2, ih]

/-- **Exact buffer-unrolling equivalence with literal nodewise Algorithm 1
(`\eqref{eq_main_mat_x1}`–`\eqref{eq_main_mat_g1}`):** for every `k ≥ τbar` and node `i`, the
slot-`0` projections of `dtacNodeAugOrbit` satisfy `dtacNodeXStep`, `dtacNodeYStep`, `dtacNodeZ`,
and `dtacNodeGStep` verbatim. -/
theorem dtacNodeAugOrbit_projBlock0_eq_nodeStep {n τbar m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) {k : ℕ} (hk : τbar ≤ k) (i : Fin n) :
    (projBlock0 (dtacNodeAugX (τbar := τbar) C τ g x₀ α (k + 1)) i =
      dtacNodeXStep (τbar := τbar) C τ (projBlock0 (dtacNodeAugG (τbar := τbar) C τ g x₀ α k)) α
        (fun r j ↦ projBlock0 (dtacNodeAugX (τbar := τbar) C τ g x₀ α (k - r.1)) j) i) ∧
    (projBlock0Scalar (dtacNodeAugY (τbar := τbar) C τ g x₀ α (k + 1)) i =
      dtacNodeYStep (τbar := τbar) C τ
        (fun r j ↦ projBlock0Scalar (dtacNodeAugY (τbar := τbar) C τ g x₀ α (k - r.1)) j) i) ∧
    (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α (k + 1)) i =
      dtacNodeZ (projBlock0Scalar (dtacNodeAugY (τbar := τbar) C τ g x₀ α (k + 1)) i)
        (projBlock0 (dtacNodeAugX (τbar := τbar) C τ g x₀ α (k + 1)) i)) ∧
    (projBlock0 (dtacNodeAugG (τbar := τbar) C τ g x₀ α (k + 1)) i =
      dtacNodeGStep (τbar := τbar) C τ g (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k))
        (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α (k + 1)))
        (fun r j ↦ projBlock0 (dtacNodeAugG (τbar := τbar) C τ g x₀ α (k - r.1)) j) i) := by
  refine ⟨?_, ?_, by
    simp [dtacNodeZ_def, projBlock0_apply, projBlock0Scalar_apply, dtacNodeAugZ_apply], ?_⟩
  · have hx := augMulVec_buffer_unroll C τ (dtacNodeAugX (τbar := τbar) C τ g x₀ α)
      (fun t ↦ -(α • injBlock0 (τbar := τbar)
        (projBlock0 (dtacNodeAugG (τbar := τbar) C τ g x₀ α t))))
      (fun t ↦ by rw [dtacNodeAugX_succ, sub_eq_add_neg]) hk i
    rw [projBlock0_apply, hx, Finset.sum_eq_single (0 : Fin (τbar + 1))]
    · simp only [dtacNodeXStep_def, mul_delayIndicator_eq_delayBlock, projBlock0_apply,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, Pi.neg_apply, Pi.smul_apply,
        injBlock0_zero_left, sub_eq_add_neg]
    · intro r _ hr
      simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  · simp_rw [dtacNodeAugY_eq_dtacAugY]
    have hy := (dtacAugOrbit_projBlock0_eq_delayed (τbar := τbar) C τ g x₀ α hk i).2.1
    simpa [dtacNodeYStep_def, mul_delayIndicator_eq_delayBlock] using hy
  · have hg := augMulVec_buffer_unroll C τ (dtacNodeAugG (τbar := τbar) C τ g x₀ α)
      (fun t ↦ injBlock0 (τbar := τbar) fun l ↦
        g l (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α (t + 1)) l) -
          g l (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α t) l))
      (fun t ↦ by simpa [projBlock0_apply] using dtacNodeAugG_succ (τbar := τbar) C τ g x₀ α t)
      hk i
    rw [projBlock0_apply, hg, Finset.sum_eq_single (0 : Fin (τbar + 1))]
    · simp only [dtacNodeGStep_def, mul_delayIndicator_eq_delayBlock, projBlock0_apply,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.sub_zero, injBlock0_zero_left]
    · intro r _ hr
      simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem

/-- Gradient-tracking sum conservation for literal nodewise Algorithm 1:
`∑ a, dtacNodeAugG ... k a = ∑ i, g i (dtacNodeAugZ ... k (0, i))`. -/
theorem sum_dtacNodeAugG_eq {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    ∑ a, dtacNodeAugG (τbar := τbar) C τ g x₀ α k a =
      ∑ i, g i (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i)) := by
  have haug := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  induction k with
  | zero =>
    have hz : ∀ i : Fin n, dtacNodeAugZ (τbar := τbar) C τ g x₀ α 0 (0, i) = x₀ i := fun i ↦ by
      simp [dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY, dtacAugY_zero]
    simp_rw [hz]; exact sum_injBlock0 (τbar := τbar) (fun i ↦ g i (x₀ i))
  | succ k ih =>
    rw [dtacNodeAugG_succ]
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_augMulVec_eq haug, sum_injBlock0,
      Finset.sum_sub_distrib, ih, add_sub_cancel]

/-- Network average of `dtacNodeAugG` equals `nodeAvgGrad` at slot-`0` estimates. -/
theorem augSumAvg_dtacNodeAugG_eq {n τbar m : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (k : ℕ) :
    augSumAvg (dtacNodeAugG (τbar := τbar) C τ g x₀ α k) =
      nodeAvgGrad g (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k)) := by
  rw [augSumAvg_def, sum_dtacNodeAugG_eq hC hτ, nodeAvgGrad_def]; rfl

/-- Total stationary probability mass `p₀ = ∑ i, augStationaryVec C τ τbar (0, i)` on slot `0`. -/
def slot0StatMass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) : ℝ :=
  ∑ i : Fin n, augStationaryVec C τ τbar (0, i)

/-- Strict positivity of `slot0StatMass` under column-stochasticity and irreducibility. -/
theorem slot0StatMass_pos {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    0 < slot0StatMass C τ τbar :=
  Finset.sum_pos (fun i _ ↦
    (augStationaryVec_pos_iff_mem hC hC_irr hτ (0, i)).mpr (zero_mem_essentialClass C τ τbar i))
    Finset.univ_nonempty

/-- Upper bound `slot0StatMass ≤ 1`. -/
theorem slot0StatMass_le_one {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    slot0StatMass C τ τbar ≤ 1 := by
  rw [slot0StatMass, ← sum_augStationaryVec hC hC_irr hτ, Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (f := fun r : Fin (τbar + 1) ↦ ∑ i : Fin n, augStationaryVec C τ τbar (r, i))
    (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ augStationaryVec_nonneg hC hC_irr hτ _)
    (Finset.mem_univ (0 : Fin (τbar + 1)))

/-- Three-component error vector for literal nodewise Algorithm 1. -/
def dtacNodeErrorVec {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m))
    (k : ℕ) : Fin 3 → ℝ :=
  ![steinBlockNorm (augLyapunovMatrix C τ τbar)
      (dtacNodeAugX (τbar := τbar) C τ g x₀ α k -
        fun a ↦ dtacAugYInf C τ τbar a • augSumAvg (dtacNodeAugX (τbar := τbar) C τ g x₀ α k)),
    ‖augSumAvg (dtacNodeAugX (τbar := τbar) C τ g x₀ α k) - zStar‖,
    steinBlockNorm (augLyapunovMatrix C τ τbar)
      (dtacNodeAugG (τbar := τbar) C τ g x₀ α k -
        fun a ↦ dtacAugYInf C τ τbar a •
          nodeAvgGrad g (projBlock0 (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k)))]

/-- Entrywise nonnegativity of `dtacNodeErrorVec`. -/
theorem dtacNodeErrorVec_nonneg {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m))
    (k : ℕ) (idx : Fin 3) : 0 ≤ dtacNodeErrorVec C τ τbar g x₀ α zStar k idx := by
  fin_cases idx
  · exact steinBlockNorm_nonneg _ _
  · exact norm_nonneg _
  · exact steinBlockNorm_nonneg _ _

end NodewiseDynamics

/-! ### 2. Perturbed `3 × 3` small-gain stability and linear convergence of Algorithm 1 -/

section NodewiseConvergenceProof

/-- Explicit Collatz–Wielandt small-gain criterion for `3 × 3` matrices with linear `α`-perturbation
around a lower-triangular block matrix of spectral radii `σ < 1` and `1 - α * μ₀`. -/
theorem perronRoot_lt_one_of_perturbed_threeByThree
    {σ μ₀ a00 a01 a02 a10 a12 a20 b20 b21 b22 : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hμ₀ : 0 < μ₀)
    (ha00 : 0 ≤ a00) (ha01 : 0 ≤ a01) (ha02 : 0 ≤ a02)
    (ha10 : 0 ≤ a10) (ha12 : 0 ≤ a12) (ha20 : 0 ≤ a20)
    (hb20 : 0 ≤ b20) (hb21 : 0 ≤ b21) (hb22 : 0 ≤ b22) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo (0 : ℝ) α₀,
      let G : Matrix (Fin 3) (Fin 3) ℝ :=
        !![σ + α * a00, α * a01, α * a02;
           α * a10, 1 - α * μ₀, α * a12;
           a20 + α * b20, α * b21, σ + α * b22]
      G.IsEntrywiseNonneg ∧ Matrix.perronRoot G < 1 := by
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  let w2 : ℝ := (a20 + 1) / (1 - σ)
  have hw2 : 0 < w2 := div_pos (by linarith) h1σ
  let w1 : ℝ := (a10 + a12 * w2 + 1) / μ₀
  have hw1 : 0 < w1 := div_pos (by positivity) hμ₀
  let D0 : ℝ := a00 + a01 * w1 + a02 * w2 + 1
  let D2 : ℝ := b20 + b21 * w1 + b22 * w2 + 1
  have hD0 : 0 < D0 := by dsimp only [D0]; positivity
  have hD2 : 0 < D2 := by dsimp only [D2]; positivity
  let α₀ : ℝ := min (min ((1 - σ) / D0) (1 / D2)) (1 / μ₀)
  have hα₀ : 0 < α₀ := lt_min (lt_min (div_pos h1σ hD0) (one_div_pos.mpr hD2)) (one_div_pos.mpr hμ₀)
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  intro G
  have hα_pos : 0 < α := hα.1
  have hα_0 : α < (1 - σ) / D0 :=
    lt_of_lt_of_le hα.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hα_2 : α < 1 / D2 :=
    lt_of_lt_of_le hα.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hα_μ : α < 1 / μ₀ := lt_of_lt_of_le hα.2 (min_le_right _ _)
  have hαμ1 : α * μ₀ < 1 := (lt_div_iff₀ hμ₀).mp hα_μ
  have hGnn : G.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [G, Matrix.of_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith
    · positivity
    · positivity
    · positivity
    · positivity
  let w : Fin 3 → ℝ := ![1, w1, w2]
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ by
    fin_cases i
    · exact zero_lt_one
    · exact hw1
    · exact hw2
  have hGw_lt : ∀ i : Fin 3, (G *ᵥ w) i < 1 * w i := fun i ↦ by
    rw [one_mul]
    fin_cases i
    · have hmul : α * D0 < 1 - σ := (lt_div_iff₀ hD0).mp hα_0
      change (G *ᵥ w) 0 < 1
      simp only [G, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      dsimp only [D0] at hmul; nlinarith
    · change (G *ᵥ w) 1 < w1
      simp only [G, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hμw1 : μ₀ * w1 = a10 + a12 * w2 + 1 := mul_div_cancel₀ _ hμ₀.ne'
      nlinarith
    · have hmul : α * D2 < 1 := (lt_div_iff₀ hD2).mp hα_2
      change (G *ᵥ w) 2 < w2
      simp only [G, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hσw2 : (1 - σ) * w2 = a20 + 1 := mul_div_cancel₀ _ h1σ.ne'
      dsimp only [D2] at hmul; nlinarith
  exact ⟨hGnn, Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hGnn zero_lt_one hw_pos hGw_lt⟩

private lemma node_norm_augSumAvg_le {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ‖augSumAvg w‖ ≤ (n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1)) * augEuclidNorm w := by
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  rw [augSumAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (τbar + 1) × Fin n))
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖w a‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← augEuclidNorm_sq, hcard] at hcs
  have hsum : ∑ a : Fin (τbar + 1) × Fin n, ‖w a‖ ≤
      √((n : ℝ) * ((τbar : ℝ) + 1)) * augEuclidNorm w := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (augEuclidNorm_nonneg w))
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hcs
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
    (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by ring)

private lemma node_sum_block0_norm_le {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, ‖w (0, i)‖ ≤ √(n : ℝ) * augEuclidNorm w := by
  have hsub : augEuclidNorm (fun i : Fin n ↦ w (0, i)) ≤ augEuclidNorm w := by
    refine le_of_sq_le_sq ?_ (augEuclidNorm_nonneg w)
    rw [augEuclidNorm_sq, augEuclidNorm_sq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun r : Fin (τbar + 1) ↦ ∑ i : Fin n, ‖w (r, i)‖ ^ 2)
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (τbar + 1)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w (0, i)‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← augEuclidNorm_sq] at hcs
  have hsum : ∑ i : Fin n, ‖w (0, i)‖ ≤ √(n : ℝ) * augEuclidNorm (fun i : Fin n ↦ w (0, i)) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (augEuclidNorm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; exact hcs
  exact hsum.trans (mul_le_mul_of_nonneg_left hsub (Real.sqrt_nonneg _))

private lemma node_sum_block0_augMulVec_sub_one_le {n τbar m : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (τ : Fin n → Fin n → ℕ) (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, ‖augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) w (0, i)‖ ≤
      (2 * √((n : ℝ) * ((τbar : ℝ) + 1))) * augEuclidNorm w := by
  have hCnn : ∀ i j, 0 ≤ C i j := fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC
  let Cbar := augConsensusMatrix (τbar := τbar) C τ
  let Iaug : Matrix (Fin (τbar + 1) × Fin n) (Fin (τbar + 1) × Fin n) ℝ := 1
  have hcol : ∀ b : Fin (τbar + 1) × Fin n, ∑ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b| ≤ 2 := by
    intro b
    by_cases hb0 : b.1.1 = 0
    · have hb1 : b.1 = 0 := Fin.ext hb0
      have hterm : ∀ i : Fin n,
          |Cbar (0, i) b - Iaug (0, i) b| ≤ C i b.2 + (if i = b.2 then 1 else 0) := fun i ↦ by
        have hC0 : Cbar (0, i) b = delayBlock C τ 0 i b.2 := by
          simp [Cbar, augConsensusMatrix_apply, hb0]
        have hI0 : Iaug (0, i) b = if i = b.2 then 1 else 0 := by
          dsimp only [Iaug]; rw [Matrix.one_apply]
          by_cases hij : i = b.2
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Prod.ext hb1.symm hij))),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij))]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij (congrArg Prod.snd h))),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
        rw [hC0, hI0]
        calc |delayBlock C τ 0 i b.2 - if i = b.2 then (1 : ℝ) else 0|
            ≤ |delayBlock C τ 0 i b.2| + |if i = b.2 then (1 : ℝ) else 0| := abs_sub _ _
          _ ≤ C i b.2 + (if i = b.2 then 1 else 0) := by
              rw [abs_of_nonneg (delayBlock_nonneg hCnn τ 0 i b.2)]
              refine add_le_add (delayBlock_le_of_nonneg hCnn τ 0 i b.2) ?_
              split_ifs <;> norm_num
      calc ∑ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b|
          ≤ ∑ i : Fin n, (C i b.2 + (if i = b.2 then 1 else 0)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = 2 := by
            rw [Finset.sum_add_distrib]; simp [Matrix.sum_col_of_mem_colStochastic hC b.2]; norm_num
    · have hI_zero : ∀ i : Fin n, Iaug (0, i) b = 0 := fun i ↦ by
        dsimp only [Iaug]; rw [Matrix.one_apply]
        simp [show ((0 : Fin (τbar + 1)), i) ≠ b from
          fun h ↦ hb0 (by simpa using congrArg (fun p ↦ p.1.1) h.symm)]
      by_cases hb1 : b.1.1 = 1
      · have hterm : ∀ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b| = if i = b.2 then 1 else 0 :=
          fun i ↦ by
            rw [hI_zero, sub_zero]
            have hC1 : Cbar (0, i) b = if i = b.2 then 1 else 0 := by
              simp [Cbar, augConsensusMatrix_apply, hb1, Matrix.one_apply]
            rw [hC1]; split_ifs <;> norm_num
        simp_rw [hterm]; simp
      · have hterm : ∀ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b| = 0 := fun i ↦ by
          rw [hI_zero, sub_zero]
          have hC2 : Cbar (0, i) b = 0 := by simp [Cbar, augConsensusMatrix_apply, hb0, hb1]
          rw [hC2, abs_zero]
        simp_rw [hterm]; simp
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (τbar + 1) × Fin n))
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖w a‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← augEuclidNorm_sq, hcard] at hcs
  have hsum : ∑ a : Fin (τbar + 1) × Fin n, ‖w a‖ ≤
      √((n : ℝ) * ((τbar : ℝ) + 1)) * augEuclidNorm w := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (augEuclidNorm_nonneg w))
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hcs
  calc ∑ i : Fin n, ‖augMulVec (Cbar - 1) w (0, i)‖
      ≤ ∑ i : Fin n, ∑ b, |Cbar (0, i) b - Iaug (0, i) b| * ‖w b‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [augMulVec_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [Matrix.sub_apply, norm_smul, Real.norm_eq_abs]
    _ = ∑ b, (∑ i : Fin n, |Cbar (0, i) b - Iaug (0, i) b|) * ‖w b‖ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul]
    _ ≤ 2 * ∑ b, ‖w b‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right (hcol b) (norm_nonneg _)
    _ ≤ (2 * √((n : ℝ) * ((τbar : ℝ) + 1))) * augEuclidNorm w := by nlinarith

private lemma node_euclid_injBlock0_centered_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    augEuclidNorm (injBlock0 (τbar := τbar) v -
        fun b ↦ dtacAugYInf C τ τbar b • augSumAvg (injBlock0 (τbar := τbar) v)) ≤
      2 * ∑ i : Fin n, ‖v i‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let S := ∑ i : Fin n, ‖v i‖
  have havg : ‖augSumAvg (injBlock0 (τbar := τbar) v)‖ ≤ (n : ℝ)⁻¹ * S := by
    rw [augSumAvg_def, sum_injBlock0, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
  have hsum_v : ∑ a : Fin (τbar + 1) × Fin n, ‖injBlock0 (τbar := τbar) v a‖ = S := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (τbar + 1))]
    · simp [S]
    · intro r _ hr; simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
    · intro hmem; exact absurd (Finset.mem_univ 0) hmem
  have hyinf_sum : ∑ a : Fin (τbar + 1) × Fin n, |dtacAugYInf C τ τbar a| = (n : ℝ) := by
    simp only [dtacAugYInf_def, Pi.smul_apply, smul_eq_mul]
    simp_rw [fun a ↦ abs_of_nonneg (mul_nonneg hn_pos.le (augStationaryVec_nonneg hC hC_irr hτ a))]
    simp [← Finset.mul_sum, sum_augStationaryVec hC hC_irr hτ]
  refine (augEuclidNorm_le_sum _).trans ?_
  calc ∑ a, ‖(injBlock0 (τbar := τbar) v -
          fun b ↦ dtacAugYInf C τ τbar b • augSumAvg (injBlock0 (τbar := τbar) v)) a‖
      ≤ ∑ a, (‖injBlock0 (τbar := τbar) v a‖ + |dtacAugYInf C τ τbar a| * ((n : ℝ)⁻¹ * S)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have h1 := norm_sub_le (injBlock0 (τbar := τbar) v a)
          (dtacAugYInf C τ τbar a • augSumAvg (injBlock0 (τbar := τbar) v))
        rw [norm_smul, Real.norm_eq_abs] at h1
        exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left havg (abs_nonneg _)))
    _ = (∑ a, ‖injBlock0 (τbar := τbar) v a‖) +
          (∑ a, |dtacAugYInf C τ τbar a|) * ((n : ℝ)⁻¹ * S) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = 2 * S := by
        rw [hsum_v, hyinf_sum, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]; ring

private lemma augEuclidNorm_dtacNodeAugX_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    {y : ℝ} (hy : ∀ a, |dtacAugYInf C τ τbar a| ≤ y)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    augEuclidNorm (dtacNodeAugX (τbar := τbar) C τ g x₀ α k) ≤
      dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 +
        (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * dtacNodeErrorVec C τ τbar g x₀ α zStar k 1 +
        (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * ‖zStar‖ := by
  obtain ⟨_, _, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  let xk := dtacNodeAugX (τbar := τbar) C τ g x₀ α k
  let xbar := augSumAvg xk
  let yinf := dtacAugYInf C τ τbar
  have hy_nn : 0 ≤ y := (abs_nonneg _).trans (hy (0, ⟨0, Nat.pos_of_neZero n⟩))
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  have hy_smul : ∀ z : EuclideanSpace ℝ (Fin m),
      augEuclidNorm (fun a ↦ yinf a • z) ≤ (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * ‖z‖ := by
    intro z
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [augEuclidNorm_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ a : Fin (τbar + 1) × Fin n, ‖yinf a • z‖ ^ 2
        ≤ ∑ _a : Fin (τbar + 1) × Fin n, y ^ 2 * ‖z‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hy a) 2) (sq_nonneg _)
      _ = y ^ 2 * ((n : ℝ) * ((τbar : ℝ) + 1)) * ‖z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have hdecomp : xk = (xk - fun a ↦ yinf a • xbar) +
      ((fun a ↦ yinf a • (xbar - zStar)) + fun a ↦ yinf a • zStar) := by
    ext a c; simp [smul_sub]
  have htri : augEuclidNorm xk ≤ augEuclidNorm (xk - fun a ↦ yinf a • xbar) +
      (augEuclidNorm (fun a ↦ yinf a • (xbar - zStar)) +
        augEuclidNorm (fun a ↦ yinf a • zStar)) := by
    conv_lhs => rw [hdecomp]
    exact (augEuclidNorm_add_le _ _).trans (add_le_add le_rfl (augEuclidNorm_add_le _ _))
  have h1 := (hbds (xk - fun a ↦ yinf a • xbar)).1
  have h2 := hy_smul (xbar - zStar)
  have h3 := hy_smul zStar
  change augEuclidNorm xk ≤ steinBlockNorm (augLyapunovMatrix C τ τbar)
      (xk - fun a ↦ yinf a • xbar) +
    (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * ‖xbar - zStar‖ +
    (y * √((n : ℝ) * ((τbar : ℝ) + 1))) * ‖zStar‖
  linarith

private lemma norm_dtacNodeAugZ_sub_augSumAvg_le {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m))
    {y_ γ₁ T : ℝ} (hy'_nn : 0 ≤ y_) (hT_nn : 0 ≤ T) (hγ₁_nn : 0 ≤ γ₁) (k : ℕ) (i : Fin n)
    (hy_inv : (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_)
    (hy_err : |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k) :
    ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) -
      augSumAvg (dtacNodeAugX (τbar := τbar) C τ g x₀ α k)‖ ≤
      y_ * dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 +
        y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k *
          augEuclidNorm (dtacNodeAugX (τbar := τbar) C τ g x₀ α k) := by
  obtain ⟨_, _, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  let xk := dtacNodeAugX (τbar := τbar) C τ g x₀ α k
  let yk := dtacAugY (τbar := τbar) C τ g x₀ α k
  let yinf := dtacAugYInf C τ τbar
  let xbar := augSumAvg xk
  let wx := xk - fun a ↦ yinf a • xbar
  have hyk_nn : 0 ≤ (yk (0, i))⁻¹ := inv_nonneg.mpr (dtacAugY_nonneg hC τ g x₀ α k (0, i))
  have hdecomp : dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - xbar =
      (yk (0, i))⁻¹ • wx (0, i) + ((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar := by
    rw [dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY]
    dsimp only [wx, xk, yk, yinf, xbar]
    rw [Pi.sub_apply, smul_sub, sub_smul, mul_smul, one_smul]; abel
  have h1 : ‖(yk (0, i))⁻¹ • wx (0, i)‖ ≤ y_ * dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 := by
    rw [norm_smul, Real.norm_of_nonneg hyk_nn]
    exact (mul_le_mul hy_inv (norm_apply_le_augEuclidNorm wx (0, i)) (norm_nonneg _) hy'_nn).trans
      (mul_le_mul_of_nonneg_left (hbds wx).1 hy'_nn)
  have h2 : ‖((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar‖ ≤
      y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k * augEuclidNorm xk := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hy_err (node_norm_augSumAvg_le xk) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Main linear convergence theorem for literal nodewise Algorithm 1
(`\eqref{eq_main_mat_x1}`–`\eqref{eq_main_mat_g1}`):** under irreducible column-stochastic weights
`C`, bounded heterogeneous delays `τ i j ≤ τbar`, positive zero-delay self-weights, and
`s`-strongly convex `l`-smooth local costs `f i`, there exists `α_max > 0` such that for every
step size `α ∈ (0, α_max)`, every agent's primal iterate `dtacNodeAugZ ... k (0, i)` converges
linearly to the unique global minimizer `zStar` and the global objective residual decays at twice
the geometric exponent. -/
theorem dtacNodeAddOpt_linear_convergence {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l)
    (hconv : ∀ i, StrongConvexOn Set.univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar) :
    ∃ α_max > 0, ∀ α ∈ Set.Ioo 0 α_max,
      ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (i : Fin n),
          ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ≤ M * ρ ^ k ∧
          globalObj f (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i)) - globalObj f zStar ≤
            ((n : ℝ) * l / 2) * M ^ 2 * ρ ^ (2 * k) := by
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_neZero n)
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  have hdiag : ∃ i : Fin n, 0 < delayBlock C τ 0 i i := ⟨i₀, hself i₀⟩
  obtain ⟨d, hd, hd_bds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  obtain ⟨σ, hσ_mem, _, hσ_contr⟩ :=
    steinBlockNorm_augConsensusMatrix_contraction hC hC_irr hτ hdiag
  obtain ⟨y₀, hy₀_pos, y_, hy'_pos, γ₁, hγ₁, T, hT_pos, hy_rates⟩ :=
    exists_dtacAugY_bounds_and_rates hC hC_irr hτ hself g x₀ 0
  have hP := (augLyapunovMatrix_posDef hC hC_irr hτ hdiag).posSemidef
  let p₀ : ℝ := slot0StatMass C τ τbar
  have hp₀_pos : 0 < p₀ := slot0StatMass_pos hC hC_irr hτ
  have hp₀_le1 : p₀ ≤ 1 := slot0StatMass_le_one hC hC_irr hτ
  let c_aug : ℝ := √((n : ℝ) * ((τbar : ℝ) + 1))
  let r_norm : ℝ := (n : ℝ)⁻¹ * c_aug
  let κ' : ℝ := 2 * c_aug
  let y' : ℝ := max y₀ 1
  have hy'_ge1 : 1 ≤ y' := le_max_right y₀ 1
  have hy'_pos' : 0 < y' := lt_of_lt_of_le zero_lt_one hy'_ge1
  have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := by
    refine le_of_sq_le_sq ?_ hn_pos.le
    rw [Real.sq_sqrt hn_pos.le]; nlinarith
  have hyinf_sum0 : ∑ i : Fin n, |dtacAugYInf C τ τbar (0, i)| ≤ (n : ℝ) * y' := by
    simp only [dtacAugYInf_def, Pi.smul_apply, smul_eq_mul]
    simp_rw [fun i ↦ abs_of_nonneg
      (mul_nonneg hn_pos.le (augStationaryVec_nonneg hC hC_irr hτ (0, i)))]
    rw [← Finset.mul_sum]
    have hle1 : ∑ i : Fin n, augStationaryVec C τ τbar (0, i) ≤ 1 := hp₀_le1
    nlinarith
  let a00 : ℝ := 2 * d * (n : ℝ) * y' * l * y_
  let a01 : ℝ := 2 * d * (n : ℝ) * y' * l
  let a02 : ℝ := 2 * d * √(n : ℝ)
  let a10 : ℝ := l * y_
  let a12 : ℝ := 1
  let a20 : ℝ := 2 * d * l * y_ * κ'
  let b20 : ℝ := 2 * d * l * y_ * ((n : ℝ) * y' * l * y_)
  let b21 : ℝ := 2 * d * l * y_ * ((n : ℝ) * y' * l)
  let b22 : ℝ := 2 * d * l * y_ * √(n : ℝ)
  obtain ⟨α_pert, hα_pert, hpert_G⟩ := perronRoot_lt_one_of_perturbed_threeByThree
    (σ := σ) (μ₀ := p₀ * s) (a00 := a00) (a01 := a01) (a02 := a02)
    (a10 := a10) (a12 := a12) (a20 := a20) (b20 := b20) (b21 := b21) (b22 := b22)
    hσ_mem.1.le hσ_mem.2 (mul_pos hp₀_pos hs)
    (by dsimp only [a00]; positivity) (by dsimp only [a01]; positivity)
    (by dsimp only [a02]; positivity) (by dsimp only [a10]; positivity) zero_le_one
    (by dsimp only [a20, κ', c_aug]; positivity) (by dsimp only [b20]; positivity)
    (by dsimp only [b21]; positivity) (by dsimp only [b22]; positivity)
  let α_max : ℝ := min α_pert (1 / (p₀ * l))
  have hα_max : 0 < α_max := lt_min hα_pert (one_div_pos.mpr (mul_pos hp₀_pos hl))
  let M_x : ℝ := max 1 (max (y' * c_aug) ((y' * c_aug) * ‖zStar‖))
  have hMx_ge1 : 1 ≤ M_x := le_max_left 1 _
  let B0 : ℝ := α_max * (2 * d * (n : ℝ) * y' * l * y_ * T * r_norm) * M_x
  let B1 : ℝ := α_max * (l * y_ * T * r_norm) * M_x
  let B2 : ℝ := (2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
    α_max * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * M_x
  let C_pert : ℝ := max B0 (max B1 B2) + 1
  have hC_pert_pos : 0 < C_pert := by
    have h0 : 0 ≤ B0 := by dsimp only [B0, r_norm, c_aug]; positivity
    linarith [le_max_left B0 (max B1 B2)]
  refine ⟨α_max, hα_max, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := hα.1
  have hα_pert' : α ∈ Set.Ioo (0 : ℝ) α_pert := ⟨hα0, lt_of_lt_of_le hα.2 (min_le_left _ _)⟩
  have hα_l : α < 1 / (p₀ * l) := lt_of_lt_of_le hα.2 (min_le_right _ _)
  obtain ⟨hGnn, hGρ⟩ := hpert_G α hα_pert'
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    !![σ + α * a00, α * a01, α * a02;
       α * a10, 1 - α * (p₀ * s), α * a12;
       a20 + α * b20, α * b21, σ + α * b22]
  have hy_eq : ∀ t, dtacAugY (τbar := τbar) C τ g x₀ α t = dtacAugY (τbar := τbar) C τ g x₀ 0 t :=
    fun t ↦ by rw [dtacAugY_eq_pow_mulVec, dtacAugY_eq_pow_mulVec]
  have hrec : ∀ (k : ℕ) (idx : Fin 3),
      dtacNodeErrorVec C τ τbar g x₀ α zStar (k + 1) idx ≤
        (G *ᵥ dtacNodeErrorVec C τ τbar g x₀ α zStar k) idx +
          C_pert * γ₁ ^ k *
            (dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 +
              dtacNodeErrorVec C τ τbar g x₀ α zStar k 1 + 1) := by
    intro k idx
    let xk := dtacNodeAugX (τbar := τbar) C τ g x₀ α k
    let xk1 := dtacNodeAugX (τbar := τbar) C τ g x₀ α (k + 1)
    let yk := dtacAugY (τbar := τbar) C τ g x₀ α k
    let yk1 := dtacAugY (τbar := τbar) C τ g x₀ α (k + 1)
    let gk := dtacNodeAugG (τbar := τbar) C τ g x₀ α k
    let zk := dtacNodeAugZ (τbar := τbar) C τ g x₀ α k
    let zk1 := dtacNodeAugZ (τbar := τbar) C τ g x₀ α (k + 1)
    let yinf := dtacAugYInf C τ τbar
    let xbar := augSumAvg xk
    let hk := nodeAvgGrad g (projBlock0 zk)
    let wx := xk - fun a ↦ yinf a • xbar
    let wg := gk - fun a ↦ yinf a • hk
    let uk := injBlock0 (τbar := τbar) (projBlock0 gk)
    let t := dtacNodeErrorVec C τ τbar g x₀ α zStar k
    have ht0 : 0 ≤ t 0 := dtacNodeErrorVec_nonneg _ _ _ _ _ _ _ _ 0
    have ht1 : 0 ≤ t 1 := dtacNodeErrorVec_nonneg _ _ _ _ _ _ _ _ 1
    have ht2 : 0 ≤ t 2 := dtacNodeErrorVec_nonneg _ _ _ _ _ _ _ _ 2
    have hy_inf_le : ∀ a, |yinf a| ≤ y' := fun a ↦ ((hy_rates k).2.1 a).trans (le_max_left y₀ 1)
    have hy_inv_k : ∀ i, (yk (0, i))⁻¹ ≤ y_ := fun i ↦ by
      dsimp only [yk]; rw [hy_eq k]; exact (hy_rates k).2.2.1 i
    have hy_inv_k1 : ∀ i, (yk1 (0, i))⁻¹ ≤ y_ := fun i ↦ by
      dsimp only [yk1]; rw [hy_eq (k + 1)]; exact (hy_rates (k + 1)).2.2.1 i
    have hy_err_k : ∀ i, |(yk (0, i))⁻¹ * yinf (0, i) - 1| ≤ y_ * T * γ₁ ^ k := fun i ↦ by
      dsimp only [yk, yinf]; rw [hy_eq k]; exact (hy_rates k).2.2.2.2.1 i
    have hy_diff_k : ∀ i, |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| ≤ 2 * y_ ^ 2 * T * γ₁ ^ k := fun i ↦ by
      dsimp only [yk1, yk]; rw [hy_eq (k + 1), hy_eq k]; exact (hy_rates k).2.2.2.2.2 i
    have hx_bound : augEuclidNorm xk ≤ M_x * (t 0 + t 1 + 1) := by
      have hx0 := augEuclidNorm_dtacNodeAugX_le hC hC_irr hτ hdiag hy_inf_le g x₀ α zStar k
      have hM1 : y' * c_aug ≤ M_x := (le_max_left _ _).trans (le_max_right _ _)
      have hM2 : (y' * c_aug) * ‖zStar‖ ≤ M_x := (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [xk, t, c_aug] at hx0 ⊢; nlinarith
    have hhk_le :
        ‖hk‖ ≤ l * y_ * t 0 + l * t 1 + l * y_ * T * r_norm * γ₁ ^ k * augEuclidNorm xk := by
      let B := l * y_ * t 0 + l * t 1 + l * y_ * T * r_norm * γ₁ ^ k * augEuclidNorm xk
      have hzero : hk = (n : ℝ)⁻¹ • ∑ i : Fin n, (g i (zk (0, i)) - g i zStar) := by
        have havg0 := avgGrad_eq_zero_of_isMinOn hsmooth hmin
        rw [avgGrad_def, globalGrad_def] at havg0; dsimp only at havg0
        calc hk = hk - (n : ℝ)⁻¹ • ∑ i : Fin n, g i zStar := by rw [havg0, sub_zero]
          _ = (n : ℝ)⁻¹ • ∑ i : Fin n, (g i (zk (0, i)) - g i zStar) := by
              dsimp only [hk]; rw [nodeAvgGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]; rfl
      rw [hzero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hsum : ∑ i : Fin n, ‖g i (zk (0, i)) - g i zStar‖ ≤ (n : ℝ) * B := by
        calc ∑ i : Fin n, ‖g i (zk (0, i)) - g i zStar‖
            ≤ ∑ _i : Fin n, B := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have htri : ‖zk (0, i) - zStar‖ ≤ ‖zk (0, i) - xbar‖ + ‖xbar - zStar‖ := by
                simpa using norm_sub_le_norm_sub_add_norm_sub (zk (0, i)) xbar zStar
              have hz := norm_dtacNodeAugZ_sub_augSumAvg_le hC hC_irr hτ hdiag g x₀ α zStar
                hy'_pos.le hT_pos.le hγ₁.1.le k i (hy_inv_k i) (hy_err_k i)
              have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hz le_rfl)) hl.le
              exact ((hsmooth i).lipschitz _ _).trans (hmul.trans_eq (by
                change l * (y_ * t 0 + y_ * T * r_norm * γ₁ ^ k * augEuclidNorm xk + t 1) = B
                dsimp only [B]; ring))
          _ = (n : ℝ) * B := by simp [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
        (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
    have hsum_gk : ∑ i : Fin n, ‖gk (0, i)‖ ≤
        ((n : ℝ) * y' * l * y_) * t 0 + ((n : ℝ) * y' * l) * t 1 + √(n : ℝ) * t 2 +
          ((n : ℝ) * y' * l * y_ * T * r_norm * γ₁ ^ k) * augEuclidNorm xk := by
      have hterm : ∀ i : Fin n, ‖gk (0, i)‖ ≤ ‖wg (0, i)‖ + |yinf (0, i)| * ‖hk‖ := fun i ↦ by
        have heq : gk (0, i) = wg (0, i) + yinf (0, i) • hk := by
          dsimp only [wg]; rw [Pi.sub_apply, sub_add_cancel]
        rw [heq]
        have h1 := norm_add_le (wg (0, i)) (yinf (0, i) • hk)
        rwa [norm_smul, Real.norm_eq_abs] at h1
      have hwg_le : ∑ i : Fin n, ‖wg (0, i)‖ ≤ √(n : ℝ) * t 2 :=
        (node_sum_block0_norm_le wg).trans
          (mul_le_mul_of_nonneg_left (hd_bds wg).1 (Real.sqrt_nonneg _))
      have hhk_term : (∑ i : Fin n, |yinf (0, i)|) * ‖hk‖ ≤
          ((n : ℝ) * y') * (l * y_ * t 0 + l * t 1 +
            l * y_ * T * r_norm * γ₁ ^ k * augEuclidNorm xk) :=
        mul_le_mul hyinf_sum0 hhk_le (norm_nonneg _) (by positivity)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
      linarith
    have havg_succ : augSumAvg xk1 = xbar - α • augSumAvg uk := by
      have haug := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
      have hx : xk1 = augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - α • uk :=
        dtacNodeAugX_succ C τ g x₀ α k
      rw [augSumAvg_def, hx]
      simp only [xbar, Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
        sum_augMulVec_eq haug, smul_sub, smul_comm (n : ℝ)⁻¹ α, augSumAvg_def]
    fin_cases idx
    · have hsplit : xk1 - (fun b ↦ yinf b • augSumAvg xk1) =
          (augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - fun b ↦ yinf b • xbar) -
            α • (uk - fun b ↦ yinf b • augSumAvg uk) := by
        rw [havg_succ, show xk1 = augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - α • uk
          from dtacNodeAugX_succ C τ g x₀ α k]
        ext b c; simp [smul_sub]; ring
      have htri := steinBlockNorm_sub_le hP
        (augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - fun b ↦ yinf b • xbar)
        (α • (uk - fun b ↦ yinf b • augSumAvg uk))
      rw [steinBlockNorm_smul, abs_of_nonneg hα0.le] at htri
      have hstep : steinBlockNorm (augLyapunovMatrix C τ τbar)
            (augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - fun b ↦ yinf b • xbar) ≤
            σ * t 0 := by
        have h := hσ_contr hn_pos.ne' xk
        dsimp only at h
        rw [← dtacAugYInf_def, ← augSumAvg_def] at h
        exact h
      have huk_norm : steinBlockNorm (augLyapunovMatrix C τ τbar)
            (uk - fun b ↦ yinf b • augSumAvg uk) ≤ 2 * d * ∑ i : Fin n, ‖gk (0, i)‖ := by
        have h1 := (hd_bds (uk - fun b ↦ yinf b • augSumAvg uk)).2
        have h2 := node_euclid_injBlock0_centered_le hC hC_irr hτ (projBlock0 gk)
        dsimp only [uk, yinf] at h1 ⊢
        have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ d)
        simp_rw [projBlock0_apply] at hmul
        linarith
      have hG0 : (G *ᵥ t) 0 = (σ + α * a00) * t 0 + (α * a01) * t 1 + (α * a02) * t 2 := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hpert0 : α * (2 * d * ((n : ℝ) * y' * l * y_ * T * r_norm * γ₁ ^ k) *
            augEuclidNorm xk) ≤ C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by
        have hB0_le : B0 ≤ C_pert :=
          (le_max_left B0 (max B1 B2)).trans (le_add_of_nonneg_right zero_le_one)
        have hc : 0 ≤ 2 * d * (n : ℝ) * y' * l * y_ * T * r_norm := by
          dsimp only [r_norm, c_aug]; positivity
        have h1 : α * (2 * d * (n : ℝ) * y' * l * y_ * T * r_norm) * M_x ≤ C_pert :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα.2.le hc)
            (by linarith)).trans hB0_le
        calc α * (2 * d * ((n : ℝ) * y' * l * y_ * T * r_norm * γ₁ ^ k) * augEuclidNorm xk)
            = (α * (2 * d * (n : ℝ) * y' * l * y_ * T * r_norm)) * γ₁ ^ k * augEuclidNorm xk := by
              ring
          _ ≤ (α * (2 * d * (n : ℝ) * y' * l * y_ * T * r_norm)) * γ₁ ^ k *
                (M_x * (t 0 + t 1 + 1)) :=
              mul_le_mul_of_nonneg_left hx_bound (by have := hγ₁.1.le; positivity)
          _ = (α * (2 * d * (n : ℝ) * y' * l * y_ * T * r_norm) * M_x) *
                (γ₁ ^ k * (t 0 + t 1 + 1)) := by ring
          _ ≤ C_pert * (γ₁ ^ k * (t 0 + t 1 + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by have := hγ₁.1.le; positivity)
          _ = C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by ring
      change steinBlockNorm (augLyapunovMatrix C τ τbar) (xk1 - fun b ↦ yinf b • augSumAvg xk1) ≤
        (G *ᵥ t) 0 + C_pert * γ₁ ^ k * (t 0 + t 1 + 1)
      rw [hsplit, hG0]
      have hα_uk := mul_le_mul_of_nonneg_left
        (huk_norm.trans (mul_le_mul_of_nonneg_left hsum_gk (by linarith : (0 : ℝ) ≤ 2 * d))) hα0.le
      dsimp only [a00, a01, a02]
      linarith
    · let δg : EuclideanSpace ℝ (Fin m) := (n : ℝ)⁻¹ • ∑ i : Fin n, wg (0, i)
      have havg_uk : augSumAvg uk = p₀ • hk + δg := by
        rw [augSumAvg_def, sum_injBlock0]
        have hsum_eq : ∑ i : Fin n, projBlock0 gk i =
            ((n : ℝ) * p₀) • hk + ∑ i : Fin n, wg (0, i) := by
          have hpt : ∀ i : Fin n, projBlock0 gk i = yinf (0, i) • hk + wg (0, i) := fun i ↦ by
            dsimp only [wg]; rw [projBlock0_apply, Pi.sub_apply, add_sub_cancel]
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_smul]
          congr 2
          simp only [yinf, dtacAugYInf_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, p₀,
            slot0StatMass]
        rw [hsum_eq, smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hδg_le : ‖δg‖ ≤ t 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        have h1 : ‖∑ i : Fin n, wg (0, i)‖ ≤ (n : ℝ) * t 2 :=
          (norm_sum_le _ _).trans ((node_sum_block0_norm_le wg).trans
            (mul_le_mul hsqrt_le_n (hd_bds wg).1 (augEuclidNorm_nonneg _) hn_pos.le))
        exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
      have hsplit1 : augSumAvg xk1 - zStar =
          ((xbar - α • (p₀ • avgGrad g xbar)) - zStar) -
            α • (p₀ • (hk - avgGrad g xbar)) - α • δg := by
        rw [havg_succ, havg_uk, smul_add, smul_sub, smul_sub]; abel
      have hgd : ‖(xbar - α • (p₀ • avgGrad g xbar)) - zStar‖ ≤ (1 - α * (p₀ * s)) * t 1 := by
        have h1 := norm_gradStep_sub_minimizer_smul_avgGrad hs hsl hp₀_pos hα0.le hconv hsmooth
          hmin xbar
        have hα_mul : α * (p₀ * l) < 1 := (lt_div_iff₀ (mul_pos hp₀_pos hl)).1 hα_l
        have hle : α ≤ 2 / (p₀ * s + p₀ * l) :=
          (le_div_iff₀ (by positivity)).2
            (by nlinarith [mul_le_mul_of_nonneg_left hsl (mul_nonneg hα0.le hp₀_pos.le)])
        have hm := max_abs_one_sub_mul_eq (m := p₀ * s) (M := p₀ * l) (mul_pos hp₀_pos hs)
          (mul_le_mul_of_nonneg_left hsl hp₀_pos.le) hα0.le
        rw [ite_eq_left_iff.mpr (fun hneg ↦ False.elim (hneg hle))] at hm
        have hmax : max |1 - α * p₀ * l| |1 - α * p₀ * s| = 1 - α * (p₀ * s) := by
          simpa [mul_assoc] using hm
        rw [hmax] at h1; exact h1
      let B := y_ * t 0 + y_ * T * r_norm * γ₁ ^ k * augEuclidNorm xk
      have hlip_avg : ‖hk - avgGrad g xbar‖ ≤ l * B := by
        have hdiff :
            hk - avgGrad g xbar = (n : ℝ)⁻¹ • ∑ i : Fin n, (g i (zk (0, i)) - g i xbar) := by
          dsimp only [hk]; rw [nodeAvgGrad_def, avgGrad_def, globalGrad_def, ← smul_sub,
            ← Finset.sum_sub_distrib]; rfl
        rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        have hsum : ∑ i : Fin n, ‖g i (zk (0, i)) - g i xbar‖ ≤ (n : ℝ) * (l * B) := by
          calc ∑ i : Fin n, ‖g i (zk (0, i)) - g i xbar‖
              ≤ ∑ i : Fin n, l * ‖zk (0, i) - xbar‖ :=
                Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz (zk (0, i)) xbar
            _ ≤ ∑ _i : Fin n, l * B := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (norm_dtacNodeAugZ_sub_augSumAvg_le hC hC_irr hτ hdiag g x₀ α zStar hy'_pos.le
                  hT_pos.le hγ₁.1.le k i (hy_inv_k i) (hy_err_k i)) hl.le
            _ = (n : ℝ) * (l * B) := by simp [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
          (inv_nonneg.mpr hn_pos.le)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])
      have hG1 : (G *ᵥ t) 1 = (α * a10) * t 0 + (1 - α * (p₀ * s)) * t 1 + (α * a12) * t 2 := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hpert1 : (α * l * y_ * T * r_norm * γ₁ ^ k) * augEuclidNorm xk ≤
          C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by
        have hB1_le : B1 ≤ C_pert :=
          ((le_max_left B1 B2).trans (le_max_right B0 _)).trans (le_add_of_nonneg_right zero_le_one)
        have hc : 0 ≤ l * y_ * T * r_norm := by dsimp only [r_norm, c_aug]; positivity
        have h1 : α * (l * y_ * T * r_norm) * M_x ≤ C_pert :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα.2.le hc)
            (by linarith)).trans hB1_le
        calc (α * l * y_ * T * r_norm * γ₁ ^ k) * augEuclidNorm xk
            = (α * (l * y_ * T * r_norm)) * γ₁ ^ k * augEuclidNorm xk := by ring
          _ ≤ (α * (l * y_ * T * r_norm)) * γ₁ ^ k * (M_x * (t 0 + t 1 + 1)) :=
              mul_le_mul_of_nonneg_left hx_bound (by have := hγ₁.1.le; positivity)
          _ = (α * (l * y_ * T * r_norm) * M_x) * (γ₁ ^ k * (t 0 + t 1 + 1)) := by ring
          _ ≤ C_pert * (γ₁ ^ k * (t 0 + t 1 + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by have := hγ₁.1.le; positivity)
          _ = C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by ring
      change ‖augSumAvg xk1 - zStar‖ ≤ (G *ᵥ t) 1 + C_pert * γ₁ ^ k * (t 0 + t 1 + 1)
      rw [hsplit1, hG1]
      have htri1 := (norm_sub_le (((xbar - α • (p₀ • avgGrad g xbar)) - zStar) -
          α • (p₀ • (hk - avgGrad g xbar))) (α • δg)).trans
        (add_le_add (norm_sub_le ((xbar - α • (p₀ • avgGrad g xbar)) - zStar)
          (α • (p₀ • (hk - avgGrad g xbar)))) le_rfl)
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hα0.le,
        Real.norm_of_nonneg hp₀_pos.le] at htri1
      have hp0_lip : α * (p₀ * ‖hk - avgGrad g xbar‖) ≤ α * (l * B) := by
        have h1 := mul_le_mul_of_nonneg_left hlip_avg hp₀_pos.le
        have hB_nn : 0 ≤ B := by
          dsimp only [B, r_norm, c_aug]
          have := hγ₁.1.le
          have := augEuclidNorm_nonneg xk
          positivity
        have h2 : p₀ * (l * B) ≤ l * B :=
          mul_le_of_le_one_left (mul_nonneg hl.le hB_nn) hp₀_le1
        exact mul_le_mul_of_nonneg_left (h1.trans h2) hα0.le
      have hα_δg := mul_le_mul_of_nonneg_left hδg_le hα0.le
      dsimp only [a10, a12, B] at htri1 hp0_lip hpert1 ⊢
      linarith
    · let dg : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m) :=
        injBlock0 (τbar := τbar) fun i ↦ g i (zk1 (0, i)) - g i (zk (0, i))
      have havg_dg : augSumAvg dg = nodeAvgGrad g (projBlock0 zk1) - hk := by
        dsimp only [hk]; rw [augSumAvg_def, sum_injBlock0, nodeAvgGrad_def, nodeAvgGrad_def,
          ← smul_sub, ← Finset.sum_sub_distrib]; rfl
      have hsplit2 : dtacNodeAugG (τbar := τbar) C τ g x₀ α (k + 1) -
          (fun b ↦ yinf b • nodeAvgGrad g (projBlock0 zk1)) =
          (augMulVec (augConsensusMatrix (τbar := τbar) C τ) gk - fun b ↦ yinf b • augSumAvg gk) +
            (dg - fun b ↦ yinf b • augSumAvg dg) := by
        rw [dtacNodeAugG_succ, augSumAvg_dtacNodeAugG_eq hC hτ, havg_dg]
        ext b c; simp [gk, hk, dg, zk1, zk, smul_sub]; ring
      have hdg_euclid : augEuclidNorm (dg - fun b ↦ yinf b • augSumAvg dg) ≤
          2 * l * ∑ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ := by
        have h1 := node_euclid_injBlock0_centered_le hC hC_irr hτ
          (fun i ↦ g i (zk1 (0, i)) - g i (zk (0, i)))
        have h2 : ∑ i : Fin n, ‖g i (zk1 (0, i)) - g i (zk (0, i))‖ ≤
            l * ∑ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz _ _
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))
      have hfix : augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1)
          (fun a ↦ yinf a • xbar) = 0 := by
        rw [augMulVec_const_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
          dtacAugYInf_mulVec_eq hC hC_irr hτ, sub_self]
        ext a c; simp
      have hxk_diff : xk1 - xk =
          augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) wx - α • uk := by
        have h1 : augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) wx =
            augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - xk := by
          dsimp only [wx]
          rw [augMulVec_sub, hfix, sub_zero, augMulVec_sub_matrix, augMulVec_one]
        rw [show xk1 = augMulVec (augConsensusMatrix (τbar := τbar) C τ) xk - α • uk
          from dtacNodeAugX_succ C τ g x₀ α k, h1]
        ext a c; simp; ring
      have hsum_xk : ∑ i : Fin n, ‖xk1 (0, i) - xk (0, i)‖ ≤
          κ' * t 0 + α * ∑ i : Fin n, ‖gk (0, i)‖ := by
        have htri : ∀ i : Fin n, ‖xk1 (0, i) - xk (0, i)‖ ≤
            ‖augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) wx (0, i)‖ +
              α * ‖gk (0, i)‖ := fun i ↦ by
          change ‖(xk1 - xk) (0, i)‖ ≤ _
          rw [congrFun hxk_diff (0, i)]
          have h1 := norm_sub_le
            (augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) wx (0, i)) ((α • uk) (0, i))
          simpa [uk, norm_smul, Real.norm_of_nonneg hα0.le] using h1
        have h1 : ∑ i : Fin n, ‖augMulVec (augConsensusMatrix (τbar := τbar) C τ - 1) wx (0, i)‖ ≤
            κ' * t 0 :=
          (node_sum_block0_augMulVec_sub_one_le hC τ wx).trans
            (mul_le_mul_of_nonneg_left (hd_bds wx).1 (by positivity))
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ htri i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        linarith
      have hz_step : ∑ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ ≤
          y_ * (κ' * t 0 + α * ∑ i : Fin n, ‖gk (0, i)‖) +
            (2 * y_ ^ 2 * T * √(n : ℝ) * γ₁ ^ k) * augEuclidNorm xk := by
        have hterm : ∀ i : Fin n, ‖zk1 (0, i) - zk (0, i)‖ ≤
            y_ * ‖xk1 (0, i) - xk (0, i)‖ + |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| * ‖xk (0, i)‖ := by
          intro i
          have hid : zk1 (0, i) - zk (0, i) = (yk1 (0, i))⁻¹ • (xk1 (0, i) - xk (0, i)) +
              ((yk1 (0, i))⁻¹ - (yk (0, i))⁻¹) • xk (0, i) := by
            dsimp only [zk1, zk]
            rw [dtacNodeAugZ_apply, dtacNodeAugZ_apply, dtacNodeAugY_eq_dtacAugY,
              dtacNodeAugY_eq_dtacAugY]
            dsimp only [xk1, xk, yk1, yk]; rw [smul_sub, sub_smul]; abel
          have hyk1_nn : 0 ≤ (yk1 (0, i))⁻¹ :=
            inv_nonneg.mpr (dtacAugY_nonneg hC τ g x₀ α (k + 1) (0, i))
          rw [hid]
          have hadd := norm_add_le ((yk1 (0, i))⁻¹ • (xk1 (0, i) - xk (0, i)))
            (((yk1 (0, i))⁻¹ - (yk (0, i))⁻¹) • xk (0, i))
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hyk1_nn, Real.norm_eq_abs] at hadd
          exact hadd.trans
            (add_le_add (mul_le_mul_of_nonneg_right (hy_inv_k1 i) (norm_nonneg _)) le_rfl)
        have hsum_y : ∑ i : Fin n, |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| * ‖xk (0, i)‖ ≤
            (2 * y_ ^ 2 * T * √(n : ℝ) * γ₁ ^ k) * augEuclidNorm xk := by
          have h1 : ∑ i : Fin n, |(yk1 (0, i))⁻¹ - (yk (0, i))⁻¹| * ‖xk (0, i)‖ ≤
              (2 * y_ ^ 2 * T * γ₁ ^ k) * ∑ i : Fin n, ‖xk (0, i)‖ := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hy_diff_k i) (norm_nonneg _)
          have h2 := node_sum_block0_norm_le xk
          have hc : 0 ≤ 2 * y_ ^ 2 * T * γ₁ ^ k := by have := hγ₁.1.le; positivity
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 hc).trans_eq (by ring))
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
        linarith [mul_le_mul_of_nonneg_left hsum_xk hy'_pos.le]
      have hdg_stein : steinBlockNorm (augLyapunovMatrix C τ τbar)
            (dg - fun b ↦ yinf b • augSumAvg dg) ≤
          (a20 + α * b20) * t 0 + (α * b21) * t 1 + (α * b22) * t 2 +
            ((2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
              α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * γ₁ ^ k) *
              augEuclidNorm xk := by
        have h1 := (hd_bds (dg - fun b ↦ yinf b • augSumAvg dg)).2.trans
          (mul_le_mul_of_nonneg_left (hdg_euclid.trans (mul_le_mul_of_nonneg_left hz_step
            (by positivity))) (by linarith))
        have h2 := mul_le_mul_of_nonneg_left hsum_gk (by positivity : 0 ≤ 2 * d * l * y_ * α)
        have h1' : steinBlockNorm (augLyapunovMatrix C τ τbar)
              (dg - fun b ↦ yinf b • augSumAvg dg) ≤
            (2 * d * l * y_ * κ') * t 0 + (2 * d * l * y_ * α) * (∑ i : Fin n, ‖gk (0, i)‖) +
              (2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ))) * γ₁ ^ k * augEuclidNorm xk :=
          h1.trans_eq (by ring)
        dsimp only [a20, b20, b21, b22]
        have hcomb : (2 * d * l * y_ * κ') * t 0 +
              (2 * d * l * y_ * α) * ((n : ℝ) * y' * l * y_ * t 0 + (n : ℝ) * y' * l * t 1 +
                √(n : ℝ) * t 2 + (n : ℝ) * y' * l * y_ * T * r_norm * γ₁ ^ k * augEuclidNorm xk) +
              (2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ))) * γ₁ ^ k * augEuclidNorm xk =
            (2 * d * l * y_ * κ' + α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_))) * t 0 +
              α * (2 * d * l * y_ * ((n : ℝ) * y' * l)) * t 1 +
              α * (2 * d * l * y_ * √(n : ℝ)) * t 2 +
              ((2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
                α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * γ₁ ^ k) *
                augEuclidNorm xk := by ring
        linarith
      have hpert2 : ((2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
            α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * γ₁ ^ k) *
            augEuclidNorm xk ≤ C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by
        have hB2_le : B2 ≤ C_pert :=
          ((le_max_right B1 B2).trans (le_max_right B0 _)).trans
            (le_add_of_nonneg_right zero_le_one)
        have hc1 : 0 ≤ 2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm) := by
          dsimp only [r_norm, c_aug]; positivity
        have h1 : (2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
              α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * M_x ≤ C_pert := by
          refine (mul_le_mul_of_nonneg_right ?_ (by linarith)).trans hB2_le
          linarith [mul_le_mul_of_nonneg_right hα.2.le hc1]
        calc ((2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
              α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * γ₁ ^ k) *
              augEuclidNorm xk
            ≤ ((2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
                α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * γ₁ ^ k) *
                (M_x * (t 0 + t 1 + 1)) :=
              mul_le_mul_of_nonneg_left hx_bound (by have := hγ₁.1.le; positivity)
          _ = ((2 * d * l * (2 * y_ ^ 2 * T * √(n : ℝ)) +
                α * (2 * d * l * y_ * ((n : ℝ) * y' * l * y_ * T * r_norm))) * M_x) *
                (γ₁ ^ k * (t 0 + t 1 + 1)) := by ring
          _ ≤ C_pert * (γ₁ ^ k * (t 0 + t 1 + 1)) :=
              mul_le_mul_of_nonneg_right h1 (by have := hγ₁.1.le; positivity)
          _ = C_pert * γ₁ ^ k * (t 0 + t 1 + 1) := by ring
      have hG2 : (G *ᵥ t) 2 =
          (a20 + α * b20) * t 0 + (α * b21) * t 1 + (σ + α * b22) * t 2 := by
        simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hstep : steinBlockNorm (augLyapunovMatrix C τ τbar)
            (augMulVec (augConsensusMatrix (τbar := τbar) C τ) gk - fun b ↦ yinf b • augSumAvg gk) ≤
            σ * t 2 := by
        have h := hσ_contr hn_pos.ne' gk
        dsimp only at h
        rw [← dtacAugYInf_def, ← augSumAvg_def] at h
        simpa [t, dtacNodeErrorVec, augSumAvg_dtacNodeAugG_eq hC hτ, gk, yinf] using h
      have htri := steinBlockNorm_add_le hP
        (augMulVec (augConsensusMatrix (τbar := τbar) C τ) gk - fun b ↦ yinf b • augSumAvg gk)
        (dg - fun b ↦ yinf b • augSumAvg dg)
      change steinBlockNorm (augLyapunovMatrix C τ τbar)
          (dtacNodeAugG (τbar := τbar) C τ g x₀ α (k + 1) -
            fun b ↦ yinf b • nodeAvgGrad g (projBlock0 zk1)) ≤
        (G *ᵥ t) 2 + C_pert * γ₁ ^ k * (t 0 + t 1 + 1)
      rw [hsplit2, hG2]
      linarith
  obtain ⟨M_err, hM_err_pos, ρ_err, hρ_err, herr_decay⟩ :=
    exists_linear_decay_of_perturbed_gain_rec (dtacNodeErrorVec C τ τbar g x₀ α zStar)
      (dtacNodeErrorVec_nonneg C τ τbar g x₀ α zStar) G hGnn hGρ hγ₁ hC_pert_pos hrec
  let B_x : ℝ := M_err + (y₀ * c_aug) * M_err + (y₀ * c_aug) * ‖zStar‖
  have hx_unif : ∀ k : ℕ, augEuclidNorm (dtacNodeAugX (τbar := τbar) C τ g x₀ α k) ≤ B_x := by
    intro k
    have hx0 := augEuclidNorm_dtacNodeAugX_le hC hC_irr hτ hdiag
      (fun a ↦ (hy_rates k).2.1 a) g x₀ α zStar k
    have he0 : dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 ≤ M_err :=
      (herr_decay k 0).trans (mul_le_of_le_one_right hM_err_pos.le
        (pow_le_one₀ hρ_err.1.le hρ_err.2.le))
    have he1 : dtacNodeErrorVec C τ τbar g x₀ α zStar k 1 ≤ M_err :=
      (herr_decay k 1).trans (mul_le_of_le_one_right hM_err_pos.le
        (pow_le_one₀ hρ_err.1.le hρ_err.2.le))
    have hmul : (y₀ * c_aug) * dtacNodeErrorVec C τ τbar g x₀ α zStar k 1 ≤ (y₀ * c_aug) * M_err :=
      mul_le_mul_of_nonneg_left he1 (by dsimp only [c_aug]; positivity)
    dsimp only [B_x, c_aug] at hmul ⊢; linarith
  let ρ_star : ℝ := max ρ_err γ₁
  have hρ_star_mem : ρ_star ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ_err.1 (le_max_left _ _), max_lt hρ_err.2 hγ₁.2⟩
  let M : ℝ := y_ * M_err + y_ * T * r_norm * B_x + M_err
  have hM_pos : 0 < M := by
    have : 0 ≤ B_x := by dsimp only [B_x, c_aug]; positivity
    have : 0 ≤ y_ * T * r_norm * B_x := by dsimp only [r_norm, c_aug]; positivity
    have : 0 < y_ * M_err := mul_pos hy'_pos hM_err_pos
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, ρ_star, hρ_star_mem, fun k i ↦ ?_⟩
  have hpow_err : ρ_err ^ k ≤ ρ_star ^ k := pow_le_pow_left₀ hρ_err.1.le (le_max_left _ _) k
  have hpow_y : γ₁ ^ k ≤ ρ_star ^ k := pow_le_pow_left₀ hγ₁.1.le (le_max_right _ _) k
  have he0_k : dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 ≤ M_err * ρ_star ^ k :=
    (herr_decay k 0).trans (mul_le_mul_of_nonneg_left hpow_err hM_err_pos.le)
  have he1_k : dtacNodeErrorVec C τ τbar g x₀ α zStar k 1 ≤ M_err * ρ_star ^ k :=
    (herr_decay k 1).trans (mul_le_mul_of_nonneg_left hpow_err hM_err_pos.le)
  have hy_inv_k : (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_ := by
    rw [hy_eq k]; exact (hy_rates k).2.2.1 i
  have hy_err_k : |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k := by
    rw [hy_eq k]; exact (hy_rates k).2.2.2.2.1 i
  have hz_avg := norm_dtacNodeAugZ_sub_augSumAvg_le hC hC_irr hτ hdiag g x₀ α zStar
    hy'_pos.le hT_pos.le hγ₁.1.le k i hy_inv_k hy_err_k
  have hz_star : ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ≤ M * ρ_star ^ k := by
    have htri : ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ≤
        ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) -
          augSumAvg (dtacNodeAugX (τbar := τbar) C τ g x₀ α k)‖ +
        dtacNodeErrorVec C τ τbar g x₀ α zStar k 1 := by
      simpa [dtacNodeErrorVec] using norm_sub_le_norm_sub_add_norm_sub
        (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i))
        (augSumAvg (dtacNodeAugX (τbar := τbar) C τ g x₀ α k)) zStar
    have hterm1 : y_ * dtacNodeErrorVec C τ τbar g x₀ α zStar k 0 ≤ (y_ * M_err) * ρ_star ^ k :=
      (mul_le_mul_of_nonneg_left he0_k hy'_pos.le).trans_eq (by ring)
    have hterm2 : y_ * T * r_norm * γ₁ ^ k *
        augEuclidNorm (dtacNodeAugX (τbar := τbar) C τ g x₀ α k) ≤
        (y_ * T * r_norm * B_x) * ρ_star ^ k := by
      have hc_nn : 0 ≤ y_ * T * r_norm := by dsimp only [r_norm, c_aug]; positivity
      calc y_ * T * r_norm * γ₁ ^ k * augEuclidNorm (dtacNodeAugX (τbar := τbar) C τ g x₀ α k)
          ≤ y_ * T * r_norm * ρ_star ^ k * B_x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_y hc_nn) (hx_unif k)
              (augEuclidNorm_nonneg _) (mul_nonneg hc_nn (pow_nonneg hρ_star_mem.1.le k))
        _ = (y_ * T * r_norm * B_x) * ρ_star ^ k := by ring
    dsimp only [M, r_norm, c_aug] at hterm2 ⊢; linarith
  refine ⟨hz_star, ?_⟩
  have hquad := (hasLipschitzGrad_globalObj hsmooth).sub_le_half_mul_norm_sub_sq_of_isMin hmin
    (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i))
  have hsq : ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ^ 2 ≤
      M ^ 2 * ρ_star ^ (2 * k) := by
    calc ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ^ 2
        ≤ (M * ρ_star ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_star 2
      _ = M ^ 2 * (ρ_star ^ k) ^ 2 := mul_pow M (ρ_star ^ k) 2
      _ = M ^ 2 * ρ_star ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hnl_nn : 0 ≤ (n : ℝ) * l / 2 := by positivity
  calc globalObj f (dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i)) - globalObj f zStar
      ≤ ((n : ℝ) * l / 2) * ‖dtacNodeAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ^ 2 := hquad
    _ ≤ ((n : ℝ) * l / 2) * (M ^ 2 * ρ_star ^ (2 * k)) := mul_le_mul_of_nonneg_left hsq hnl_nn
    _ = ((n : ℝ) * l / 2) * M ^ 2 * ρ_star ^ (2 * k) := by ring

/-- **Concrete two-agent heterogeneous-delay instantiation of literal nodewise Algorithm 1:**
on `n = 2`, `τbar = 1`, `m = 1`, asymmetric irreducible column-stochastic matrix
`C = [[1/2, 1/3], [1/2, 2/3]]`, delays `τ i j = if i = j then 0 else 1`, and strongly convex
quadratic local costs `f₀(z) = ‖z‖²`, `f₁(z) = ‖z - 2‖²`, literal Algorithm 1 converges linearly
to `zStar = 1` for every initial profile `x₀`. -/
theorem exists_nontrivial_dtacNodeAddOpt_linear_convergence
    (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : ℝ) / 2 else 1 / 3)
        else (if j = 0 then 1 / 2 else 2 / 3)
    let τ : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
    let target : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then 0 else WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ ‖z - target i‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i z ↦ (2 : ℝ) • (z - target i)
    let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    ∃ α > 0, ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (i : Fin 2),
        ‖dtacNodeAugZ (τbar := 1) C τ g x₀ α k (0, i) - zStar‖ ≤ M * ρ ^ k ∧
        globalObj f (dtacNodeAugZ (τbar := 1) C τ g x₀ α k (0, i)) - globalObj f zStar ≤
          2 * M ^ 2 * ρ ^ (2 * k) := by
  intro C τ target f g zStar
  have hC : C ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [C]; norm_num
    · fin_cases j <;> simp [C, Fin.sum_univ_two]; norm_num
  have hC_irr : C.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hC.1]
    intro i j; refine ⟨1, zero_lt_one, ?_⟩; rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [C]
  have hτ : ∀ i j : Fin 2, τ i j ≤ 1 := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [τ]
  have hself : ∀ i : Fin 2, 0 < delayBlock C τ 0 i i := fun i ↦ by
    fin_cases i <;> simp [delayBlock_apply, C, τ]
  have hconv : ∀ i : Fin 2, StrongConvexOn Set.univ (2 : ℝ) (f i) := fun i ↦ by
    rw [strongConvexOn_iff_convex]
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ f i z - 2 / 2 * ‖z‖ ^ 2) =
        fun z ↦ (-2 : ℝ) * ⟪target i, z⟫_ℝ + ‖target i‖ ^ 2 := by
      ext z; dsimp only [f]; rw [norm_sub_sq_real, real_inner_comm z (target i)]; ring
    rw [heq]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, inner_smul_right]; nlinarith [sq_nonneg ‖target i‖]
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 : ℝ) (f i) (g i) := fun i ↦ by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun z ↦ ?_, fun x y ↦ ?_⟩
    · refine (((hasStrictFDerivAt_norm_sq (z - target i)).hasFDerivAt).comp z
        ((hasFDerivAt_id z).sub_const (target i))).congr_fderiv ?_
      ext v; simp [g, nsmul_eq_mul, smul_eq_mul]
    · have hsub : g i x - g i y = (2 : ℝ) • (x - y) := by
        dsimp only [g]; rw [← smul_sub]; congr 1; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hmin : IsMinOn (globalObj f) Set.univ zStar := by
    intro z _
    have ht0 : target 0 = 0 := rfl
    have ht1 : target 1 = (2 : ℝ) • zStar := by ext j; simp [target, zStar]
    have hval_star : globalObj f zStar = 2 * ‖zStar‖ ^ 2 := by
      rw [globalObj_apply, Fin.sum_univ_two]; dsimp only [f]
      rw [ht0, ht1, sub_zero, show zStar - (2 : ℝ) • zStar = -zStar by module, norm_neg]; ring
    have hval_z : globalObj f z = 2 * ‖z - zStar‖ ^ 2 + 2 * ‖zStar‖ ^ 2 := by
      rw [globalObj_apply, Fin.sum_univ_two]; dsimp only [f]
      rw [ht0, ht1, sub_zero, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
    change globalObj f zStar ≤ globalObj f z; rw [hval_star, hval_z]
    linarith [sq_nonneg ‖z - zStar‖]
  obtain ⟨α_max, hα_max, hconv_main⟩ :=
    dtacNodeAddOpt_linear_convergence (τbar := 1) hC hC_irr hτ hself (by norm_num) le_rfl
      hconv hsmooth x₀ hmin
  obtain ⟨M, hM, ρ_star, hρ_star, hbound⟩ :=
    hconv_main (α_max / 2) ⟨half_pos hα_max, half_lt_self hα_max⟩
  refine ⟨α_max / 2, half_pos hα_max, M, hM, ρ_star, hρ_star, fun k i ↦ ?_⟩
  obtain ⟨hz, hf⟩ := hbound k i
  refine ⟨hz, ?_⟩
  convert hf using 1; norm_num

end NodewiseConvergenceProof

end

end

end Papers.arxiv_2510_02889
