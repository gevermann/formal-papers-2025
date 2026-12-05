module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.GaussianFilter
public import Papers.arxiv_2512_10247.Implementation
public import Papers.arxiv_2512_10247.QPECircuit
public import Papers.arxiv_2512_10247.Qubitization
public import Papers.arxiv_2512_10247.QueryCircuit
public import Papers.arxiv_2512_10247.SignDetection
public import Papers.arxiv_2512_10247.SymmetricQPE

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Catalytic Ground State Tomography — Algorithm 1 (`arXiv:2512.10247`)

This module formalizes Algorithm 1 (`alg:main`, *Catalytic ground state tomography*) of
Chi-Fang Chen and Robbie King, *"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`).

The protocol constructs a 3-stage explicit `CatalyticStep` query circuit on a single copy of the
`Δ`-gapped ground state `|ψ₀⟩`:
1. **Coarse sign detection** (`step1CoreCircuit`): runs `K₁`-fold symmetric QPE at precision
   `M₁ = 13` (`N₁ = 27`), XORs the majority sign vote into a sign qubit `S`, and uncomputes the
   coarse register `C`, splitting `|a₀⟩ ⊗ |ψ₀⟩ = (w₊ + w₋)/√2` into `|false⟩ ⊗ w₊` and
   `|true⟩ ⊗ w₋`.
2. **Sign-conditioned fine QPE** (`step2Circuit`): runs `K₂`-fold symmetric QPE at precision `M₂`
   on the sign-conditioned walk `|false⟩⟨false| ⊗ W + |true⟩⟨true| ⊗ Wᴴ`, for which BOTH branches
   share the SAME eigenphase `+θ = arccos(⟨ψ₀|A|ψ₀⟩ / 2) ∈ [π/3, 2π/3]`, cleanly factoring the
   output register `Y` out as `(sqpeState M₂ θ)^{⊗ K₂}`.
3. **Coarse sign uncomputation** (`adjCircuit` of stage 1): restores `S` and `C` and recombines
   `(w₊ + w₋)/√2 = |a₀⟩ ⊗ |ψ₀⟩`.

## Main definitions

* `catalyticCircuit`: the complete 3-stage query circuit for Algorithms 1 and 2.
* `finePhaseEstimator`: classical median-of-cosines postprocessing
  `y ↦ median_r (2 cos(2π y_r / N₂))`.
* `catalyticCallsConst`, `catalyticTimeConst`: explicit universal complexity constants.

## Main results

* `catalytic_tomography_from_lcu`: reusable core theorem converting any LCU walk accuracy bound
  (for an arbitrary Hamiltonian `H_run`, reused verbatim by Algorithm 2 in `LocalTomography.lean`)
  into simultaneous `≤ δ` trace-distance disturbance, `≥ 1 - δ` confidence `ε`-accuracy, and
  explicit call-count and evolution-time bounds.
* `gaussian_lcu_ground_approx`: Gaussian filter parameter choice yielding an `η_g`-accurate LCU
  walk on a `Δ`-gapped ground state in time `≤ 5 log(2 / η_g) / Δ`.
* `catalytic_ground_state_tomography`: **Algorithm 1 (`alg:main`)**, establishing
  `O(log(1/δ) / ε)` block-encoding calls, `O(log(1/δ)(log(1/δ) + log(1/ε)) / (Δ ε))`
  controlled Heisenberg evolution time, `≤ δ` trace distance, and `(ε, 1 - δ)` accuracy.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Matrix

section CatalyticCircuitAndCore

/-- Sign-conditioned walk circuit on `Bool × α_w`: applies `W` when `S = false` and `Wᴴ` when
`S = true`. -/
def signWalkCircuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (cW : List (CatalyticStep β α_w ι)) :
    List (CatalyticStep β (Bool × α_w) ι) :=
  ctrlLiftCircuit (fun s : Bool ↦ !s) cW ++ ctrlLiftCircuit (fun s : Bool ↦ s) (adjCircuit cW)

/-- Call count of `signWalkCircuit cW` is `2 * circuitBlockEncodingCalls cW`. -/
theorem circuitBlockEncodingCalls_signWalkCircuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (cW : List (CatalyticStep β α_w ι)) :
    circuitBlockEncodingCalls (signWalkCircuit cW) = 2 * circuitBlockEncodingCalls cW := by
  simp only [signWalkCircuit, circuitBlockEncodingCalls_append,
    circuitBlockEncodingCalls_ctrlLiftCircuit, circuitBlockEncodingCalls_adjCircuit]
  ring

/-- Evolution time of `signWalkCircuit cW` is at most `2 * circuitEvolutionTime cW`. -/
theorem circuitEvolutionTime_signWalkCircuit_le {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (cW : List (CatalyticStep β α_w ι)) :
    circuitEvolutionTime (signWalkCircuit cW) ≤ 2 * circuitEvolutionTime cW := by
  simp only [signWalkCircuit, circuitEvolutionTime_append]
  have h1 := circuitEvolutionTime_ctrlLiftCircuit_le (fun s : Bool ↦ !s) cW
  have h2 := (circuitEvolutionTime_ctrlLiftCircuit_le (fun s : Bool ↦ s) (adjCircuit cW)).trans_eq
    (circuitEvolutionTime_adjCircuit cW)
  linarith

/-- On `|false⟩ ⊗ w_+` and `|true⟩ ⊗ w_-`, `signWalkCircuit cW` has the SAME approximate eigenphase
`+θ` to error `η_w`. -/
theorem signWalkCircuit_approx_eigenstate {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (cW : List (CatalyticStep β α_w ι))
    {w : EuclideanSpace ℂ ((α_w × β) × ι)} {θ η_w : ℝ} (b_sign : Bool)
    (happrox : ‖(evalCircuit H V_A cW).toEuclideanLin w -
        Complex.exp (Complex.I * ((if b_sign then -θ else θ : ℝ) : ℂ)) • w‖ ≤ η_w) :
    let e := splitOuterEquiv Bool α_w β ι
    ‖(evalCircuit H V_A (signWalkCircuit cW)).toEuclideanLin
        (reindexVec e.symm (Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign) w)) -
      Complex.exp (Complex.I * (θ : ℂ)) •
        reindexVec e.symm (Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign) w)‖ ≤ η_w := by
  intro e
  rw [← norm_reindexVec e, reindexVec_sub, reindexVec_smul, ← toEuclideanLin_reindex e,
    reindexVec_self_symm]
  let W := evalCircuit H V_A cW
  have hW_unit : W ∈ Matrix.unitaryGroup ((α_w × β) × ι) ℂ :=
    evalCircuit_mem_unitaryGroup hH hV cW
  have hSW : Matrix.reindex e e (evalCircuit H V_A (signWalkCircuit cW)) =
      Matrix.of fun (p q : Bool × ((α_w × β) × ι)) ↦
        if p.1 = q.1 then (if p.1 then Wᴴ else W) p.2 q.2 else 0 := by
    simp only [signWalkCircuit, evalCircuit_append, evalCircuit_ctrlLiftCircuit,
      evalCircuit_adjCircuit hH V_A, reindex_mul_self]
    ext ⟨s₁, x₁⟩ ⟨s₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    by_cases hs : s₁ = s₂
    · subst hs
      rw [Finset.sum_eq_single s₁]
      · cases s₁
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : ∀ x, Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ s) Wᴴ)
              (false, x₁) (false, x) = if x₁ = x then 1 else 0 := fun x ↦ by
            rw [reindex_splitOuter_blockCtrlMatrix]; simp [Matrix.one_apply]
          have h2 : ∀ x, Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ !s) W)
              (false, x) (false, x₂) = W x x₂ := fun x ↦ by
            rw [reindex_splitOuter_blockCtrlMatrix]; simp
          have hsum : ∑ x, Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ s) Wᴴ)
                (false, x₁) (false, x) *
              Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ !s) W) (false, x) (false, x₂) =
              ∑ x, (if x₁ = x then (1 : ℂ) else 0) * W x x₂ :=
            Finset.sum_congr rfl fun x _ ↦ by rw [h1 x, h2 x]
          rw [hsum, Finset.sum_eq_single x₁]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [↓reduceIte]
          have h1 : ∀ x, Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ s) Wᴴ)
              (true, x₁) (true, x) = Wᴴ x₁ x := fun x ↦ by
            rw [reindex_splitOuter_blockCtrlMatrix]; simp
          have h2 : ∀ x, Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ !s) W)
              (true, x) (true, x₂) = if x = x₂ then 1 else 0 := fun x ↦ by
            rw [reindex_splitOuter_blockCtrlMatrix]; simp [Matrix.one_apply]
          have hsum : ∑ x, Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ s) Wᴴ)
                (true, x₁) (true, x) *
              Matrix.reindex e e (blockCtrlMatrix (fun s : Bool ↦ !s) W) (true, x) (true, x₂) =
              ∑ x, Wᴴ x₁ x * (if x = x₂ then (1 : ℂ) else 0) :=
            Finset.sum_congr rfl fun x _ ↦ by rw [h1 x, h2 x]
          rw [hsum, Finset.sum_eq_single x₂]
          · simp
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [reindex_splitOuter_blockCtrlMatrix]; simp [Ne.symm hs']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases h1 : s₁ = s'
      · subst h1
        rw [reindex_splitOuter_blockCtrlMatrix (Q := fun s : Bool ↦ !s)]
        simp [hs]
      · rw [reindex_splitOuter_blockCtrlMatrix (Q := fun s : Bool ↦ s)]
        simp [h1]
  rw [hSW]
  have hact : (Matrix.of fun (p q : Bool × ((α_w × β) × ι)) ↦
        if p.1 = q.1 then (if p.1 then Wᴴ else W) p.2 q.2 else 0).toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign) w) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign)
        ((if b_sign then Wᴴ else W).toEuclideanLin w) := by
    ext ⟨s, x⟩
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b_sign]
    · by_cases hs : s = b_sign
      · subst hs; simp
      · simp [hs]
    · intro s' _ hs'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hs']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hact]
  have hsub : Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign)
        ((if b_sign then Wᴴ else W).toEuclideanLin w) -
      Complex.exp (Complex.I * (θ : ℂ)) •
        Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign) w =
      Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign)
        ((if b_sign then Wᴴ else W).toEuclideanLin w - Complex.exp (Complex.I * (θ : ℂ)) • w) := by
    ext ⟨s, x⟩; simp [Cslib.Quantum.prodState_apply, mul_sub]
  rw [hsub, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
  cases b_sign
  · simpa using happrox
  · simp only [↓reduceIte] at happrox ⊢
    have hWstar : Wᴴ ∈ Matrix.unitaryGroup ((α_w × β) × ι) ℂ := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hW_unit
    have hWW : Wᴴ * W = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_unit
    have heq : Wᴴ.toEuclideanLin w - Complex.exp (Complex.I * (θ : ℂ)) • w =
        (-Complex.exp (Complex.I * (θ : ℂ))) •
          Wᴴ.toEuclideanLin (W.toEuclideanLin w -
            Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • w) := by
      rw [map_sub, map_smul, ← toEuclideanLin_mul_apply, hWW, toEuclideanLin_one_apply,
        smul_sub, smul_smul, neg_smul, neg_mul, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, neg_smul, one_smul]
      abel
    rw [heq, norm_smul, norm_neg, norm_toEuclideanLin_of_unitary hWstar]
    have hexp1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rwa [hexp1, one_mul]

/-- Ancilla wire equivalence for Stage 2 moving the idle coarse register `Fin K₁ → Fin 27`
past `Y` and `S`. -/
def step2AncEquiv (K₁ K₂ M₂ : ℕ) (α_w : Type*) :
    ((Fin K₁ → Fin 27) × ((Fin K₂ → Fin (2 * M₂ + 1)) × (Bool × α_w))) ≃
      ((Fin K₂ → Fin (2 * M₂ + 1)) × (Bool × ((Fin K₁ → Fin 27) × α_w))) where
  toFun := fun ⟨c, ⟨y, ⟨s, a⟩⟩⟩ ↦ ⟨y, ⟨s, ⟨c, a⟩⟩⟩
  invFun := fun ⟨y, ⟨s, ⟨c, a⟩⟩⟩ ↦ ⟨c, ⟨y, ⟨s, a⟩⟩⟩
  left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl
  right_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ rfl

/-- Stage 2 circuit: `K₂`-fold fine symmetric QPE on `signWalkCircuit cW` (leaving the coarse
register `C` untouched). -/
noncomputable def step2Circuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    List (CatalyticStep β ((Fin K₂ → Fin (2 * M₂ + 1)) ×
      (Bool × ((Fin K₁ → Fin 27) × α_w))) ι) :=
  reindexCircuit (step2AncEquiv K₁ K₂ M₂ α_w)
    (ctrlLiftCircuit (fun _ : Fin K₁ → Fin 27 ↦ true)
      (kFoldSqpeCircuit K₂ M₂ (signWalkCircuit cW)))

/-- Call count of `step2Circuit K₁ K₂ M₂ cW` is `4 * K₂ * M₂ * circuitBlockEncodingCalls cW`. -/
theorem circuitBlockEncodingCalls_step2Circuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    circuitBlockEncodingCalls (step2Circuit K₁ K₂ M₂ cW) =
      4 * K₂ * M₂ * circuitBlockEncodingCalls cW := by
  simp only [step2Circuit, circuitBlockEncodingCalls_reindexCircuit,
    circuitBlockEncodingCalls_ctrlLiftCircuit, circuitBlockEncodingCalls_kFoldSqpeCircuit,
    circuitBlockEncodingCalls_signWalkCircuit]
  ring

/-- Evolution time of `step2Circuit K₁ K₂ M₂ cW` is at most
`4 * K₂ * M₂ * circuitEvolutionTime cW`. -/
theorem circuitEvolutionTime_step2Circuit_le {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    circuitEvolutionTime (step2Circuit K₁ K₂ M₂ cW) ≤
      4 * (K₂ : ℝ) * (M₂ : ℝ) * circuitEvolutionTime cW := by
  simp only [step2Circuit, circuitEvolutionTime_reindexCircuit]
  have h1 := (circuitEvolutionTime_ctrlLiftCircuit_le (fun _ : Fin K₁ → Fin 27 ↦ true)
    (kFoldSqpeCircuit K₂ M₂ (signWalkCircuit cW))).trans
    (circuitEvolutionTime_kFoldSqpeCircuit_le K₂ M₂ (signWalkCircuit cW))
  have h2 := circuitEvolutionTime_signWalkCircuit_le cW
  have hnn : 0 ≤ 2 * (K₂ : ℝ) * (M₂ : ℝ) := by positivity
  calc
    circuitEvolutionTime (ctrlLiftCircuit (fun _ : Fin K₁ → Fin 27 ↦ true)
        (kFoldSqpeCircuit K₂ M₂ (signWalkCircuit cW)))
      ≤ 2 * (K₂ : ℝ) * (M₂ : ℝ) * circuitEvolutionTime (signWalkCircuit cW) := h1
    _ ≤ 2 * (K₂ : ℝ) * (M₂ : ℝ) * (2 * circuitEvolutionTime cW) :=
        mul_le_mul_of_nonneg_left h2 hnn
    _ = 4 * (K₂ : ℝ) * (M₂ : ℝ) * circuitEvolutionTime cW := by ring

/-- Complete 3-stage catalytic tomography query circuit (Algorithms 1 and 2 of `arXiv:2512.10247`):
Stage 1 (coarse sign detection) → Stage 2 (sign-conditioned fine QPE) → Stage 3 (Stage 1†). -/
noncomputable def catalyticCircuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    List (CatalyticStep β ((Fin K₂ → Fin (2 * M₂ + 1)) ×
      (Bool × ((Fin K₁ → Fin 27) × α_w))) ι) :=
  let s1 := ctrlLiftCircuit (fun _ : Fin K₂ → Fin (2 * M₂ + 1) ↦ true) (step1CoreCircuit K₁ cW)
  s1 ++ step2Circuit K₁ K₂ M₂ cW ++ adjCircuit s1

/-- Total block-encoding call count of `catalyticCircuit K₁ K₂ M₂ cW`. -/
theorem circuitBlockEncodingCalls_catalyticCircuit {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    circuitBlockEncodingCalls (catalyticCircuit K₁ K₂ M₂ cW) =
      (104 * K₁ + 4 * K₂ * M₂) * circuitBlockEncodingCalls cW := by
  simp only [catalyticCircuit, circuitBlockEncodingCalls_append,
    circuitBlockEncodingCalls_adjCircuit, circuitBlockEncodingCalls_ctrlLiftCircuit,
    circuitBlockEncodingCalls_step1CoreCircuit, circuitBlockEncodingCalls_step2Circuit]
  ring

/-- Total controlled Hamiltonian evolution time bound for `catalyticCircuit K₁ K₂ M₂ cW`. -/
theorem circuitEvolutionTime_catalyticCircuit_le {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w]
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι)) :
    circuitEvolutionTime (catalyticCircuit K₁ K₂ M₂ cW) ≤
      (104 * (K₁ : ℝ) + 4 * (K₂ : ℝ) * (M₂ : ℝ)) * circuitEvolutionTime cW := by
  simp only [catalyticCircuit, circuitEvolutionTime_append, circuitEvolutionTime_adjCircuit]
  have h1 := (circuitEvolutionTime_ctrlLiftCircuit_le
    (fun _ : Fin K₂ → Fin (2 * M₂ + 1) ↦ true) (step1CoreCircuit K₁ cW)).trans
    (circuitEvolutionTime_step1CoreCircuit_le K₁ cW)
  have h2 := circuitEvolutionTime_step2Circuit_le K₁ K₂ M₂ cW
  linarith

/-- Classical median-of-cosines postprocessing estimator `y ↦ median_r (2 cos(2π y_r / (2M₂ + 1)))`
recovering `⟨ψ₀ | A | ψ₀⟩ = 2 cos θ` from the `K₂`-shot fine QPE output register. -/
noncomputable def finePhaseEstimator (M₂ : ℕ) {K₂ : ℕ} (y : Fin K₂ → Fin (2 * M₂ + 1)) : ℝ :=
  empiricalMedian fun r : Fin K₂ ↦
    2 * Real.cos (2 * Real.pi * ((y r).val : ℝ) / ((2 * M₂ + 1 : ℕ) : ℝ))

/-- Full wire equivalence splitting the catalytic register into
`Y × (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι)))`. -/
private def fullWireEquiv (K₁ K₂ M₂ : ℕ) (α_w β ι : Type*) :
    ((((Fin K₂ → Fin (2 * M₂ + 1)) × (Bool × ((Fin K₁ → Fin 27) × α_w))) × β) × ι) ≃
      ((Fin K₂ → Fin (2 * M₂ + 1)) × (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι)))) :=
  (splitOuterEquiv (Fin K₂ → Fin (2 * M₂ + 1)) (Bool × ((Fin K₁ → Fin 27) × α_w)) β ι).trans
    ((Equiv.refl _).prodCongr (step1WireEquiv K₁ α_w β ι))

private theorem fullWireEquiv_symm_apply (K₁ K₂ M₂ : ℕ) (α_w β ι : Type*)
    (p : (Fin K₂ → Fin (2 * M₂ + 1)) × (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι)))) :
    (fullWireEquiv K₁ K₂ M₂ α_w β ι).symm p =
      (((p.1, (p.2.1, (p.2.2.1, p.2.2.2.1.1))), p.2.2.2.1.2), p.2.2.2.2) := by
  simp [fullWireEquiv, splitOuterEquiv_symm_apply, step1WireEquiv_symm_apply]

/-- Branch-level approximation for `catalyticCircuit`: on either approximate eigenbranch
`(b_sign, w)` (`b_sign = false` for `w_+` with phase `+θ`, `b_sign = true` for `w_-` with
phase `-θ`), the 3-stage circuit maps `|0_Y, false, 0_C⟩ ⊗ w` to within
`(52 * K₁ + K₂ * M₂) * η_w +
  2 * √2 * exp(-K₁ / 16)` of `|(sqpeState M₂ θ)^{⊗ K₂}, false, 0_C⟩ ⊗ w`. -/
private theorem catalyticCircuit_branch_approx {β α_w ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype α_w] [DecidableEq α_w] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ}
    (hH : H.IsHermitian) (hV : V_A ∈ Matrix.unitaryGroup (β × ι) ℂ)
    (K₁ K₂ M₂ : ℕ) (cW : List (CatalyticStep β α_w ι))
    {w : EuclideanSpace ℂ ((α_w × β) × ι)} {θ η_w : ℝ} (b_sign : Bool)
    (hw : ‖w‖ = 1) (hlo : Real.pi / 3 ≤ θ) (hhi : θ ≤ 2 * Real.pi / 3) (hη_w : 0 ≤ η_w)
    (happrox : ‖(evalCircuit H V_A cW).toEuclideanLin w -
        Complex.exp (Complex.I * ((if b_sign then -θ else θ : ℝ) : ℂ)) • w‖ ≤ η_w) :
    let _ : DecidableEq (Fin K₁ → Fin 27) := inferInstance
    let _ : DecidableEq (Fin K₂ → Fin (2 * M₂ + 1)) := inferInstance
    let _ : DecidableEq (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι))) := inferInstance
    let e := fullWireEquiv K₁ K₂ M₂ α_w β ι
    let U := Matrix.reindex e e (evalCircuit H V_A (catalyticCircuit K₁ K₂ M₂ cW))
    let z0Y : Fin K₂ → Fin (2 * M₂ + 1) := fun _ ↦ ⟨0, Nat.succ_pos _⟩
    let z0C : Fin K₁ → Fin 27 := fun _ ↦ ⟨0, by norm_num⟩
    let qY := tensorPow K₂ (sqpeState M₂ θ)
    ‖U.toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w))) -
      Cslib.Quantum.prodState qY
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w))‖ ≤
      (52 * (K₁ : ℝ) + (K₂ : ℝ) * (M₂ : ℝ)) * η_w +
        2 * Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by
  intro _ _ _ e U z0Y z0C qY
  let e₁ := step1WireEquiv K₁ α_w β ι
  let V₁ := Matrix.reindex e₁ e₁ (evalCircuit H V_A (step1CoreCircuit K₁ cW))
  let S1 := (1 : Matrix (Fin K₂ → Fin (2 * M₂ + 1)) (Fin K₂ → Fin (2 * M₂ + 1)) ℂ) ⊗ₖ V₁
  let S2 := Matrix.reindex e e (evalCircuit H V_A (step2Circuit K₁ K₂ M₂ cW))
  have hS1_eq : Matrix.reindex e e (evalCircuit H V_A
      (ctrlLiftCircuit (fun _ : Fin K₂ → Fin (2 * M₂ + 1) ↦ true) (step1CoreCircuit K₁ cW))) =
      S1 := by
    rw [evalCircuit_ctrlLiftCircuit]
    ext ⟨y₁, ⟨s₁, ⟨x₁, ⟨⟨a₁, b₁⟩, i₁⟩⟩⟩⟩ ⟨y₂, ⟨s₂, ⟨x₂, ⟨⟨a₂, b₂⟩, i₂⟩⟩⟩⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, fullWireEquiv_symm_apply, e₁,
      step1WireEquiv_symm_apply, blockCtrlMatrix_apply, ↓reduceIte, S1, V₁,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hy : y₁ = y₂ <;> simp [hy]
  have hU_eq : U = S1ᴴ * S2 * S1 := by
    simp only [U, catalyticCircuit, evalCircuit_append, evalCircuit_adjCircuit hH V_A,
      reindex_mul_self, reindex_conjTranspose_self, hS1_eq, S2, Matrix.mul_assoc]
  have hS1_unit : S1 ∈ Matrix.unitaryGroup _ ℂ :=
    kronecker_mem_unitaryGroup (Submonoid.one_mem _)
      (reindex_mem_unitaryGroup e₁ (evalCircuit_mem_unitaryGroup hH hV _))
  have hS1H_unit : S1ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hS1_unit
  have hS2_unit : S2 ∈ Matrix.unitaryGroup _ ℂ :=
    reindex_mem_unitaryGroup e (evalCircuit_mem_unitaryGroup hH hV _)
  have hV₁_unit : V₁ ∈ Matrix.unitaryGroup _ ℂ :=
    reindex_mem_unitaryGroup e₁ (evalCircuit_mem_unitaryGroup hH hV _)
  have hV₁H_unit : V₁ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hV₁_unit
  have hV₁_inv : V₁ᴴ * V₁ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV₁_unit
  let ψ_in := Cslib.Quantum.prodState (Cslib.Quantum.ket false)
    (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)
  let ψ_mid := Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign)
    (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) w)
  set ε₁ : ℝ := 26 * (K₁ : ℝ) * η_w + Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16)
  have hst1_core : ‖V₁.toEuclideanLin ψ_in - ψ_mid‖ ≤ ε₁ :=
    step1CoreCircuit_approx hH hV K₁ cW b_sign hw hlo hhi hη_w happrox
  have hst1 : ‖S1.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
      Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid‖ ≤ ε₁ := by
    rw [show S1 = (1 : Matrix _ _ ℂ) ⊗ₖ V₁ from rfl, kronecker_toEuclideanLin_prodState,
      toEuclideanLin_one_apply]
    have hsub : Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) (V₁.toEuclideanLin ψ_in) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid =
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) (V₁.toEuclideanLin ψ_in - ψ_mid) := by
      ext ⟨y, p⟩; simp [Cslib.Quantum.prodState_apply, mul_sub]
    rw [hsub, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
    exact hst1_core
  have hst3 : ‖S1ᴴ.toEuclideanLin (Cslib.Quantum.prodState qY ψ_mid) -
      Cslib.Quantum.prodState qY ψ_in‖ ≤ ε₁ := by
    have hS1H : S1ᴴ = (1 : Matrix (Fin K₂ → Fin (2 * M₂ + 1)) (Fin K₂ → Fin (2 * M₂ + 1)) ℂ) ⊗ₖ
        V₁ᴴ := by
      simp [S1, Matrix.conjTranspose_kronecker]
    rw [hS1H, kronecker_toEuclideanLin_prodState, toEuclideanLin_one_apply]
    have hsub : Cslib.Quantum.prodState qY (V₁ᴴ.toEuclideanLin ψ_mid) -
        Cslib.Quantum.prodState qY ψ_in =
        Cslib.Quantum.prodState qY (V₁ᴴ.toEuclideanLin ψ_mid - ψ_in) := by
      ext ⟨y, p⟩; simp [Cslib.Quantum.prodState_apply, mul_sub]
    rw [hsub, Cslib.Quantum.norm_prodState, norm_tensorPow K₂ (norm_sqpeState M₂ θ), one_mul]
    have hrew : V₁ᴴ.toEuclideanLin ψ_mid - ψ_in =
        V₁ᴴ.toEuclideanLin (ψ_mid - V₁.toEuclideanLin ψ_in) := by
      rw [map_sub, ← toEuclideanLin_mul_apply, hV₁_inv, toEuclideanLin_one_apply]
    rw [hrew, norm_toEuclideanLin_of_unitary hV₁H_unit, norm_sub_rev]
    exact hst1_core
  have hst2 : ‖S2.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) -
      Cslib.Quantum.prodState qY ψ_mid‖ ≤ (K₂ : ℝ) * (M₂ : ℝ) * η_w := by
    let eS := splitOuterEquiv Bool α_w β ι
    let e2 : ((Fin K₂ → Fin (2 * M₂ + 1)) × (Bool × ((Fin K₁ → Fin 27) × ((α_w × β) × ι)))) ≃
        ((Fin K₁ → Fin 27) × ((Fin K₂ → Fin (2 * M₂ + 1)) × (((Bool × α_w) × β) × ι))) :=
      { toFun := fun ⟨y, ⟨s, ⟨c, p⟩⟩⟩ ↦ ⟨c, ⟨y, eS.symm ⟨s, p⟩⟩⟩
        invFun := fun ⟨c, ⟨y, q⟩⟩ ↦ ⟨y, ⟨(eS q).1, ⟨c, (eS q).2⟩⟩⟩
        left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ ↦ by simp
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by simp }
    let eFine := splitOuterEquiv (Fin K₂ → Fin (2 * M₂ + 1)) (Bool × α_w) β ι
    let U_fine := Matrix.reindex eFine eFine
      (evalCircuit H V_A (kFoldSqpeCircuit K₂ M₂ (signWalkCircuit cW)))
    have hS2_eq : Matrix.reindex e2 e2 S2 =
        (1 : Matrix (Fin K₁ → Fin 27) (Fin K₁ → Fin 27) ℂ) ⊗ₖ U_fine := by
      simp only [S2, step2Circuit, evalCircuit_reindexCircuit, evalCircuit_ctrlLiftCircuit]
      ext ⟨c₁, ⟨y₁, ⟨⟨⟨s₁, a₁⟩, b₁⟩, i₁⟩⟩⟩ ⟨c₂, ⟨y₂, ⟨⟨⟨s₂, a₂⟩, b₂⟩, i₂⟩⟩⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e2, eS, e, fullWireEquiv_symm_apply,
        splitOuterEquiv_apply, splitOuterEquiv_symm_apply, ancillaWireEquiv_symm_apply,
        step2AncEquiv, blockCtrlMatrix_apply, ↓reduceIte, U_fine, eFine, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Equiv.coe_fn_symm_mk]
      by_cases hc : c₁ = c₂ <;> simp [hc]
    rw [← norm_reindexVec e2, reindexVec_sub, ← toEuclideanLin_reindex e2, hS2_eq]
    let w_s := reindexVec eS.symm (Cslib.Quantum.prodState (Cslib.Quantum.ket b_sign) w)
    have hr1 : reindexVec e2 (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0C)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) w_s) := by
      ext ⟨c, ⟨y, q⟩⟩
      simp only [reindexVec_apply, e2, Equiv.coe_fn_symm_mk, Equiv.symm_symm,
        Cslib.Quantum.prodState_apply, ψ_mid, w_s]
      ring
    have hr2 : reindexVec e2 (Cslib.Quantum.prodState qY ψ_mid) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) (Cslib.Quantum.prodState qY w_s) := by
      ext ⟨c, ⟨y, q⟩⟩
      simp only [reindexVec_apply, e2, Equiv.coe_fn_symm_mk, Equiv.symm_symm,
        Cslib.Quantum.prodState_apply, ψ_mid, w_s]
      ring
    rw [hr1, hr2, kronecker_toEuclideanLin_prodState, toEuclideanLin_one_apply]
    have hsub : Cslib.Quantum.prodState (Cslib.Quantum.ket z0C)
          (U_fine.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) w_s)) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) (Cslib.Quantum.prodState qY w_s) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0C)
          (U_fine.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) w_s) -
            Cslib.Quantum.prodState qY w_s) := by
      ext ⟨c, p⟩; simp [Cslib.Quantum.prodState_apply, mul_sub]
    rw [hsub, Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
    have hsw := signWalkCircuit_approx_eigenstate hH hV cW b_sign happrox
    exact norm_kFoldSqpeCircuit_approx_eigenstate hH hV K₂ M₂ (signWalkCircuit cW) hη_w hsw
  -- Combine Stages 1, 2, 3 via triangle inequality.
  have htele : U.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
      Cslib.Quantum.prodState qY ψ_in =
      S1ᴴ.toEuclideanLin (S2.toEuclideanLin
        (S1.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
          Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid)) +
      S1ᴴ.toEuclideanLin
        (S2.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) -
          Cslib.Quantum.prodState qY ψ_mid) +
      (S1ᴴ.toEuclideanLin (Cslib.Quantum.prodState qY ψ_mid) -
        Cslib.Quantum.prodState qY ψ_in) := by
    rw [hU_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    simp only [map_sub]
    abel
  change ‖U.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
    Cslib.Quantum.prodState qY ψ_in‖ ≤ _
  rw [htele]
  have hn1 : ‖S1ᴴ.toEuclideanLin (S2.toEuclideanLin
      (S1.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid))‖ ≤ ε₁ := by
    rw [norm_toEuclideanLin_of_unitary hS1H_unit, norm_toEuclideanLin_of_unitary hS2_unit]
    exact hst1
  have hn2 : ‖S1ᴴ.toEuclideanLin
      (S2.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) -
        Cslib.Quantum.prodState qY ψ_mid)‖ ≤ (K₂ : ℝ) * (M₂ : ℝ) * η_w := by
    rw [norm_toEuclideanLin_of_unitary hS1H_unit]
    exact hst2
  calc
    ‖S1ᴴ.toEuclideanLin (S2.toEuclideanLin
          (S1.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
            Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid)) +
        S1ᴴ.toEuclideanLin
          (S2.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) -
            Cslib.Quantum.prodState qY ψ_mid) +
        (S1ᴴ.toEuclideanLin (Cslib.Quantum.prodState qY ψ_mid) -
          Cslib.Quantum.prodState qY ψ_in)‖
      ≤ ‖S1ᴴ.toEuclideanLin (S2.toEuclideanLin
            (S1.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
              Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid)) +
          S1ᴴ.toEuclideanLin
            (S2.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) -
              Cslib.Quantum.prodState qY ψ_mid)‖ +
        ‖S1ᴴ.toEuclideanLin (Cslib.Quantum.prodState qY ψ_mid) -
          Cslib.Quantum.prodState qY ψ_in‖ := norm_add_le _ _
    _ ≤ (‖S1ᴴ.toEuclideanLin (S2.toEuclideanLin
            (S1.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_in) -
              Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid))‖ +
          ‖S1ᴴ.toEuclideanLin
            (S2.toEuclideanLin (Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y) ψ_mid) -
              Cslib.Quantum.prodState qY ψ_mid)‖) +
        ‖S1ᴴ.toEuclideanLin (Cslib.Quantum.prodState qY ψ_mid) -
          Cslib.Quantum.prodState qY ψ_in‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (ε₁ + (K₂ : ℝ) * (M₂ : ℝ) * η_w) + ε₁ := by linarith
    _ = (52 * (K₁ : ℝ) + (K₂ : ℝ) * (M₂ : ℝ)) * η_w +
          2 * Real.sqrt 2 * Real.exp (-(K₁ : ℝ) / 16) := by simp only [ε₁]; ring

/-- **Core catalytic tomography theorem from an LCU walk approximation**:
for ANY Hermitian `H_run` (either the full Hamiltonian `H` in Algorithm 1 or the spatially
truncated Hamiltonian `H_r` in Algorithm 2) whose LCU block-encoding approximates
`(1/2) ⟨ψ₀|A|ψ₀⟩ |ψ₀⟩` to error `η`, running `catalyticCircuit K₁ K₂ M₂ (walkCircuit ...)` on
`|a_init⟩ ⊗ |ψ₀⟩` achieves:
1. exactly `208 * K₁ + 8 * K₂ * M₂` calls to `V_A / V_Aᴴ`,
2. at most `(208 * K₁ + 8 * K₂ * M₂) * T` controlled evolution time under `H_run`,
3. reduced system state within `δ` of `|ψ₀⟩⟨ψ₀|` in trace distance, and
4. `finePhaseEstimator` within `ε` of `⟨ψ₀|A|ψ₀⟩` with probability at least `1 - δ`. -/
theorem catalytic_tomography_from_lcu {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H_run A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {ψ₀ : EuclideanSpace ℂ ι} {f : ℝ → ℝ} {T ε δ η : ℝ} {k K₁ K₂ M₂ : ℕ}
    (hH_run : H_run.IsHermitian) (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1)
    (hVA : IsBlockEncoding V_A b₀ A 0) (hψ₀ : ‖ψ₀‖ = 1)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k)
    (hδ : 0 < δ) (hM₂ : 1 ≤ M₂)
    (hM₂_prec : 16 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ) ≤ ε)
    (hK₁ : 4 * Real.exp (-(K₁ : ℝ) / 16) ≤ δ / 4)
    (hK₂ : Real.exp (-(K₂ : ℝ) / 8) ≤ δ / 2)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (hη_small : (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) * η ≤ δ / 4)
    (hwalk_approx :
      let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
      let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
      ‖(topLeftBlock (evalCircuit H_run V_A (lcuCircuit f T k hf_nn hT hZ)) a₀).toEuclideanLin ψ₀ -
          (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖ ≤ η) :
    let _ : DecidableEq (Fin K₁ → Fin 27) := inferInstance
    let _ : DecidableEq (Fin K₂ → Fin (2 * M₂ + 1)) := inferInstance
    let cW := walkCircuit (ι := ι) b₀ f T k hf_nn hT hZ
    let circ := catalyticCircuit K₁ K₂ M₂ cW
    let α_full := (Fin K₂ → Fin (2 * M₂ + 1)) ×
      (Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool))))
    let _ : DecidableEq α_full := inferInstance
    let a_init : α_full × β :=
      (((fun _ ↦ ⟨0, Nat.succ_pos _⟩),
        (false, ((fun _ ↦ ⟨0, by norm_num⟩),
          (⟨0, pow_pos (by norm_num) k⟩, (false, false))))), b₀)
    let Φ_final := (evalCircuit H_run V_A circ).toEuclideanLin
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
    circuitBlockEncodingCalls circ = 208 * K₁ + 8 * K₂ * M₂ ∧
    circuitEvolutionTime circ ≤ (208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ)) * T ∧
    Cslib.Quantum.traceDistance
        (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
        (Cslib.Quantum.pureState ψ₀) ≤ δ ∧
    (let _ := Classical.decPred (fun p : α_full × β ↦
        |finePhaseEstimator M₂ p.1.1 - expectationRe A ψ₀| ≤ ε)
     1 - δ ≤ ∑ p : α_full × β with |finePhaseEstimator M₂ p.1.1 - expectationRe A ψ₀| ≤ ε,
        compBasisProb Φ_final p) := by
  intro _ _ cW circ α_full _ a_init Φ_final
  have hcalls : circuitBlockEncodingCalls circ = 208 * K₁ + 8 * K₂ * M₂ := by
    rw [circuitBlockEncodingCalls_catalyticCircuit, circuitBlockEncodingCalls_walkCircuit]
    ring
  have htime : circuitEvolutionTime circ ≤ (208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ)) * T := by
    have h1 := circuitEvolutionTime_catalyticCircuit_le K₁ K₂ M₂ cW
    have h2 := circuitEvolutionTime_walkCircuit_le (ι := ι) b₀ hf_nn hT hZ
    have hnn : 0 ≤ 104 * (K₁ : ℝ) + 4 * (K₂ : ℝ) * (M₂ : ℝ) := by positivity
    calc
      circuitEvolutionTime circ
        ≤ (104 * (K₁ : ℝ) + 4 * (K₂ : ℝ) * (M₂ : ℝ)) * circuitEvolutionTime cW := h1
      _ ≤ (104 * (K₁ : ℝ) + 4 * (K₂ : ℝ) * (M₂ : ℝ)) * (2 * T) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = (208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ)) * T := by ring
  -- Qubitization approximate eigenbranch decomposition.
  let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
  let U_lcu := evalCircuit H_run V_A (lcuCircuit f T k hf_nn hT hZ)
  have hlcu_spec := evalCircuit_lcuCircuit_spec hH_run hA hVA hf_nn hT hZ
  set μ : ℝ := (1 / 2 : ℝ) * expectationRe A ψ₀
  have hμ_bd : |μ| ≤ 1 / 2 := by
    have hexp_le : |expectationRe A ψ₀| ≤ 1 := by
      have h1 := norm_expectation_le A ψ₀
      rw [hψ₀, one_pow, mul_one] at h1
      have hre : |expectationRe A ψ₀| = ‖expectation A ψ₀‖ := by
        rw [← ofReal_expectationRe hA ψ₀, Complex.norm_real, Real.norm_eq_abs]
      linarith
    simp only [μ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨hθ_lo, hθ_hi, hcos_θ, w_p, w_m, hwp_norm, hwm_norm, hdecomp, hwp_err, hwm_err⟩ :=
    qubitization_walk_approx_eigenstates hlcu_spec.1 hlcu_spec.2.1 hψ₀ hμ_bd hη_nn hη_le
      hwalk_approx
  set θ : ℝ := Real.arccos μ
  have hW_eq : evalCircuit H_run V_A cW = qubitizationWalk a₀ U_lcu :=
    evalCircuit_walkCircuit H_run V_A b₀ hf_nn hT hZ
  have hwp_cW : ‖(evalCircuit H_run V_A cW).toEuclideanLin w_p -
      Complex.exp (Complex.I * ((if false then -θ else θ : ℝ) : ℂ)) • w_p‖ ≤ 8 * η := by
    simpa [hW_eq, a₀, U_lcu, t0] using hwp_err
  have hwm_cW : ‖(evalCircuit H_run V_A cW).toEuclideanLin w_m -
      Complex.exp (Complex.I * ((if true then -θ else θ : ℝ) : ℂ)) • w_m‖ ≤ 8 * η := by
    have harg : Complex.I * ((-θ : ℝ) : ℂ) = -(Complex.I * (θ : ℂ)) := by push_cast; ring
    simpa [hW_eq, a₀, U_lcu, t0, harg] using hwm_err
  let e := fullWireEquiv K₁ K₂ M₂ (Fin (2 ^ k) × (Bool × Bool)) β ι
  let z0Y : Fin K₂ → Fin (2 * M₂ + 1) := fun _ ↦ ⟨0, Nat.succ_pos _⟩
  let z0C : Fin K₁ → Fin 27 := fun _ ↦ ⟨0, by norm_num⟩
  let qY := tensorPow K₂ (sqpeState M₂ θ)
  have hbr_p := catalyticCircuit_branch_approx hH_run hVA.unitary K₁ K₂ M₂ cW false hwp_norm
    hθ_lo hθ_hi (by linarith) hwp_cW
  have hbr_m := catalyticCircuit_branch_approx hH_run hVA.unitary K₁ K₂ M₂ cW true hwm_norm
    hθ_lo hθ_hi (by linarith) hwm_cW
  -- Ideal ancilla state `χ_ideal` on `α_full × β`.
  let a_rest₀ : (Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool)))) × β :=
    ((false, (z0C, (t0, (false, false)))), b₀)
  let χ_ideal : EuclideanSpace ℂ (α_full × β) :=
    WithLp.toLp 2 fun p : α_full × β ↦ qY.ofLp p.1.1 * (Cslib.Quantum.ket a_rest₀).ofLp (p.1.2, p.2)
  have hχ_norm : ‖χ_ideal‖ = 1 := by
    have hsq : ‖χ_ideal‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hre : ∑ y : Fin K₂ → Fin (2 * M₂ + 1),
          ∑ rest : Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool))),
          ∑ b : β, ‖χ_ideal.ofLp ((y, rest), b)‖ ^ 2 =
          (∑ y : Fin K₂ → Fin (2 * M₂ + 1), ‖qY.ofLp y‖ ^ 2) *
          (∑ p : (Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool)))) × β,
            ‖(Cslib.Quantum.ket a_rest₀).ofLp p‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun rest _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [χ_ideal, norm_mul, mul_pow]
      have hcomm : ∑ a : α_full, ∑ b : β, ‖χ_ideal.ofLp (a, b)‖ ^ 2 =
          ∑ y : Fin K₂ → Fin (2 * M₂ + 1),
            ∑ rest : Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool))),
            ∑ b : β, ‖χ_ideal.ofLp ((y, rest), b)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
      rw [hcomm, hre, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
        norm_tensorPow K₂ (norm_sqpeState M₂ θ), Cslib.Quantum.norm_ket]
      norm_num
    nlinarith [norm_nonneg χ_ideal]
  -- Core Hilbert-space perturbation bound `‖Φ_final - prodState χ_ideal ψ₀‖ ≤ δ / 2`.
  let _ : DecidableEq (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι) := inferInstance
  let _ : DecidableEq (Bool × ((Fin K₁ → Fin 27) × (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι))) :=
    inferInstance
  have hstate_err : ‖Φ_final - Cslib.Quantum.prodState χ_ideal ψ₀‖ ≤ δ / 2 := by
    rw [← norm_reindexVec e, reindexVec_sub]
    have hre_in : reindexVec e (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C)
              (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))) := by
      ext ⟨y, ⟨s, ⟨c, ⟨⟨aw, b⟩, i⟩⟩⟩⟩
      simp only [reindexVec_apply, e, fullWireEquiv_symm_apply, Cslib.Quantum.prodState_apply,
        Cslib.Quantum.ket_apply]
      by_cases h1 : y = z0Y
      · subst h1
        by_cases h2 : s = false
        · subst h2
          by_cases h3 : c = z0C
          · subst h3
            by_cases h4 : (aw, b) = a₀
            · have haw : aw = (t0, (false, false)) := congrArg Prod.fst h4
              have hb : b = b₀ := congrArg Prod.snd h4
              rw [haw, hb]
              simp [a_init, a₀, z0Y, z0C, t0]
            · have hne : ((z0Y, (false, (z0C, aw))), b) ≠ a_init := by
                intro heq; apply h4
                exact Prod.ext (congrArg (fun x ↦ x.1.2.2.2) heq) (congrArg (fun x ↦ x.2) heq)
              simp [h4, hne]
          · have hne : ((z0Y, (false, (c, aw))), b) ≠ a_init := fun heq ↦
              h3 (congrArg (fun x ↦ x.1.2.2.1) heq)
            simp [h3, hne]
        · simp [h2, a_init]
      · have hne : ((y, (s, (c, aw))), b) ≠ a_init := fun heq ↦
          h1 (congrArg (fun x ↦ x.1.1) heq)
        simp [h1, hne]
    have hre_out : reindexVec e (Cslib.Quantum.prodState χ_ideal ψ₀) =
        Cslib.Quantum.prodState qY
          (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C)
              (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))) := by
      ext ⟨y, ⟨s, ⟨c, ⟨⟨aw, b⟩, i⟩⟩⟩⟩
      simp only [reindexVec_apply, e, fullWireEquiv_symm_apply, Cslib.Quantum.prodState_apply,
        χ_ideal, Cslib.Quantum.ket_apply]
      by_cases h2 : s = false
      · subst h2
        by_cases h3 : c = z0C
        · subst h3
          by_cases h4 : (aw, b) = a₀
          · have haw : aw = (t0, (false, false)) := congrArg Prod.fst h4
            have hb : b = b₀ := congrArg Prod.snd h4
            rw [haw, hb]
            simp [a_rest₀, a₀, z0C, t0]
          · have hne : ((false, (z0C, aw)), b) ≠ a_rest₀ := by
              intro heq; apply h4
              exact Prod.ext (congrArg (fun x ↦ x.1.2.2) heq) (congrArg (fun x ↦ x.2) heq)
            simp [h4, hne]
        · have hne : ((false, (c, aw)), b) ≠ a_rest₀ := fun heq ↦
            h3 (congrArg (fun x ↦ x.1.2.1) heq)
          simp [h3, hne]
      · simp [h2, a_rest₀]
    rw [show Φ_final = (evalCircuit H_run V_A circ).toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀) from rfl,
      ← toEuclideanLin_reindex e, hre_in, hre_out, hdecomp]
    let lift_in : EuclideanSpace ℂ (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι) →
        EuclideanSpace ℂ ((Fin K₂ → Fin (2 * M₂ + 1)) ×
          (Bool × ((Fin K₁ → Fin 27) × (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι)))) := fun v ↦
      Cslib.Quantum.prodState (Cslib.Quantum.ket z0Y)
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) v))
    let lift_out : EuclideanSpace ℂ (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι) →
        EuclideanSpace ℂ ((Fin K₂ → Fin (2 * M₂ + 1)) ×
          (Bool × ((Fin K₁ → Fin 27) × (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι)))) := fun v ↦
      Cslib.Quantum.prodState qY
        (Cslib.Quantum.prodState (Cslib.Quantum.ket false)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket z0C) v))
    have hlin_in : lift_in (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m)) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (lift_in w_p + lift_in w_m) := by
      ext ⟨y, ⟨s, ⟨c, p⟩⟩⟩
      simp only [lift_in, Cslib.Quantum.prodState_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul]
      ring
    have hlin_out : lift_out (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m)) =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (lift_out w_p + lift_out w_m) := by
      ext ⟨y, ⟨s, ⟨c, p⟩⟩⟩
      simp only [lift_out, Cslib.Quantum.prodState_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul]
      ring
    let U_re := Matrix.reindex e e (evalCircuit H_run V_A circ)
    change ‖U_re.toEuclideanLin (lift_in (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m))) -
        lift_out (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m))‖ ≤ δ / 2
    rw [hlin_in, hlin_out, map_smul, map_add, ← smul_sub]
    have hrearr :
        (U_re.toEuclideanLin (lift_in w_p) + U_re.toEuclideanLin (lift_in w_m)) -
        (lift_out w_p + lift_out w_m) =
        (U_re.toEuclideanLin (lift_in w_p) - lift_out w_p) +
        (U_re.toEuclideanLin (lift_in w_m) - lift_out w_m) := by abel
    rw [hrearr, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    set B : ℝ := (52 * (K₁ : ℝ) + (K₂ : ℝ) * (M₂ : ℝ)) * (8 * η)
    set C : ℝ := Real.exp (-(K₁ : ℝ) / 16)
    have hB_nn : 0 ≤ B := by positivity
    have hbr_p' : ‖U_re.toEuclideanLin (lift_in w_p) - lift_out w_p‖ ≤ B + 2 * Real.sqrt 2 * C :=
      hbr_p
    have hbr_m' : ‖U_re.toEuclideanLin (lift_in w_m) - lift_out w_m‖ ≤ B + 2 * Real.sqrt 2 * C :=
      hbr_m
    have hscal : (Real.sqrt 2)⁻¹ * ((B + 2 * Real.sqrt 2 * C) + (B + 2 * Real.sqrt 2 * C)) =
        Real.sqrt 2 * B + 4 * C := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := hrt2_pos.ne'
      calc
        (Real.sqrt 2)⁻¹ * ((B + 2 * Real.sqrt 2 * C) + (B + 2 * Real.sqrt 2 * C))
          = ((Real.sqrt 2)⁻¹ * 2) * B + 4 * ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * C := by ring
        _ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2)) * B +
              4 * ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * C := by rw [hsq]
        _ = ((Real.sqrt 2)⁻¹ * Real.sqrt 2 * Real.sqrt 2) * B +
              4 * ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * C := by ring
        _ = Real.sqrt 2 * B + 4 * C := by rw [inv_mul_cancel₀ hne]; ring
    calc
      (Real.sqrt 2)⁻¹ *
          ‖(U_re.toEuclideanLin (lift_in w_p) - lift_out w_p) +
            (U_re.toEuclideanLin (lift_in w_m) - lift_out w_m)‖
        ≤ (Real.sqrt 2)⁻¹ *
            (‖U_re.toEuclideanLin (lift_in w_p) - lift_out w_p‖ +
              ‖U_re.toEuclideanLin (lift_in w_m) - lift_out w_m‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hrt2_pos.le)
      _ ≤ (Real.sqrt 2)⁻¹ * ((B + 2 * Real.sqrt 2 * C) + (B + 2 * Real.sqrt 2 * C)) :=
          mul_le_mul_of_nonneg_left (add_le_add hbr_p' hbr_m') (inv_nonneg.mpr hrt2_pos.le)
      _ = Real.sqrt 2 * B + 4 * C := hscal
      _ ≤ 2 * B + 4 * C := add_le_add (mul_le_mul_of_nonneg_right hrt2_le2 hB_nn) le_rfl
      _ = (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) * η +
            4 * Real.exp (-(K₁ : ℝ) / 16) := by simp only [B, C]; ring
      _ ≤ δ / 4 + δ / 4 := add_le_add hη_small hK₁
      _ = δ / 2 := by ring
  -- Deduce trace-distance bound and high-confidence estimation probability.
  have hΦ_norm : ‖Φ_final‖ = 1 := by
    rw [show Φ_final = (evalCircuit H_run V_A circ).toEuclideanLin
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀) from rfl,
      norm_toEuclideanLin_of_unitary (evalCircuit_mem_unitaryGroup hH_run hVA.unitary circ),
      Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hψ₀, mul_one]
  have hprod_norm : ‖Cslib.Quantum.prodState χ_ideal ψ₀‖ = 1 := by
    rw [Cslib.Quantum.norm_prodState, hχ_norm, hψ₀, mul_one]
  have htd : Cslib.Quantum.traceDistance
      (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
      (Cslib.Quantum.pureState ψ₀) ≤ δ :=
    (traceDistance_partialTraceLeft_pureState_le hΦ_norm hχ_norm hψ₀).trans
      (hstate_err.trans (by linarith))
  refine ⟨hcalls, htime, htd, ?_⟩
  classical
  let S_good : Finset (α_full × β) := Finset.univ.filter fun p : α_full × β ↦
    |finePhaseEstimator M₂ p.1.1 - expectationRe A ψ₀| ≤ ε
  have hprob_diff := abs_sum_compBasisProb_sub_le hΦ_norm hprod_norm S_good
  have hideal_prob : 1 - δ / 2 ≤
    ∑ p ∈ S_good, compBasisProb (Cslib.Quantum.prodState χ_ideal ψ₀) p := by
    have hsum_eq : ∑ p ∈ S_good, compBasisProb (Cslib.Quantum.prodState χ_ideal ψ₀) p =
        ∑ y : Fin K₂ → Fin (2 * M₂ + 1) with |finePhaseEstimator M₂ y - expectationRe A ψ₀| ≤ ε,
          ‖qY.ofLp y‖ ^ 2 := by
      simp_rw [compBasisProb_prodState χ_ideal hψ₀]
      simp only [S_good, Finset.sum_filter]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : |finePhaseEstimator M₂ y - expectationRe A ψ₀| ≤ ε
      · simp only [hy, ↓reduceIte, χ_ideal, norm_mul, mul_pow, ← Finset.mul_sum]
        have h1 : ∑ rest : Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool))),
            ∑ b : β, ‖(Cslib.Quantum.ket a_rest₀).ofLp (rest, b)‖ ^ 2 = 1 := by
          have hpair := (Fintype.sum_prod_type
            (fun p : (Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool)))) × β ↦
              ‖(Cslib.Quantum.ket a_rest₀).ofLp p‖ ^ 2)).symm
          rw [hpair, ← EuclideanSpace.norm_sq_eq, Cslib.Quantum.norm_ket, one_pow]
        rw [h1, mul_one]
      · simp [hy]
    rw [hsum_eq]
    have htot : ∑ y : Fin K₂ → Fin (2 * M₂ + 1), ‖qY.ofLp y‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_tensorPow K₂ (norm_sqpeState M₂ θ), one_pow]
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun y : Fin K₂ → Fin (2 * M₂ + 1) ↦ |finePhaseEstimator M₂ y - expectationRe A ψ₀| ≤ ε)
      (f := fun y ↦ ‖qY.ofLp y‖ ^ 2)
    rw [htot] at hsplit
    let goodCoord : Fin (2 * M₂ + 1) → Prop := fun y ↦
      distToTwoPiZ (2 * Real.pi * (y.val : ℝ) / ((2 * M₂ + 1 : ℕ) : ℝ) - θ) ≤
        8 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ)
    have hsub : (Finset.univ.filter fun y : Fin K₂ → Fin (2 * M₂ + 1) ↦
        ¬(|finePhaseEstimator M₂ y - expectationRe A ψ₀| ≤ ε)) ⊆
        Finset.univ.filter fun y : Fin K₂ → Fin (2 * M₂ + 1) ↦
          (Finset.univ.filter fun r : Fin K₂ ↦ goodCoord (y r)).card ≤ K₂ / 2 := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hgt
      push Not at hgt
      apply hy.2
      unfold finePhaseEstimator
      refine abs_empiricalMedian_sub_le_of_majority (lt_of_lt_of_le hgt (Finset.card_le_card ?_))
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcos_err := abs_cos_sub_cos_le_distToTwoPiZ
        (2 * Real.pi * ((y r).val : ℝ) / ((2 * M₂ + 1 : ℕ) : ℝ)) θ
      have h2eq : 2 * Real.cos (2 * Real.pi * ((y r).val : ℝ) / ((2 * M₂ + 1 : ℕ) : ℝ)) -
          expectationRe A ψ₀ =
          2 * (Real.cos (2 * Real.pi * ((y r).val : ℝ) / ((2 * M₂ + 1 : ℕ) : ℝ)) -
            Real.cos θ) := by
        rw [hcos_θ]; simp only [μ]; ring
      rw [h2eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbd : distToTwoPiZ (2 * Real.pi * ((y r).val : ℝ) / ((2 * M₂ + 1 : ℕ) : ℝ) - θ) ≤
          8 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ) := hr.2
      have h16 : 2 * (8 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ)) =
          16 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ) := by ring
      linarith
    have hbad_le : ∑ y : Fin K₂ → Fin (2 * M₂ + 1) with
        ¬(|finePhaseEstimator M₂ y - expectationRe A ψ₀| ≤ ε), ‖qY.ofLp y‖ ^ 2 ≤ δ / 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans ?_
      have hgood34 : (3 / 4 : ℝ) ≤
          ∑ y : Fin (2 * M₂ + 1) with goodCoord y, ‖(sqpeState M₂ θ).ofLp y‖ ^ 2 := by
        convert sqpeState_good_prob_ge hM₂ θ
      exact (tensorPow_bad_majority_prob_le K₂ (norm_sqpeState M₂ θ) goodCoord hgood34).trans hK₂
    linarith
  have h1 := (abs_le.mp hprob_diff).1
  linarith

end CatalyticCircuitAndCore

section Algorithm1

/-- Explicit universal block-encoding call constant for Algorithm 1 (`alg:main`). -/
def catalyticCallsConst : ℝ := 15000

/-- Exact value of `catalyticCallsConst`. -/
theorem catalyticCallsConst_eq : catalyticCallsConst = 15000 := by rfl

/-- Explicit universal controlled Heisenberg evolution time constant for Algorithm 1
(`alg:main`). -/
def catalyticTimeConst : ℝ := 1650000

/-- Exact value of `catalyticTimeConst`. -/
theorem catalyticTimeConst_eq : catalyticTimeConst = 1650000 := by rfl

/-- `catalyticCallsConst > 0`. -/
theorem catalyticCallsConst_pos : 0 < catalyticCallsConst := by
  unfold catalyticCallsConst; norm_num

/-- `catalyticTimeConst > 0`. -/
theorem catalyticTimeConst_pos : 0 < catalyticTimeConst := by
  unfold catalyticTimeConst; norm_num

/-- **Gaussian LCU ground-state approximation helper** (shared by Algorithm 1 and Algorithm 2):
for a `Δ`-gapped ground state `ψ₀`, Hermitian `A` with `‖A‖ ≤ 1`, exact block-encoding `V_A`, and
target accuracy `η_g ∈ (0, 1 / 2]`, there exist Gaussian width `σ > 0`, truncation time
`0 < T ≤ 5 * log(2 / η_g) / Δ`, and grid resolution `k` such that
`‖(topLeftBlock (evalCircuit H V_A (lcuCircuit (gaussianFilter σ) T k ...)) a₀) ψ₀ -
  ((1/2) ⟨ψ₀|A|ψ₀⟩) ψ₀‖ ≤ η_g`. -/
theorem gaussian_lcu_ground_approx {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ η_g : ℝ}
    (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ)
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hη_pos : 0 < η_g) (hη_half : η_g ≤ 1 / 2) :
    ∃ (σ T : ℝ) (k : ℕ) (hσ : 0 < σ) (hT : 0 < T),
      T ≤ 5 * Real.log (2 / η_g) / Δ ∧
      let hZ := riemannSumWeight_pos_of_pos (gaussianFilter_pos hσ) hT k
      let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
      let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
      ‖(topLeftBlock (evalCircuit H V_A
          (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ))
          a₀).toEuclideanLin ψ₀ -
        (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖ ≤ η_g := by
  have hlog_ge : (1 : ℝ) ≤ Real.log (2 / η_g) := by
    have h4 : (4 : ℝ) ≤ 2 / η_g := (le_div_iff₀ hη_pos).mpr (by linarith)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_gt_d9]
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  have hlog_pos : 0 < Real.log (2 / η_g) := by linarith
  set σ : ℝ := Δ / Real.sqrt (2 * Real.log (2 / η_g))
  have hσ : 0 < σ := by positivity
  let A_half : Matrix ι ι ℂ := ((1 / 2 : ℝ) : ℂ) • A
  have hA_half : A_half.IsHermitian := by
    rw [Matrix.IsHermitian, show A_half = ((1 / 2 : ℝ) : ℂ) • A from rfl,
      Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  have hA_half_norm : ‖A_half‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hhalf_spec := halfHermCircuit_spec h.isHermitian hA hVA
  have hV_half : IsBlockEncoding (evalCircuit H V_A halfHermCircuit) ((false, false),
    b₀) A_half 0 :=
    { unitary := hhalf_spec.1
      approx := by rw [hhalf_spec.2.2, sub_self, norm_zero] }
  have hε_pos : 0 < η_g / 2 := by linarith
  have hε_half : η_g / 2 ≤ 1 / 2 := by linarith
  obtain ⟨T, k, hT, h2T, hbe⟩ := implement_filteredOp_gaussian h.isHermitian hA_half_norm hV_half
    hσ hε_pos hε_half
  have hT_bd : T ≤ 5 * Real.log (2 / η_g) / Δ := by
    have h1 : 1 / (η_g / 2) = 2 / η_g := by field_simp [hη_pos.ne']
    rw [h1] at h2T
    have hmul : Real.sqrt (Real.log (2 / η_g)) / σ =
        Real.sqrt 2 * Real.log (2 / η_g) / Δ := by
      simp only [σ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hrt : Real.sqrt (Real.log (2 / η_g)) * Real.sqrt (Real.log (2 / η_g)) =
          Real.log (2 / η_g) := Real.mul_self_sqrt hlog_pos.le
      field_simp [hΔ.ne', (Real.sqrt_pos.mpr hlog_pos).ne']
      nlinarith
    have h2T' : 2 * T ≤ 6 * Real.sqrt 2 * Real.log (2 / η_g) / Δ := by
      calc
        2 * T ≤ 6 * Real.sqrt (Real.log (2 / η_g)) / σ := h2T
        _ = 6 * (Real.sqrt (Real.log (2 / η_g)) / σ) := by ring
        _ = 6 * (Real.sqrt 2 * Real.log (2 / η_g) / Δ) := by rw [hmul]
        _ = 6 * Real.sqrt 2 * Real.log (2 / η_g) / Δ := by ring
    have h3rt2 : 3 * Real.sqrt 2 ≤ 5 := by
      have hsq : (3 * Real.sqrt 2) ^ 2 ≤ 5 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hdiv_nn : 0 ≤ Real.log (2 / η_g) / Δ := div_nonneg hlog_pos.le hΔ.le
    have h6eq : 6 * Real.sqrt 2 * Real.log (2 / η_g) / Δ =
        2 * (3 * Real.sqrt 2 * (Real.log (2 / η_g) / Δ)) := by ring
    calc
      T ≤ 3 * Real.sqrt 2 * (Real.log (2 / η_g) / Δ) := by linarith
      _ ≤ 5 * (Real.log (2 / η_g) / Δ) := mul_le_mul_of_nonneg_right h3rt2 hdiv_nn
      _ = 5 * Real.log (2 / η_g) / Δ := by ring
  refine ⟨σ, T, k, hσ, hT, hT_bd, ?_⟩
  let hZ := riemannSumWeight_pos_of_pos (gaussianFilter_pos hσ) hT k
  let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
  -- Step 1: `‖topLeftBlock U_lcu - Â_{f}‖ ≤ η_g / 2`.
  have htl_eq : topLeftBlock (evalCircuit H V_A
      (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀ =
      topLeftBlock (lcuBlockEncoding H (evalCircuit H V_A halfHermCircuit)
        (gaussianFilter σ) T k) (t0, ((false, false), b₀)) := by
    rw [(evalCircuit_lcuCircuit_spec h.isHermitian hA hVA (gaussianFilter_nonneg hσ.le)
          hT.le hZ).2.2,
      topLeftBlock_lcuBlockEncoding (gaussianFilter_nonneg hσ.le) hT.le hZ, hhalf_spec.2.2]
  have h1 : ‖(topLeftBlock (evalCircuit H V_A
        (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ))
        a₀).toEuclideanLin ψ₀ -
      (filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀‖ ≤ η_g / 2 := by
    rw [htl_eq, ← LinearMap.sub_apply, ← map_sub, ← toEuclideanCLM_apply_eq]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (topLeftBlock (lcuBlockEncoding H (evalCircuit H V_A halfHermCircuit)
              (gaussianFilter σ) T k) (t0, ((false, false), b₀)) -
              filteredOp H A_half (gaussianFilterC σ)) ψ₀‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (topLeftBlock (lcuBlockEncoding H (evalCircuit H V_A halfHermCircuit)
              (gaussianFilter σ) T k) (t0, ((false, false), b₀)) -
              filteredOp H A_half (gaussianFilterC σ))‖ * ‖ψ₀‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm ψ₀
      _ = ‖topLeftBlock (lcuBlockEncoding H (evalCircuit H V_A halfHermCircuit)
            (gaussianFilter σ) T k) (t0, ((false, false), b₀)) -
            filteredOp H A_half (gaussianFilterC σ)‖ * 1 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, h.norm_ground]
      _ ≤ (η_g / 2) * 1 := by gcongr; exact hbe.approx
      _ = η_g / 2 := mul_one _
  -- Step 2: `‖Â_f ψ₀ - ((1/2) ⟨ψ₀|A|ψ₀⟩) ψ₀‖ ≤ η_g / 2` via `almost_block_diagonal_gaussian`.
  obtain ⟨A_perp, _, hAp0, _, hbd⟩ := almost_block_diagonal_gaussian h hA_half hA_half_norm hσ
  have hexp_eq : Real.exp (-(Δ ^ 2 / (2 * σ ^ 2))) = η_g / 2 := by
    have hsq : Δ ^ 2 / (2 * σ ^ 2) = Real.log (2 / η_g) := by
      simp only [σ, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.log (2 / η_g))]
      field_simp [hΔ.ne']
    rw [hsq, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη_pos), inv_div]
  have hdiag_ψ₀ :
      (Cslib.Quantum.pureState ψ₀ * A_half * Cslib.Quantum.pureState ψ₀).toEuclideanLin ψ₀ =
      (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀ := by
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, pureState_toEuclideanLin,
      pureState_toEuclideanLin, inner_self_eq_norm_sq_to_K, h.norm_ground]
    simp only [one_pow, map_one, one_smul]
    have hinner : inner ℂ ψ₀ (A_half.toEuclideanLin ψ₀) =
        (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) := by
      simp only [A_half, map_smul, LinearMap.smul_apply, inner_smul_right]
      have hexp : inner ℂ ψ₀ (A.toEuclideanLin ψ₀) = expectation A ψ₀ := by
        rw [expectation_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          Matrix.toLpLin_apply, dotProduct_comm]
      rw [hexp, ← ofReal_expectationRe hA ψ₀, Complex.ofReal_mul]
    rw [hinner]
  have h2 : ‖(filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀ -
      (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖ ≤ η_g / 2 := by
    have hrew : (filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀ -
        (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀ =
        (filteredOp H A_half (gaussianFilterC σ) -
          Cslib.Quantum.pureState ψ₀ * A_half * Cslib.Quantum.pureState ψ₀ - A_perp).toEuclideanLin
          ψ₀ := by
      simp only [map_sub, LinearMap.sub_apply, hdiag_ψ₀, hAp0, sub_zero]
    rw [hrew, ← toEuclideanCLM_apply_eq]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) _ ψ₀‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (filteredOp H A_half (gaussianFilterC σ) -
              Cslib.Quantum.pureState ψ₀ * A_half * Cslib.Quantum.pureState ψ₀ - A_perp)‖ * ‖ψ₀‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm ψ₀
      _ = ‖filteredOp H A_half (gaussianFilterC σ) -
            Cslib.Quantum.pureState ψ₀ * A_half * Cslib.Quantum.pureState ψ₀ - A_perp‖ * 1 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, h.norm_ground]
      _ ≤ (η_g / 2) * 1 := by gcongr; rwa [← hexp_eq]
      _ = η_g / 2 := mul_one _
  let U_lcu_tl := topLeftBlock (evalCircuit H V_A
    (lcuCircuit (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ)) a₀
  calc
    ‖U_lcu_tl.toEuclideanLin ψ₀ - (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖
      = ‖(U_lcu_tl.toEuclideanLin ψ₀ -
            (filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀) +
          ((filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀ -
            (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀)‖ := by abel_nf
    _ ≤ ‖U_lcu_tl.toEuclideanLin ψ₀ -
            (filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀‖ +
          ‖(filteredOp H A_half (gaussianFilterC σ)).toEuclideanLin ψ₀ -
            (((1 / 2 : ℝ) * expectationRe A ψ₀ : ℝ) : ℂ) • ψ₀‖ := norm_add_le _ _
    _ ≤ η_g / 2 + η_g / 2 := add_le_add h1 h2
    _ = η_g := by ring

/-- Shared parameter bundle for Algorithms 1 and 2: chooses `K₁, K₂, M₂, η` for `ε, δ ∈ (0, 1/2]`
satisfying every hypothesis of `catalytic_tomography_from_lcu` plus explicit asymptotic bounds. -/
theorem catalytic_params_spec {ε δ : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let K₁ : ℕ := ⌈16 * Real.log (16 / δ)⌉₊ + 1
    let K₂ : ℕ := ⌈8 * Real.log (2 / δ)⌉₊ + 1
    let M₂ : ℕ := ⌈8 * Real.pi / ε⌉₊ + 1
    let η : ℝ := δ / (4 * (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)))
    1 ≤ M₂ ∧
    16 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ) ≤ ε ∧
    4 * Real.exp (-(K₁ : ℝ) / 16) ≤ δ / 4 ∧
    Real.exp (-(K₂ : ℝ) / 8) ≤ δ / 2 ∧
    0 < η ∧ η ≤ 1 / 4 ∧
    (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) * η ≤ δ / 4 ∧
    (208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ)) ≤
      catalyticCallsConst * (Real.log (1 / δ) / ε) ∧
    Real.log (4 / η) ≤ 22 * (Real.log (1 / δ) + Real.log (1 / ε)) := by
  intro K₁ K₂ M₂ η
  have hlog2_le_δ : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
  have hlog2_le_ε : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
  have hlogδ_ge : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by linarith [Real.log_two_gt_d9]
  have hlogε_ge : (1 / 2 : ℝ) ≤ Real.log (1 / ε) := by linarith [Real.log_two_gt_d9]
  have hM₂_ge1 : 1 ≤ M₂ := by omega
  have hM₂_prec : 16 * Real.pi / ((2 * M₂ + 1 : ℕ) : ℝ) ≤ ε := by
    have hceil : 8 * Real.pi / ε ≤ (⌈8 * Real.pi / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 16 * Real.pi / ε = 2 * (8 * Real.pi / ε) := by ring
    have hN : 16 * Real.pi / ε ≤ ((2 * M₂ + 1 : ℕ) : ℝ) := by
      simp only [M₂]; push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp hN
    linarith
  have hK₁_exp : 4 * Real.exp (-(K₁ : ℝ) / 16) ≤ δ / 4 := by
    have hceil : 16 * Real.log (16 / δ) ≤ (K₁ : ℝ) := by
      have := Nat.le_ceil (16 * Real.log (16 / δ))
      simp only [K₁]; push_cast; linarith
    have hle : Real.exp (-(K₁ : ℝ) / 16) ≤ δ / 16 := by
      have h1 := Real.exp_le_exp.mpr (by linarith : -(K₁ : ℝ) / 16 ≤ -Real.log (16 / δ))
      rwa [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ), inv_div] at h1
    linarith
  have hK₂_exp : Real.exp (-(K₂ : ℝ) / 8) ≤ δ / 2 := by
    have hceil : 8 * Real.log (2 / δ) ≤ (K₂ : ℝ) := by
      have := Nat.le_ceil (8 * Real.log (2 / δ))
      simp only [K₂]; push_cast; linarith
    have h1 := Real.exp_le_exp.mpr (by linarith : -(K₂ : ℝ) / 8 ≤ -Real.log (2 / δ))
    rwa [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ), inv_div] at h1
  have hNerr_ge : (832 : ℝ) ≤ 832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ) := by
    have hK1_1 : (1 : ℝ) ≤ (K₁ : ℝ) := by simp only [K₁]; push_cast; linarith
    have hnn : 0 ≤ 16 * (K₂ : ℝ) * (M₂ : ℝ) := by positivity
    linarith
  have hNerr_pos : 0 < 832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ) := by linarith
  have hη_pos : 0 < η := div_pos hδ (by linarith)
  have hη_le : η ≤ 1 / 4 := by
    rw [show η = δ / (4 * (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ))) from rfl,
      div_le_iff₀ (by linarith)]
    linarith
  have hη_small : (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) * η ≤ δ / 4 := by
    have hne : 832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ) ≠ 0 := hNerr_pos.ne'
    have heq : (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) * η = δ / 4 := by
      simp only [η]; field_simp [hne]
    linarith
  have hK₁_ub : (K₁ : ℝ) ≤ 84 * Real.log (1 / δ) := by
    have hlog16 : Real.log (16 / δ) = 4 * Real.log 2 + Real.log (1 / δ) := by
      rw [Real.log_div (by norm_num) hδ.ne', one_div, Real.log_inv,
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast; ring
    have hlt := Nat.ceil_lt_add_one (a := 16 * Real.log (16 / δ)) (by linarith [Real.log_two_gt_d9])
    simp only [K₁]; push_cast; linarith
  have hK₂_ub : (K₂ : ℝ) ≤ 20 * Real.log (1 / δ) := by
    have hlog2d : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
      rw [Real.log_div (by norm_num) hδ.ne', one_div, Real.log_inv]; ring
    have hlt := Nat.ceil_lt_add_one (a := 8 * Real.log (2 / δ)) (by linarith [Real.log_two_gt_d9])
    simp only [K₂]; push_cast; linarith
  have hM₂_ub : (M₂ : ℝ) ≤ 33 / ε := by
    have hlt := Nat.ceil_lt_add_one (a := 8 * Real.pi / ε) (by positivity)
    have h2 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
    have hpi : 8 * Real.pi / ε ≤ 32 / ε :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hε.le
    have h33 : 32 / ε + 1 / ε = 33 / ε := by ring
    simp only [M₂]; push_cast; linarith
  have hcalls_ub : 208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ) ≤
      catalyticCallsConst * (Real.log (1 / δ) / ε) := by
    have h1 : 208 * (K₁ : ℝ) ≤ 8736 * (Real.log (1 / δ) / ε) := by
      have h2 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
      have hle : Real.log (1 / δ) ≤ (1 / 2 : ℝ) * (Real.log (1 / δ) / ε) := by
        have hm := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ Real.log (1 / δ))
        have hmul_eq : Real.log (1 / δ) * (1 / ε) = Real.log (1 / δ) / ε := by ring
        linarith
      linarith
    have h2 : 8 * (K₂ : ℝ) * (M₂ : ℝ) ≤ 5280 * (Real.log (1 / δ) / ε) := by
      calc
        8 * (K₂ : ℝ) * (M₂ : ℝ) ≤ 8 * (20 * Real.log (1 / δ)) * (33 / ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK₂_ub (by norm_num)) hM₂_ub
            (Nat.cast_nonneg _) (by positivity)
        _ = 5280 * (Real.log (1 / δ) / ε) := by ring
    unfold catalyticCallsConst
    have hpos : 0 ≤ Real.log (1 / δ) / ε := by positivity
    linarith
  have hlog_η : Real.log (4 / η) ≤ 22 * (Real.log (1 / δ) + Real.log (1 / ε)) := by
    have h4η_eq : 4 / η = 16 * (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) / δ := by
      simp only [η]; field_simp [hδ.ne', hNerr_pos.ne']; ring
    have hNerr_ub : 832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ) ≤
        4 * (catalyticCallsConst * (Real.log (1 / δ) / ε)) := by
      have hnn : 0 ≤ 16 * (K₂ : ℝ) * (M₂ : ℝ) := by positivity
      linarith
    have hlog_le_inv : Real.log (1 / δ) ≤ 1 / δ := by
      linarith [Real.log_le_sub_one_of_pos (div_pos zero_lt_one hδ)]
    have h4η_ub : 4 / η ≤ (2 ^ 20 : ℝ) * ((1 / δ) ^ 2 * (1 / ε)) := by
      rw [h4η_eq]
      calc
        16 * (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)) / δ
          ≤ 16 * (4 * (catalyticCallsConst * (Real.log (1 / δ) / ε))) / δ := by
              gcongr
        _ ≤ 16 * (4 * (catalyticCallsConst * ((1 / δ) / ε))) / δ := by
              have hc := catalyticCallsConst_pos
              gcongr
        _ = (64 * catalyticCallsConst) * ((1 / δ) ^ 2 * (1 / ε)) := by ring
        _ ≤ (2 ^ 20 : ℝ) * ((1 / δ) ^ 2 * (1 / ε)) := by
              have hnum : 64 * catalyticCallsConst ≤ (2 ^ 20 : ℝ) := by
                unfold catalyticCallsConst; norm_num
              gcongr
    have hlog_le := Real.log_le_log (div_pos (by norm_num) hη_pos) h4η_ub
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith
  exact ⟨hM₂_ge1, hM₂_prec, hK₁_exp, hK₂_exp, hη_pos, hη_le, hη_small, hcalls_ub, hlog_η⟩

/-- **Algorithm 1 (`alg:main`, Catalytic ground state tomography)** (`main.tex:359–367`):
given one copy of the `Δ`-gapped ground state `|ψ₀⟩` (`Δ > 0`) of a Hamiltonian `H`, a Hermitian
observable `A` with `‖A‖ ≤ 1` accessed via an exact block-encoding `V_A`, and precision/disturbance
parameters `ε, δ ∈ (0, 1/2]`, there is an explicit query circuit `circ` and classical postprocessing
estimator `est` that:
* makes at most `catalyticCallsConst * (log(1 / δ) / ε)` calls to `V_A / V_Aᴴ`,
* uses at most `catalyticTimeConst * (log(1 / δ) * (log(1 / δ) + log(1 / ε)) / (Δ * ε))`
  controlled Heisenberg evolution time under `H`,
* leaves the ground-state register within `δ` of `|ψ₀⟩⟨ψ₀|` in trace distance, and
* estimates `⟨ψ₀ | A | ψ₀⟩` to additive precision `ε` with probability at least `1 - δ`. -/
theorem catalytic_ground_state_tomography {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {ψ₀ : EuclideanSpace ℂ ι} {Δ ε δ : ℝ}
    (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ)
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (circ : List (CatalyticStep β α ι)) (a_init : α × β) (est : α × β → ℝ),
      (circuitBlockEncodingCalls circ : ℝ) ≤
        catalyticCallsConst * (Real.log (1 / δ) / ε) ∧
      circuitEvolutionTime circ ≤
        catalyticTimeConst *
          (Real.log (1 / δ) * (Real.log (1 / δ) + Real.log (1 / ε)) / (Δ * ε)) ∧
      (let Φ_final := (evalCircuit H V_A circ).toEuclideanLin
          (Cslib.Quantum.prodState (Cslib.Quantum.ket a_init) ψ₀)
       Cslib.Quantum.traceDistance
           (Cslib.Quantum.partialTraceLeft (Cslib.Quantum.pureState Φ_final))
           (Cslib.Quantum.pureState ψ₀) ≤ δ ∧
       let _ := Classical.decPred (fun p : α × β ↦ |est p - expectationRe A ψ₀| ≤ ε)
       1 - δ ≤ ∑ p : α × β with |est p - expectationRe A ψ₀| ≤ ε,
         compBasisProb Φ_final p) := by
  let K₁ : ℕ := ⌈16 * Real.log (16 / δ)⌉₊ + 1
  let K₂ : ℕ := ⌈8 * Real.log (2 / δ)⌉₊ + 1
  let M₂ : ℕ := ⌈8 * Real.pi / ε⌉₊ + 1
  let _ : DecidableEq (Fin K₁ → Fin 27) := inferInstance
  let _ : DecidableEq (Fin K₂ → Fin (2 * M₂ + 1)) := inferInstance
  let η : ℝ := δ / (4 * (832 * (K₁ : ℝ) + 16 * (K₂ : ℝ) * (M₂ : ℝ)))
  obtain ⟨hM₂, hM₂_prec, hK₁, hK₂, hη_pos, hη_le, hη_small, hcalls_ub, hlog_η⟩ :=
    catalytic_params_spec hε hε_half hδ hδ_half
  obtain ⟨σ, T, k, hσ, hT, hT_bd, hwalk_approx⟩ :=
    gaussian_lcu_ground_approx h hΔ hA hAnorm hVA hη_pos (by linarith)
  let hZ := riemannSumWeight_pos_of_pos (gaussianFilter_pos hσ) hT k
  let cW := walkCircuit (ι := ι) b₀ (gaussianFilter σ) T k (gaussianFilter_nonneg hσ.le) hT.le hZ
  let circ := catalyticCircuit K₁ K₂ M₂ cW
  let α_full := (Fin K₂ → Fin (2 * M₂ + 1)) ×
    (Bool × ((Fin K₁ → Fin 27) × (Fin (2 ^ k) × (Bool × Bool))))
  let _ : DecidableEq α_full := inferInstance
  let a_init : α_full × β :=
    (((fun _ ↦ ⟨0, Nat.succ_pos _⟩),
      (false, ((fun _ ↦ ⟨0, by norm_num⟩),
        (⟨0, pow_pos (by norm_num) k⟩, (false, false))))), b₀)
  let est : α_full × β → ℝ := fun p ↦ finePhaseEstimator M₂ p.1.1
  obtain ⟨hcalls_eq, htime_le, htd, hprob⟩ :=
    catalytic_tomography_from_lcu h.isHermitian hA hAnorm hVA h.norm_ground
      (gaussianFilter_nonneg hσ.le) hT.le hZ hδ hM₂ hM₂_prec hK₁ hK₂ hη_pos.le hη_le
      hη_small hwalk_approx
  refine ⟨α_full, inferInstance, inferInstance, circ, a_init, est, ?_, ?_, htd, hprob⟩
  · have hcast : (circuitBlockEncodingCalls circ : ℝ) =
        208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ) := by
      exact_mod_cast hcalls_eq
    rw [hcast]
    exact hcalls_ub
  · have hlog2_le : Real.log (2 / η) ≤ Real.log (4 / η) :=
      Real.log_le_log (div_pos (by norm_num) hη_pos)
        (div_le_div_of_nonneg_right (by norm_num) hη_pos.le)
    change T ≤ 5 * Real.log (2 / η) / Δ at hT_bd
    change Real.log (4 / η) ≤ 22 * (Real.log (1 / δ) + Real.log (1 / ε)) at hlog_η
    have hT_ub : T ≤ 110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ := by
      have h1 : 5 * Real.log (2 / η) / Δ ≤ 5 * (22 * (Real.log (1 / δ) + Real.log (1 / ε))) / Δ :=
        div_le_div_of_nonneg_right (by linarith) hΔ.le
      have h5 : 5 * (22 * (Real.log (1 / δ) + Real.log (1 / ε))) / Δ =
          110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ := by ring
      linarith
    have hnn1 : 0 ≤ 208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ) := by positivity
    have hlogδ_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    have hlogε_nn : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε).mpr (by linarith))
    calc
      circuitEvolutionTime circ
        ≤ (208 * (K₁ : ℝ) + 8 * (K₂ : ℝ) * (M₂ : ℝ)) * T := htime_le
      _ ≤ (catalyticCallsConst * (Real.log (1 / δ) / ε)) *
            (110 * (Real.log (1 / δ) + Real.log (1 / ε)) / Δ) :=
          mul_le_mul hcalls_ub hT_ub hT.le
            (mul_nonneg catalyticCallsConst_pos.le (div_nonneg hlogδ_nn hε.le))
      _ = catalyticTimeConst *
            (Real.log (1 / δ) * (Real.log (1 / δ) + Real.log (1 / ε)) / (Δ * ε)) := by
          unfold catalyticCallsConst catalyticTimeConst; ring

end Algorithm1

end Papers.arxiv_2512_10247
