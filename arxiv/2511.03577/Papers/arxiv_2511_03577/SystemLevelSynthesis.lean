module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Antoine Girard, Thiago
   Alves Lima, "Exploiting Over-Approximation Errors as Preview Information for Nonlinear
   Control", arXiv:2511.03577, https://arxiv.org/abs/2511.03577. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SystemLevelSynthesis
public import Papers.arxiv_2511_03577.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-!
# Synthesizing Informed Policies via Finite-Horizon System Level Synthesis

Augmented state-error dynamics, finite-horizon block extraction, memoryful causal linear
controllers, finite-horizon System Level Synthesis (SLS) parameterization on canonical
`PaperLib` SLS operators, the Case-1 converse counterexample and sharp repairs for Theorem 6,
and the convex small-gain contractivity characterization on diagonal response blocks (Theorem 7).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2511.03577».augmentedDynamics`,
  `Papers.«arxiv-2511.03577».augmented_closedLoop_iff`:
  Augmented state-error transition `(17)` and reduction to state feedback.
* `Papers.«arxiv-2511.03577».slsAugA`, `Papers.«arxiv-2511.03577».slsAugB`,
  `Papers.«arxiv-2511.03577».slsAugD`, `Papers.«arxiv-2511.03577».sls_augmented_step`: Augmented
  linear system matrices `(18)`–`(19)`.
* `Papers.«arxiv-2511.03577».horizonBlock`, `Papers.«arxiv-2511.03577».stateGainColumns`,
  `Papers.«arxiv-2511.03577».errorGainColumns`, `Papers.«arxiv-2511.03577».causalFeedback_eq_sum`:
  Horizon block extraction and memoryful control law `(19a)` (`\label{eq:linearPolicyMemory}`).
* `Papers.«arxiv-2511.03577».thm_sls_synthesis`, `Papers.«arxiv-2511.03577».thm_sls_analysis`:
  Synthesis and analysis directions of Theorem 6 instantiated via `PaperLib` SLS operators.
* `Papers.«arxiv-2511.03577».thm_sls_full_disturbance_iff`,
  `Papers.«arxiv-2511.03577».thm_sls_converse_counterexample`,
  `Papers.«arxiv-2511.03577».sls_restricted_converse_on_range_D`: Full-disturbance sharp
  equivalence, concrete horizon-`1` counterexample to the $\mathcal{D}$-restricted literal
  converse of Theorem 6, and range-restricted affine identity on $\mathrm{im}(\mathcal{D})$.
* `Papers.«arxiv-2511.03577».thm_sls_contractivity`,
  `Papers.«arxiv-2511.03577».thm_sls_contractivity_norm_lt_iff`,
  `Papers.«arxiv-2511.03577».lipschitzWith_stage_errorFeedback`: Diagonal block equality and
  small-gain contractivity equivalence (Theorem 7).

## Source correspondence

* Equation `(17)` (`\label{eq:augmentedSystem}`), Equations `(18)`–`(22)`
  (`\label{eq:sls:augmentedSystem}`, `\label{eq:linearPolicyMemory}`, `\label{eq:sls:response}`,
  `\label{eq:sls:slc}`), Theorem 6 (`\cite[Theorem~2.1]{anderson2019system}`), and Theorem 7
  (`\label{thm:sls:contractivity}`), Section V (`main.tex:342-421`). See
  `README.md#formalization-notes` for the Theorem 6 restricted-disturbance precision note and
  sharp repairs (`thm_sls_full_disturbance_iff` and `sls_restricted_converse_on_range_D`).
-/

public section

namespace Papers.arxiv_2511_03577

open Matrix

section AugmentedSystem

variable {nx nu : ℕ}

/-- Augmented state-error dynamics `(17)` (`\label{eq:augmentedSystem}`):
$F_{\mathrm{aug}}((x, \bar{e}), u, \tilde{e}) = (F(x, u, \bar{e}), \tilde{e})$. -/
@[expose] def augmentedDynamics (fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (z : Fin nx ⊕ Fin nx → ℝ) (u : Fin nu → ℝ) (etilde : Fin nx → ℝ) :
    Fin nx ⊕ Fin nx → ℝ :=
  Sum.elim (overApproxDynamics fhat (z ∘ Sum.inl) u (z ∘ Sum.inr)) etilde

@[simp]
theorem augmentedDynamics_apply_elim (fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x ebar : Fin nx → ℝ) (u : Fin nu → ℝ) (etilde : Fin nx → ℝ) :
    augmentedDynamics fhat (Sum.elim x ebar) u etilde =
      Sum.elim (overApproxDynamics fhat x u ebar) etilde :=
  rfl

/-- **Section V augmented reduction (`main.tex:342-346`)**: an augmented state-feedback policy
$\pi_{\mathrm{aug}}(z_t)$ induces the informed policy
$\pi(x_t, \bar{e}_t) = \pi_{\mathrm{aug}}(x_t, \bar{e}_t)$ with identical closed-loop evolution. -/
theorem augmented_closedLoop_iff (fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (πaug : (Fin nx ⊕ Fin nx → ℝ) → (Fin nu → ℝ))
    (x ebar xNext ebarNext : Fin nx → ℝ) :
    Sum.elim xNext ebarNext =
        augmentedDynamics fhat (Sum.elim x ebar)
          (πaug (Sum.elim x ebar)) ebarNext ↔
      xNext = overApproxDynamics fhat x (πaug (Sum.elim x ebar)) ebar := by
  rw [augmentedDynamics_apply_elim]
  constructor
  · intro h
    ext i
    exact congrFun h (Sum.inl i)
  · intro h
    ext i
    rcases i with i₁ | i₂
    · exact congrFun h i₁
    · rfl

/-- Augmented state matrix $\tilde{A} = \begin{bmatrix} A & I \\ 0 & 0 \end{bmatrix}$ in `(18)`. -/
@[expose] def slsAugA (A : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx ⊕ Fin nx) (Fin nx ⊕ Fin nx) ℝ :=
  Matrix.fromBlocks A 1 0 0

/-- Augmented input matrix $\tilde{B} = \begin{bmatrix} B \\ 0 \end{bmatrix}$ in `(18)`. -/
@[expose] def slsAugB (B : Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin nx ⊕ Fin nx) (Fin nu) ℝ :=
  Matrix.of fun i j ↦ Sum.casesOn i (fun i₁ ↦ B i₁ j) (fun _ ↦ 0)

/-- Augmented disturbance matrix $\tilde{D} = \begin{bmatrix} 0 \\ I \end{bmatrix}$ in `(18)`. -/
@[expose] def slsAugD (nx : ℕ) :
    Matrix (Fin nx ⊕ Fin nx) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ Sum.casesOn i (fun _ ↦ 0) (fun i₂ ↦ if i₂ = j then 1 else 0)

@[simp]
theorem slsAugA_mulVec_elim (A : Matrix (Fin nx) (Fin nx) ℝ) (x ebar : Fin nx → ℝ) :
    slsAugA A *ᵥ Sum.elim x ebar = Sum.elim (A *ᵥ x + ebar) 0 := by
  ext i
  rcases i with i₁ | i₂
  · simp [slsAugA, fromBlocks_mulVec]
  · simp [slsAugA, fromBlocks_mulVec]

@[simp]
theorem slsAugB_mulVec (B : Matrix (Fin nx) (Fin nu) ℝ) (u : Fin nu → ℝ) :
    slsAugB B *ᵥ u = Sum.elim (B *ᵥ u) 0 := by
  ext i
  rcases i with i₁ | i₂
  · simp [slsAugB, mulVec, dotProduct]
  · simp [slsAugB, mulVec, dotProduct]

@[simp]
theorem slsAugD_mulVec (etilde : Fin nx → ℝ) :
    slsAugD nx *ᵥ etilde = Sum.elim (0 : Fin nx → ℝ) etilde := by
  ext i
  rcases i with i₁ | i₂
  · simp [slsAugD, mulVec, dotProduct]
  · simp [slsAugD, mulVec, dotProduct]

/-- Augmented LTI step equation `(19)`:
$\tilde{A} z_t + \tilde{B} u_t + \tilde{D} \tilde{e}_t =
(A x_t + B u_t + \bar{e}_t, \tilde{e}_t)$. -/
theorem sls_augmented_step (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x ebar etilde : Fin nx → ℝ) (u : Fin nu → ℝ) :
    slsAugA A *ᵥ Sum.elim x ebar + slsAugB B *ᵥ u + slsAugD nx *ᵥ etilde =
      Sum.elim (A *ᵥ x + B *ᵥ u + ebar) etilde := by
  rw [slsAugA_mulVec_elim, slsAugB_mulVec, slsAugD_mulVec]
  ext i
  rcases i with i₁ | i₂
  · simp [add_right_comm]
  · simp

end AugmentedSystem

section HorizonBlockMatrices

variable {T : ℕ} {α β γ : Type*}

/-- Extract the $(t, \tau)$-block $M_{(t,\tau)} \in \mathbb{R}^{\alpha \times \beta}$ of a
horizon-indexed block matrix $M \in \mathbb{R}^{((T+1)\alpha) \times ((T+1)\beta)}$. -/
@[expose] def horizonBlock (M : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ)
    (t τ : Fin (T + 1)) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ M (t, i) (τ, j)

@[simp]
theorem horizonBlock_apply (M : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ)
    (t τ : Fin (T + 1)) (i : α) (j : β) :
    horizonBlock M t τ i j = M (t, i) (τ, j) :=
  rfl

@[simp]
theorem horizonBlock_zero (t τ : Fin (T + 1)) :
    horizonBlock (0 : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ) t τ = 0 :=
  rfl

@[simp]
theorem horizonBlock_add (M N : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ)
    (t τ : Fin (T + 1)) :
    horizonBlock (M + N) t τ = horizonBlock M t τ + horizonBlock N t τ :=
  rfl

@[simp]
theorem horizonBlock_sub (M N : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ)
    (t τ : Fin (T + 1)) :
    horizonBlock (M - N) t τ = horizonBlock M t τ - horizonBlock N t τ :=
  rfl

@[simp]
theorem horizonBlock_one [DecidableEq α] (t τ : Fin (T + 1)) :
    horizonBlock (1 : Matrix (Fin (T + 1) × α) (Fin (T + 1) × α) ℝ) t τ =
      if t = τ then 1 else 0 := by
  ext i j
  by_cases ht : t = τ
  · subst ht
    simp [Matrix.one_apply]
  · simp [ht]

theorem horizonBlock_mul [Fintype β]
    (M : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ)
    (N : Matrix (Fin (T + 1) × β) (Fin (T + 1) × γ) ℝ)
    (t τ : Fin (T + 1)) :
    horizonBlock (M * N) t τ = ∑ s : Fin (T + 1), horizonBlock M t s * horizonBlock N s τ := by
  ext i j
  simp only [horizonBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem horizonBlock_mul_diag [Fintype β]
    {M : Matrix (Fin (T + 1) × α) (Fin (T + 1) × β) ℝ}
    {N : Matrix (Fin (T + 1) × β) (Fin (T + 1) × γ) ℝ}
    (hM : M.IsBlockLowerTriangular) (hN : N.IsBlockLowerTriangular)
    (t : Fin (T + 1)) :
    horizonBlock (M * N) t t = horizonBlock M t t * horizonBlock N t t := by
  rw [horizonBlock_mul]
  refine Finset.sum_eq_single t ?_ (fun h ↦ absurd (Finset.mem_univ t) h)
  intro s _ hst
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hN0 : horizonBlock N s t = 0 := by ext i j; exact hN s t i j hlt
    simp [hN0]
  · have hM0 : horizonBlock M t s = 0 := by ext i j; exact hM t s i j hgt
    simp [hM0]

end HorizonBlockMatrices

section MemoryfulPolicy

variable {nx nu : ℕ}

/-- Extract the state-feedback columns $(\cdot)_{:, 1:n_x}$ of a block
$M \in \mathbb{R}^{n_u \times (2n_x)}$. -/
@[expose] def stateGainColumns (M : Matrix (Fin nu) (Fin nx ⊕ Fin nx) ℝ) :
    Matrix (Fin nu) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ M i (Sum.inl j)

@[simp]
theorem stateGainColumns_apply (M : Matrix (Fin nu) (Fin nx ⊕ Fin nx) ℝ) (i : Fin nu) (j : Fin nx) :
    stateGainColumns M i j = M i (Sum.inl j) :=
  rfl

/-- Extract the error-feedback columns $(\cdot)_{:, n_x+1:2n_x}$ of a block
$M \in \mathbb{R}^{n_u \times (2n_x)}$. -/
@[expose] def errorGainColumns (M : Matrix (Fin nu) (Fin nx ⊕ Fin nx) ℝ) :
    Matrix (Fin nu) (Fin nx) ℝ :=
  Matrix.of fun i j ↦ M i (Sum.inr j)

@[simp]
theorem errorGainColumns_apply (M : Matrix (Fin nu) (Fin nx ⊕ Fin nx) ℝ) (i : Fin nu) (j : Fin nx) :
    errorGainColumns M i j = M i (Sum.inr j) :=
  rfl

/-- Memoryful causal linear control law (`\label{eq:linearPolicyMemory}`, `main.tex:370`):
for any block-lower-triangular $K^{\mathrm{z}}$,
$(K^{\mathrm{z}} \mathbf{z})_t = \sum_{\tau \le t} (K_{(t,\tau)}^{\mathrm{x}} x_\tau +
K_{(t,\tau)}^{\mathrm{e}} \bar{e}_\tau)$. -/
theorem causalFeedback_eq_sum {T : ℕ}
    {Kz : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (hKz : Kz.IsBlockLowerTriangular)
    (x ebar : Fin (T + 1) → Fin nx → ℝ) (t : Fin (T + 1)) (i : Fin nu) :
    (Kz *ᵥ Matrix.stackVec (fun τ ↦ Sum.elim (x τ) (ebar τ))) (t, i) =
      (∑ τ ∈ Finset.univ.filter (· ≤ t),
        (stateGainColumns (horizonBlock Kz t τ) *ᵥ x τ +
          errorGainColumns (horizonBlock Kz t τ) *ᵥ ebar τ)) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Matrix.stackVec_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.add_apply,
    stateGainColumns_apply, errorGainColumns_apply, horizonBlock_apply]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hτ ↦ ?_
  have hlt : t < τ := lt_of_not_ge (by simpa using hτ)
  simp [hKz t τ i _ hlt]

end MemoryfulPolicy

section SystemLevelSynthesis

variable {nx nu : ℕ}

/-- Alias for `Matrix.IsSLSAchievable` specialized to the augmented linear system `(18)`–`(21)`. -/
abbrev IsSlsResponsePair (T : ℕ) (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ)
    (PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ)
    (PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ) : Prop :=
  Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU

/-- **Theorem 6 (SLS Synthesis Direction, `main.tex:395-406`, cf. Anderson et al. 2019
Theorem 2.1)**: if $(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$ is SLS-achievable for
$(\tilde{A}, \tilde{B})$, then $\Phi^{\mathrm{z}}$ is invertible,
$K^{\mathrm{z}} = \Phi^{\mathrm{u}}(\Phi^{\mathrm{z}})^{-1}$ is block-lower-triangular, and
$(\mathbf{z}, \mathbf{u}) = (\Phi^{\mathrm{z}}\mathcal{D}\tilde{\mathbf{e}},
\Phi^{\mathrm{u}}\mathcal{D}\tilde{\mathbf{e}})$ solves `(19)` with
$\mathbf{u} = K^{\mathrm{z}}\mathbf{z}$. -/
theorem thm_sls_synthesis {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (h : Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU) :
    IsUnit PhiZ ∧
      (PhiU * PhiZ⁻¹).IsBlockLowerTriangular ∧
      ∀ (z0 : Fin nx ⊕ Fin nx → ℝ) (etilde : Fin T → Fin nx → ℝ),
        let d := Matrix.disturbanceInputLift T (slsAugD nx) *ᵥ
          Sum.elim z0 (Matrix.stackVec etilde)
        let zVec := PhiZ *ᵥ d
        let uVec := PhiU *ᵥ d
        uVec = (PhiU * PhiZ⁻¹) *ᵥ zVec ∧
          (fun i ↦ zVec (0, i)) = z0 ∧
          ∀ t : Fin T,
            (fun i ↦ zVec (t.succ, i)) =
              slsAugA A *ᵥ (fun i ↦ zVec (t.castSucc, i)) +
                slsAugB B *ᵥ (fun i ↦ uVec (t.castSucc, i)) +
                slsAugD nx *ᵥ etilde t :=
  Matrix.sls_feedback_of_achievable T (slsAugA A) (slsAugB B) (slsAugD nx) h

/-- **Theorem 6 (SLS Analysis Direction, `main.tex:395-406`, cf. Anderson et al. 2019
Theorem 2.1)**: for any causal (block-lower-triangular) controller $K^{\mathrm{z}}$, the
closed-loop response matrices
$\Phi^{\mathrm{z}} = (I - \mathcal{Z}(\mathcal{A} + \mathcal{B}K^{\mathrm{z}}))^{-1}$ and
$\Phi^{\mathrm{u}} = K^{\mathrm{z}}\Phi^{\mathrm{z}}$ are SLS-achievable, satisfy
$K^{\mathrm{z}} = \Phi^{\mathrm{u}}(\Phi^{\mathrm{z}})^{-1}$, and realize `(19)`–`(20)`. -/
theorem thm_sls_analysis {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {Kz : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (hKz : Kz.IsBlockLowerTriangular) :
    let PhiZ := Matrix.slsStateResponse T (slsAugA A) (slsAugB B) Kz
    let PhiU := Matrix.slsInputResponse T (slsAugA A) (slsAugB B) Kz
    Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU ∧
      Kz = PhiU * PhiZ⁻¹ ∧
      ∀ (z : Fin (T + 1) → Fin nx ⊕ Fin nx → ℝ)
        (u : Fin (T + 1) → Fin nu → ℝ)
        (etilde : Fin T → Fin nx → ℝ),
        (∀ t : Fin T,
          z t.succ = slsAugA A *ᵥ z t.castSucc + slsAugB B *ᵥ u t.castSucc +
            slsAugD nx *ᵥ etilde t) →
        Matrix.stackVec u = Kz *ᵥ Matrix.stackVec z →
        Matrix.stackVec z =
          PhiZ *ᵥ (Matrix.disturbanceInputLift T (slsAugD nx) *ᵥ
            Sum.elim (z 0) (Matrix.stackVec etilde)) ∧
        Matrix.stackVec u =
          PhiU *ᵥ (Matrix.disturbanceInputLift T (slsAugD nx) *ᵥ
            Sum.elim (z 0) (Matrix.stackVec etilde)) := by
  dsimp only
  rcases Matrix.sls_achievable_of_feedback T (slsAugA A) (slsAugB B) (slsAugD nx) hKz with
    ⟨hach, htraj⟩
  have hu : IsUnit (Matrix.slsStateResponse T (slsAugA A) (slsAugB B) Kz) :=
    (Matrix.sls_feedback_of_achievable T (slsAugA A) (slsAugB B) (slsAugD nx) hach).1
  have hdet : IsUnit (Matrix.slsStateResponse T (slsAugA A) (slsAugB B) Kz).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hKz_eq :
      Kz = Matrix.slsInputResponse T (slsAugA A) (slsAugB B) Kz *
        (Matrix.slsStateResponse T (slsAugA A) (slsAugB B) Kz)⁻¹ := by
    rw [Matrix.slsInputResponse_def, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one]
  exact ⟨hach, hKz_eq, htraj⟩

/-- **Sharp Repair A for Theorem 6 (cf. Anderson et al. 2019 Theorem 2.1)**: when the closed-loop
response is tested against arbitrary full-space perturbations
$\mathbf{w} \in \mathbb{R}^{(T+1) \cdot 2n_x}$, realizability by a causal controller
$K^{\mathrm{z}}$ is equivalent to SLS achievability `(21)`. -/
theorem thm_sls_full_disturbance_iff {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ} :
    (∃ Kz : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ,
      Kz.IsBlockLowerTriangular ∧
      ∀ w : Fin (T + 1) × (Fin nx ⊕ Fin nx) → ℝ,
        let zVec := PhiZ *ᵥ w
        let uVec := PhiU *ᵥ w
        uVec = Kz *ᵥ zVec ∧
          (1 - Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ *
            Matrix.perfLiftMatrix T (slsAugA A)) *ᵥ zVec -
            Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ *ᵥ
              (Matrix.perfLiftMatrix T (slsAugB B) *ᵥ uVec) = w) ↔
      Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU := by
  set Z := Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ
  set Ab := Matrix.perfLiftMatrix T (slsAugA A)
  set Bb := Matrix.perfLiftMatrix T (slsAugB B)
  constructor
  · rintro ⟨Kz, hKz, hw⟩
    have hPhiU_eq : PhiU = Kz * PhiZ := by
      ext p q
      have hq := congrFun (hw (Pi.single q 1)).1 p
      rw [mulVec_mulVec] at hq
      simpa using hq
    have haff : (1 - Z * Ab) * PhiZ - Z * Bb * PhiU = 1 := by
      ext p q
      have hq := congrFun (hw (Pi.single q 1)).2 p
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec] at hq
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hq
    set M := 1 - Z * (Ab + Bb * Kz)
    have hMPhiZ : M * PhiZ = 1 := by
      calc
        M * PhiZ = (1 - Z * Ab) * PhiZ - Z * Bb * (Kz * PhiZ) := by
          simp only [M, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, sub_sub]
          rw [add_mul, Matrix.mul_assoc Z Ab PhiZ, Matrix.mul_assoc Z (Bb * Kz) PhiZ,
            Matrix.mul_assoc Bb Kz PhiZ, ← Matrix.mul_assoc Z Bb (Kz * PhiZ)]
        _ = (1 - Z * Ab) * PhiZ - Z * Bb * PhiU := by rw [← hPhiU_eq]
        _ = 1 := haff
    have hdetM : IsUnit M.det :=
      isUnit_iff_exists_inv.mpr ⟨PhiZ.det, by rw [← Matrix.det_mul, hMPhiZ, Matrix.det_one]⟩
    have hPhiZ_eq : PhiZ = Matrix.slsStateResponse T (slsAugA A) (slsAugB B) Kz := by
      rw [Matrix.slsStateResponse_def]
      calc
        PhiZ = 1 * PhiZ := (Matrix.one_mul _).symm
        _ = (M⁻¹ * M) * PhiZ := by rw [Matrix.nonsing_inv_mul M hdetM]
        _ = M⁻¹ * (M * PhiZ) := Matrix.mul_assoc _ _ _
        _ = M⁻¹ := by rw [hMPhiZ, Matrix.mul_one]
    have hachK :=
      (Matrix.sls_achievable_of_feedback T (slsAugA A) (slsAugB B) (slsAugD nx) hKz).1
    have hPhiZ_blt : PhiZ.IsBlockLowerTriangular := by
      rw [hPhiZ_eq]
      exact hachK.1
    have hPhiU_blt : PhiU.IsBlockLowerTriangular := by
      rw [hPhiU_eq, hPhiZ_eq]
      exact hachK.2.1
    exact ⟨hPhiZ_blt, hPhiU_blt, haff⟩
  · intro h
    rcases Matrix.sls_feedback_of_achievable T (slsAugA A) (slsAugB B) (slsAugD nx) h with
      ⟨hu, hKz, _⟩
    have hdet : IsUnit PhiZ.det := (Matrix.isUnit_iff_isUnit_det PhiZ).mp hu
    refine ⟨PhiU * PhiZ⁻¹, hKz, fun w ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · simp only [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul PhiZ hdet, Matrix.mul_one]
    · have haff := h.2.2
      calc
        (1 - Z * Ab) *ᵥ (PhiZ *ᵥ w) - Z *ᵥ (Bb *ᵥ (PhiU *ᵥ w))
          = ((1 - Z * Ab) * PhiZ - Z * Bb * PhiU) *ᵥ w := by
              simp only [sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        _ = (1 : Matrix _ _ ℝ) *ᵥ w := by rw [haff]
        _ = w := one_mulVec w

/-- **Case-1 Counterexample to the Literal Converse of Theorem 6 (`main.tex:395-406`)**:
for $T = 1$, $n_x = n_u = 1$, and $A = 0, B = 0$, row $(1, \mathrm{inl}\,0)$ of $\mathcal{D}$ is
identically zero, so adding a strictly upper-triangular entry at $((0, \mathrm{inl}\,0),
(1, \mathrm{inl}\,0))$ to $\Phi^{\mathrm{z}}$ preserves `(20)` for all $(z_0, \tilde{e}_0)$ under
$K^{\mathrm{z}} = 0$ while violating block-lower-triangularity and `(21)`. -/
theorem thm_sls_converse_counterexample :
    ∃ (PhiZ : Matrix (Fin 2 × (Fin 1 ⊕ Fin 1)) (Fin 2 × (Fin 1 ⊕ Fin 1)) ℝ)
      (PhiU : Matrix (Fin 2 × Fin 1) (Fin 2 × (Fin 1 ⊕ Fin 1)) ℝ),
      (∃ Kz : Matrix (Fin 2 × Fin 1) (Fin 2 × (Fin 1 ⊕ Fin 1)) ℝ,
        Kz.IsBlockLowerTriangular ∧
        ∀ (z0 : Fin 1 ⊕ Fin 1 → ℝ) (etilde : Fin 1 → Fin 1 → ℝ),
          let d := Matrix.disturbanceInputLift 1 (slsAugD 1) *ᵥ
            Sum.elim z0 (Matrix.stackVec etilde)
          let zVec := PhiZ *ᵥ d
          let uVec := PhiU *ᵥ d
          uVec = Kz *ᵥ zVec ∧
            (fun i ↦ zVec (0, i)) = z0 ∧
            ∀ t : Fin 1,
              (fun i ↦ zVec (t.succ, i)) =
                slsAugA (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun i ↦ zVec (t.castSucc, i)) +
                  slsAugB (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun i ↦ uVec (t.castSucc, i)) +
                  slsAugD 1 *ᵥ etilde t) ∧
      ¬ PhiZ.IsBlockLowerTriangular ∧
      ¬ Matrix.IsSLSAchievable 1
        (slsAugA (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (slsAugB (0 : Matrix (Fin 1) (Fin 1) ℝ)) PhiZ PhiU := by
  let A0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B0 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Kz0 : Matrix (Fin 2 × Fin 1) (Fin 2 × (Fin 1 ⊕ Fin 1)) ℝ := 0
  let PhiZ0 := Matrix.slsStateResponse 1 (slsAugA A0) (slsAugB B0) Kz0
  let PhiU0 := Matrix.slsInputResponse 1 (slsAugA A0) (slsAugB B0) Kz0
  let E : Matrix (Fin 2 × (Fin 1 ⊕ Fin 1)) (Fin 2 × (Fin 1 ⊕ Fin 1)) ℝ :=
    Matrix.single (0, Sum.inl 0) (1, Sum.inl 0) 1
  have hKz0 : Kz0.IsBlockLowerTriangular := Matrix.isBlockLowerTriangular_zero
  have hach0 :=
    (Matrix.sls_achievable_of_feedback 1 (slsAugA A0) (slsAugB B0) (slsAugD 1) hKz0).1
  have hfb0 :=
    (Matrix.sls_feedback_of_achievable 1 (slsAugA A0) (slsAugB B0) (slsAugD 1) hach0).2.2
  have hPhiU0_zero : PhiU0 = 0 := by
    simp [PhiU0, Matrix.slsInputResponse_def, Kz0]
  refine ⟨PhiZ0 + E, PhiU0, ⟨Kz0, hKz0, fun z0 etilde ↦ ?_⟩, ?_, ?_⟩
  · dsimp only
    set d := Matrix.disturbanceInputLift 1 (slsAugD 1) *ᵥ
      Sum.elim z0 (Matrix.stackVec etilde)
    have hd1 : d (1, Sum.inl 0) = 0 := by
      simp [d, mulVec, dotProduct, Fintype.sum_sum_type, slsAugD]
    have hEd : E *ᵥ d = 0 := by
      ext p
      simp only [E, mulVec, dotProduct, Matrix.single_apply]
      rw [Finset.sum_eq_single (1, Sum.inl 0)]
      · simp [hd1]
      · intro i _ hi
        simp [Ne.symm hi]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hzd : (PhiZ0 + E) *ᵥ d = PhiZ0 *ᵥ d := by
      rw [add_mulVec, hEd, add_zero]
    rcases hfb0 z0 etilde with ⟨_, hz0_init, hz0_step⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hPhiU0_zero, Kz0]
    · rw [hzd]
      exact hz0_init
    · intro t
      rw [hzd]
      exact hz0_step t
  · intro hblt
    have h01 := hblt 0 1 (Sum.inl 0) (Sum.inl 0) (by decide)
    have hZ01 : PhiZ0 (0, Sum.inl 0) (1, Sum.inl 0) = 0 :=
      hach0.1 0 1 (Sum.inl 0) (Sum.inl 0) (by decide)
    simp [hZ01, E] at h01
  · intro hach
    have h01 := hach.1 0 1 (Sum.inl 0) (Sum.inl 0) (by decide)
    have hZ01 : PhiZ0 (0, Sum.inl 0) (1, Sum.inl 0) = 0 :=
      hach0.1 0 1 (Sum.inl 0) (Sum.inl 0) (by decide)
    simp [hZ01, E] at h01

/-- **Sharp Repair B for Theorem 6 (Range-Restricted Affine Identity)**: if
$(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$ realizes `(19)` for all initial states $z_0$ and
error innovations $\tilde{e}_{0:T-1}$, then `(21)` holds on $\mathrm{im}(\mathcal{D})$:
$((I - \mathcal{Z}\mathcal{A})\Phi^{\mathrm{z}} -
\mathcal{Z}\mathcal{B}\Phi^{\mathrm{u}})\mathcal{D}
= \mathcal{D}$. -/
theorem sls_restricted_converse_on_range_D {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (hreal : ∀ (z0 : Fin nx ⊕ Fin nx → ℝ) (etilde : Fin T → Fin nx → ℝ),
      let d := Matrix.disturbanceInputLift T (slsAugD nx) *ᵥ
        Sum.elim z0 (Matrix.stackVec etilde)
      let zVec := PhiZ *ᵥ d
      let uVec := PhiU *ᵥ d
      (fun i ↦ zVec (0, i)) = z0 ∧
        ∀ t : Fin T,
          (fun i ↦ zVec (t.succ, i)) =
            slsAugA A *ᵥ (fun i ↦ zVec (t.castSucc, i)) +
              slsAugB B *ᵥ (fun i ↦ uVec (t.castSucc, i)) +
              slsAugD nx *ᵥ etilde t) :
    ((1 - Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ *
        Matrix.perfLiftMatrix T (slsAugA A)) * PhiZ -
      Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ *
        Matrix.perfLiftMatrix T (slsAugB B) * PhiU) *
      Matrix.disturbanceInputLift T (slsAugD nx) =
      Matrix.disturbanceInputLift T (slsAugD nx) := by
  ext p q
  let v : (Fin nx ⊕ Fin nx) ⊕ (Fin T × Fin nx) → ℝ := Pi.single q 1
  let z0 : Fin nx ⊕ Fin nx → ℝ := fun i ↦ v (Sum.inl i)
  let etilde : Fin T → Fin nx → ℝ := fun t j ↦ v (Sum.inr (t, j))
  have hv : Sum.elim z0 (Matrix.stackVec etilde) = v := by
    ext r
    rcases r with i | ⟨t, j⟩ <;> rfl
  set d := Matrix.disturbanceInputLift T (slsAugD nx) *ᵥ v
  have hd : d = Matrix.disturbanceInputLift T (slsAugD nx) *ᵥ
      Sum.elim z0 (Matrix.stackVec etilde) := by
    rw [hv]
  let z : Fin (T + 1) → Fin nx ⊕ Fin nx → ℝ := fun s i ↦ (PhiZ *ᵥ d) (s, i)
  let u : Fin (T + 1) → Fin nu → ℝ := fun s i ↦ (PhiU *ᵥ d) (s, i)
  have hz_stack : Matrix.stackVec z = PhiZ *ᵥ d := rfl
  have hu_stack : Matrix.stackVec u = PhiU *ᵥ d := rfl
  rcases hreal z0 etilde with ⟨hz0, hstep⟩
  have hz0' : z 0 = z0 := by
    rw [← hd] at hz0
    exact hz0
  have hstep' : ∀ t : Fin T,
      z t.succ = slsAugA A *ᵥ z t.castSucc + slsAugB B *ᵥ u t.castSucc +
        slsAugD nx *ᵥ etilde t := by
    intro t
    have ht := hstep t
    rw [← hd] at ht
    exact ht
  have hlift :=
    (Matrix.slsDynamics_iff_lifted (slsAugA A) (slsAugB B) (slsAugD nx) z u etilde).mp hstep'
  rw [hz_stack, hu_stack, hz0', ← hd] at hlift
  have hvec := congrFun hlift p
  simp only [mulVec_mulVec, ← sub_mulVec] at hvec
  dsimp [d] at hvec
  rw [mulVec_mulVec, ← Matrix.mul_assoc (Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ)
    (Matrix.perfLiftMatrix T (slsAugB B)) PhiU] at hvec
  simpa [v] using hvec

end SystemLevelSynthesis

section ContractivityCondition

variable {nx nu : ℕ}

/-- Diagonal block identity $K_{(t,t)}^{\mathrm{z}} = \Phi_{(t,t)}^{\mathrm{u}}$ for any
SLS-achievable pair $(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$ (`main.tex:420`). -/
theorem horizonBlock_sls_controller_diag {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (h : Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU)
    (t : Fin (T + 1)) :
    horizonBlock (PhiU * PhiZ⁻¹) t t = horizonBlock PhiU t t := by
  have hu : IsUnit PhiZ :=
    (Matrix.sls_feedback_of_achievable T (slsAugA A) (slsAugB B) (slsAugD nx) h).1
  have hdet : IsUnit PhiZ.det := (Matrix.isUnit_iff_isUnit_det PhiZ).mp hu
  have hZinv_blt : PhiZ⁻¹.IsBlockLowerTriangular := h.1.inv_of_isUnit hu
  have hZ_diag : horizonBlock PhiZ t t = 1 := by
    ext i j
    have haff := congrFun (congrFun h.2.2 (t, i)) (t, j)
    have hZA :
        (Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ *
          Matrix.perfLiftMatrix T (slsAugA A) * PhiZ) (t, i) (t, j) = 0 := by
      have hblt :
          (Matrix.perfLiftMatrix T (slsAugA A) * PhiZ).IsBlockLowerTriangular := by
        refine Matrix.IsBlockLowerTriangular.mul ?_ h.1
        intro s τ a b hlt
        simp [Matrix.perfLiftMatrix_apply, hlt.ne]
      rw [Matrix.mul_assoc]
      exact ((Matrix.isStrictBlockLowerTriangular_blockDownshift T (Fin nx ⊕ Fin nx) ℝ).mul_left
        hblt) t t i j le_rfl
    have hZB :
        (Matrix.blockDownshift T (Fin nx ⊕ Fin nx) ℝ *
          Matrix.perfLiftMatrix T (slsAugB B) * PhiU) (t, i) (t, j) = 0 := by
      have hblt :
          (Matrix.perfLiftMatrix T (slsAugB B) * PhiU).IsBlockLowerTriangular := by
        refine Matrix.IsBlockLowerTriangular.mul ?_ h.2.1
        intro s τ a b hlt
        simp [Matrix.perfLiftMatrix_apply, hlt.ne]
      rw [Matrix.mul_assoc]
      exact ((Matrix.isStrictBlockLowerTriangular_blockDownshift T (Fin nx ⊕ Fin nx) ℝ).mul_left
        hblt) t t i j le_rfl
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hZA, hZB, sub_zero,
      Matrix.one_apply] at haff
    simpa [horizonBlock_apply, Matrix.one_apply] using haff
  have hZinv_diag : horizonBlock PhiZ⁻¹ t t = 1 := by
    have hmul := congrArg (fun X ↦ horizonBlock X t t) (Matrix.nonsing_inv_mul PhiZ hdet)
    rw [horizonBlock_mul_diag hZinv_blt h.1 t, hZ_diag, mul_one, horizonBlock_one] at hmul
    simpa using hmul
  rw [horizonBlock_mul_diag h.2.1 hZinv_blt t, hZinv_diag, Matrix.mul_one]

/-- **Theorem 7** (`\label{thm:sls:contractivity}`, `main.tex:412-421`): if
$(\Phi^{\mathrm{z}}, \Phi^{\mathrm{u}})$ is SLS-achievable and
$\begin{bmatrix} K^{\mathrm{x}} & K^{\mathrm{e}} \end{bmatrix} =
\Phi^{\mathrm{u}}(\Phi^{\mathrm{z}})^{-1}$,
then $K_{(t,t)}^{\mathrm{e}} = (\Phi_{(t,t)}^{\mathrm{u}})_{:, n_x+1:2n_x}$ for every
$t \in \{0, \dots, T\}$. -/
theorem thm_sls_contractivity {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (h : Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU)
    (t : Fin (T + 1)) :
    errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t) =
      errorGainColumns (horizonBlock PhiU t t) := by
  rw [horizonBlock_sls_controller_diag h t]

/-- Norm-equivalence corollary of Theorem 7 for any matrix norm on
$\mathbb{R}^{n_u \times n_x}$. -/
theorem thm_sls_contractivity_norm_lt_iff_any
    {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (nrm : Norm (Matrix (Fin nu) (Fin nx) ℝ))
    (h : Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU)
    (t : Fin (T + 1)) (γ : ℝ) :
    nrm.norm (errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t)) < γ ↔
      nrm.norm (errorGainColumns (horizonBlock PhiU t t)) < γ := by
  rw [thm_sls_contractivity h t]

section OperatorNorm

open scoped Matrix.Norms.Operator NNReal

/-- Norm-equivalence corollary of Theorem 7 (`\label{thm:sls:contractivity}`) in the induced
$\ell^\infty$ operator norm: under `(21)`,
$\|K_{(t,t)}^{\mathrm{e}}\| < \gamma \iff \|(\Phi_{(t,t)}^{\mathrm{u}})_{:,
  n_x+1:2n_x}\| < \gamma$. -/
theorem thm_sls_contractivity_norm_lt_iff {T : ℕ} {A : Matrix (Fin nx) (Fin nx) ℝ}
    {B : Matrix (Fin nx) (Fin nu) ℝ}
    {PhiZ : Matrix (Fin (T + 1) × (Fin nx ⊕ Fin nx)) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    {PhiU : Matrix (Fin (T + 1) × Fin nu) (Fin (T + 1) × (Fin nx ⊕ Fin nx)) ℝ}
    (h : Matrix.IsSLSAchievable T (slsAugA A) (slsAugB B) PhiZ PhiU)
    (t : Fin (T + 1)) (γ : ℝ) :
    ‖errorGainColumns (horizonBlock (PhiU * PhiZ⁻¹) t t)‖ < γ ↔
      ‖errorGainColumns (horizonBlock PhiU t t)‖ < γ := by
  rw [thm_sls_contractivity h t]

/-- Lipschitz constant of a linear error-feedback stage map
$\bar{e}_t \mapsto u_{\mathrm{base}} + K_{(t,t)}^{\mathrm{e}} \bar{e}_t$ in the $\ell^\infty$ norm
is bounded by the induced $\ell^\infty$ operator norm $\|K_{(t,t)}^{\mathrm{e}}\|$. -/
theorem lipschitzWith_stage_errorFeedback (uBase : Fin nu → ℝ)
    (Ke : Matrix (Fin nu) (Fin nx) ℝ) :
    LipschitzWith ‖Ke‖₊ (fun ebar : Fin nx → ℝ ↦ uBase + Ke *ᵥ ebar) := by
  refine LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mulVec_sub, coe_nnNorm]
  exact linfty_opNorm_mulVec Ke (e₁ - e₂)

end OperatorNorm

end ContractivityCondition

end Papers.arxiv_2511_03577
